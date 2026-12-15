"""Audit destinations in a compiled PDF, including generated Span links.

Usage from the checkout root: python3 review/check_pdf.py review/Alpoge.pdf
Requires pypdf. External links are checked as strings, not fetched.
"""
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import urlsplit

from pypdf import PdfReader

base = Path(__file__).resolve().parent
ledger = json.loads((base / 'Alpoge.lea').read_text())
tex = (base / 'Alpoge.tex').read_text()
sha = ledger['revision']
prefix = f'https://github.com/pachterlab/maass-density/blob/{sha}/'
pdf = PdfReader(sys.argv[1])
assert '/StructTreeRoot' in pdf.trailer['/Root']
names = pdf.named_destinations
graph = json.loads((base / 'proof-graph.json').read_text())
assert graph['revision'] == sha
figures = [name for name in names if name.startswith('figure.')]
assert len(figures) == 2, figures
proof_dest, weight_dest = sorted(figures, key=lambda n: pdf.get_destination_page_number(names[n]))
figure_page = pdf.get_destination_page_number(names[proof_dest]) + 1
weight_page = pdf.get_destination_page_number(names[weight_dest]) + 1
weight_refs = []
assert figure_page < weight_page
figure_links = set()
uris = {}
internal = 0
contents = []
author_notes = []
contact = 'mailto:lpachter@caltech.edu'
disclosure = ('https://liorpachter.wordpress.com/2020/11/22/'
              'williams-math-professor-investigating-voter-fraud-in-pennsylvania-finds-no-evidence/')
for no, page in enumerate(pdf.pages,1):
    for ref in page.get('/Annots',[]):
        a = ref.get_object()
        if a.get('/Subtype') != '/Link':
            continue
        action = a.get('/A',{})
        if '/URI' in action:
            link = action['/URI']
            assert link.startswith('https://') or link == contact, link
            uris.setdefault(link, set()).add(no)
        else:
            dest = action.get('/D', a.get('/Dest'))
            assert dest in names and pdf.get_destination_page_number(names[dest]) >= 0, dest
            internal += 1
            if no == 1:
                if dest.startswith('footnote'):
                    author_notes.append(dest)
                else:
                    contents.append(dest)
            if dest == weight_dest:
                weight_refs.append(no)
            if no == figure_page:
                figure_links.add(dest)

assert pdf.metadata.author == 'Alan Smithee'
assert len(author_notes) == 1 and pdf.get_destination_page_number(names[author_notes[0]]) == 0
assert uris[contact] == uris[disclosure] == {1}
print('Verified the byline, starred note destination, email address and disclosure link.')

# The linked contents on page one include each heading and the bibliography.
# Each title and its printed page number must take readers to the same page.
headings = [name for name in names if re.fullmatch(r'(?:sub)*section\.\d+(?:\.\d+)*', name)]
headings.sort(key=lambda name: tuple(map(int, name.split('.')[1:])))
assert len(headings) == len(re.findall(r'^\\(?:sub)*section\{', tex, re.M))
assert len(contents) == 2 * (len(headings) + 1)
assert contents[-1].startswith('section*.')
assert contents[::2] == contents[1::2] == headings + [contents[-1]]
targets = [pdf.get_destination_page_number(names[dest]) + 1 for dest in contents[::2]]
assert targets == sorted(targets) and targets[0] > 1
print(f'{len(targets)} contents entries with linked titles and page numbers.')

# The two panels are discussed in subsection 7.2.1. The caption links
# separately to Alpöge and Miller's original Figure 1.
start, stop = (pdf.get_destination_page_number(names[name])+1
               for name in ('subsubsection.7.2.1','subsubsection.7.2.2'))
assert start <= weight_page <= stop
article = 'https://academic.oup.com/imrn/article-pdf/2015/10/2678/1895225/rnu012.pdf#page='
assert weight_page in uris[article+'6']  # Figure 1, p. 2683
assert 2 in uris[article+'1'] and 2 in uris[article+'8']  # Communicator and Theorem 1.3
assert 'https://doi.org/10.1093/imrn/rnu012' in uris
assert 'https://arxiv.org/src/1301.5702v2' in uris  # Mathematica code
assert not any('arxiv.org/pdf/1301.5702' in url for url in uris)
imrn_pages = {int(url[len(article):])+2677 for url in uris if url.startswith(article)}
printed_pages = {int(n) for n in re.findall(r'\\amref\{(\d+)\}',tex)}
assert imrn_pages == printed_pages and all(2678 <= n <= 2701 for n in printed_pages)
print(f'Checked IMRN page references to {len(imrn_pages)} distinct journal pages.')
assert len(weight_refs) >= 2 and any(start <= no <= stop for no in weight_refs)
assert len(weight_refs) == tex.count(r'\ref{fig:weight}')
print(f'Figure 2 on page {weight_page} has {len(weight_refs)} cross-references and links to the original.')

anchors = dict(re.findall(r'\\anchor\{([^{}]+)\}\{([^{}]+)\}',tex))
assert len(anchors) == len(ledger['entries'])
destinations = [k for k in names if k.split('.')[0] in ('theorem','lemma','proposition')]
destinations.sort(key=lambda k:tuple(map(int,k.split('.')[1:])))
assert len(destinations) == len(anchors)
assert set(destinations) <= figure_links
assert graph['paper_ids'] == {item['id'].split(':')[1]:item['paper_ids'][0]
                              for item in ledger['entries']}
for entry in ledger['entries']:
    assert graph['lean_decls'][entry['id'].split(':')[1]] == entry['lean_decls'][0]
helper_uris = {link for link, pages in uris.items() if figure_page in pages and link.startswith(prefix)}
assert len(helper_uris) == len(graph['lean_decls']) - len(anchors)
print(f'Figure 1 on page {figure_page} links {len(destinations)} results and {len(helper_uris)} intermediate declarations.')
for item, dest in zip(ledger['entries'],destinations):
    assert dest.startswith(item['kind']+'.')
    expected = pdf.get_destination_page_number(names[dest])+1
    label, = item['paper_ids']
    link = prefix + anchors[label].replace(r'\#','#')
    assert link in uris and expected in uris[link],(label,link)
    print('p.',expected, dest, label, item['lean_decls'][0])
for uri in uris:
    if uri.startswith(prefix):
        rel = urlsplit(uri[len(prefix):])
        source = subprocess.check_output(['git','show',sha+':'+rel.path],cwd=base.parent)
        if rel.fragment:
            assert rel.fragment.startswith('L') and 0 < int(rel.fragment[1:]) <= len(source.splitlines()), uri
    elif 'github.com/pachterlab/maass-density' in uri:
        assert '/tree/' + sha in uri
print(f'{len(pdf.pages)} pages, {len(anchors)} Span links, {internal} internal links, '
      f'{len(uris)} distinct URLs including {sum(u.startswith(prefix) for u in uris)} pinned sources.')
