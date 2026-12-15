"""Render Figure 1 for GitHub from the paper and its Span dependency data.

Run with --write to update the two SVGs. Without it, check for stale figures.
Requires Python 3 and pypdf, as for check_pdf.py.
"""
import argparse
import json
from pathlib import Path
import re
from xml.sax.saxutils import escape

from pypdf import PdfReader

here = Path(__file__).resolve().parent
graph = json.loads((here / "proof-graph.json").read_text())
ledger = json.loads((here / "Alpoge.lea").read_text())
style = json.loads((here / "weight-figure/figure_style.json").read_text())
paper = (here / "Alpoge.tex").read_text()
figure = paper.split("% BEGIN SPAN GRAPH")[1].split("% END SPAN GRAPH")[0]
assert graph["revision"] == ledger["revision"]
assert graph["direction"] == "input to result"
edges = graph["displayed_edges"]
assert sorted([list(pair) for pair in re.findall(
    r"\]([a-z]+)\.south\).*?\]([a-z]+)\.north\)", figure
)]) == edges

# Use the paper's own line breaks, theorem numbers and labels.
destinations = PdfReader(here / "Alpoge.pdf").named_destinations
numbers = sorted(
    (int(s), int(n), kind) for kind, s, n in
    (name.split(".") for name in destinations
     if re.fullmatch(r"(theorem|proposition|lemma)\.\d+\.\d+", name))
)
refs = {}
assert len(numbers) == len(ledger["entries"])
for entry, (section, number, kind) in zip(ledger["entries"], numbers):
    key = entry["id"].split(":")[1]
    assert entry["kind"] == kind and graph["paper_ids"][key] == entry["paper_ids"][0]
    refs[key] = f"{kind.capitalize()} {section}.{number}"

labels = {}
for key, body in re.findall(r"\\node\[.*?\] \((\w+)\) at .*? \{(.+)\};", figure):
    if key in refs:
        assert r"\ref{" + graph["paper_ids"][key] + "}" in body
        body = body.split(r"\\", 1)[1]
    else:
        body = body.split(r"\shortstack{")[1].removesuffix("}}")
    labels[key] = body.split(r"\\")
    assert all(re.fullmatch(r"[A-Za-z -]+", line) for line in labels[key])

# Horizontal positions, vertical positions and widths in the web layout.
# As in the paper, the four independent checks sit below a horizontal rule.
layout = {
    "mean": (792, 59, 284),
    "gram": (116, 169, 176), "mixed": (313, 169, 178),
    "zeta": (540, 169, 200), "twist": (792, 169, 284),
    "moduli": (340, 292, 186), "osc": (544, 292, 186),
    "primes": (750, 292, 190), "mertens": (956, 292, 192),
    "tracebasis": (187, 423, 304), "average": (610, 423, 294),
    "formula": (913, 423, 278),
    "basis": (135, 536, 214), "combine": (615, 536, 292),
    "zeros": (931, 536, 242),
    "trace": (251, 658, 338), "basislimit": (706, 658, 420),
    "density": (540, 795, 494),
    "pole": (148, 980, 240), "exp": (409, 980, 240),
    "three": (671, 980, 240), "bessel": (932, 980, 240),
}
assert labels.keys() == layout.keys() == graph["lean_decls"].keys()
assert set(graph["isolated"]) == {k for k in layout if layout[k][1] > 860}


def height(key):
    return 90 if key in refs else 70


def endpoint(key, other, incoming):
    x, y, width = layout[key]
    neighbors = [a if incoming else b for a, b in edges if (b if incoming else a) == key]
    neighbors.sort(key=lambda k: layout[k][0])
    offset = ((neighbors.index(other) + .5) / len(neighbors) - .5) * .82 * width
    # Route long diagonals through the gaps between the intermediate results.
    if not incoming:
        offset = {("mixed", "tracebasis"): -78,
                  ("tracebasis", "trace"): 92,
                  ("tracebasis", "basislimit"): 132}.get((key, other), offset)
    return round(x + offset), y + (-1 if incoming else 1) * (height(key)//2 + 2)


def mix(a, b, fraction):
    """Interpolate sRGB channels for the web page backgrounds and borders."""
    return "#" + "".join(f"{round((1-fraction)*int(a[i:i+2],16) + fraction*int(b[i:i+2],16)):02X}"
                         for i in (1, 3, 5))


def render(dark):
    # Use the paper's blue/orange pair and its font stack. Use lighter shades
    # on a dark background so that arrowheads and text retain contrast.
    blue, amber = style["categorical"]["order"][:2]
    white, black = style["neutral"]["background"], style["neutral"]["text"]
    fonts = ", ".join(style["font"]["family"]) + ", sans-serif"
    navy = mix(black, blue, .21)
    bg = mix(navy, white, .05) if dark else white
    ink = mix(navy, white, .95 if dark else .10)
    rule, arrow = mix(bg, ink, .20), mix(bg, ink, .73)
    helper, outline = mix(bg, ink, .045), mix(bg, ink, .52)
    result, check = mix(bg, blue, .22 if dark else .075), mix(bg, amber, .13 if dark else .055)
    tone = white if dark else black
    blue_text, amber_text = mix(blue, tone, .56 if dark else .26), mix(amber, tone, .56 if dark else .30)
    main = mix(blue, tone, .56 if dark else .35)
    blue, amber = mix(blue, tone, .38 if dark else 0), mix(amber, tone, .38 if dark else 0)
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="1052" '
        'viewBox="0 0 1080 1052" role="img" aria-labelledby="title desc">',
        '<title id="title">Figure 1. Proof of harmonic one-level density</title>',
        '<desc id="desc">' + escape(re.search(r'alt=\{(Proof of harmonic [^}]+)\}', paper)[1]) + '</desc>',
        f'<rect x="1" y="1" width="1078" height="1050" rx="16" stroke="{rule}" fill="{bg}"/>',
        f'<g font-family="{fonts}" text-anchor="middle">',
        f'<g text-anchor="start" font-weight="bold"><text x="29" y="50" font-size="17" '
        f'letter-spacing="2.2" fill="{blue_text}">FIGURE 1  ·  SPAN</text>',
        f'<text x="28" y="90" font-size="32" fill="{ink}">The density theorem</text>',
        f'<path d="M28 864 H1052" stroke="{rule}" stroke-width="2"/>',
        f'<text x="28" y="909" font-size="25" fill="{ink}">'
        'Independent checks of the argument of Alpöge and Miller</text></g>',
        f'<g stroke="{arrow}" stroke-width="2.1" fill="none" stroke-linejoin="round">'
    ]
    for start, end in edges:
        x, y = endpoint(start, end, False)
        u, v = endpoint(end, start, True)
        assert v > y
        bend = round(0.58 * (v - y - 9))
        if (start, end) == ("tracebasis", "basislimit"):
            # Leave the top of the basis-specific result accessible from the left.
            path = f"M{x} {y} C{x} 595 383 560 {u-18} 594 Q{u} 598 {u} {v-8}"
        else:
            path = f"M{x} {y} C{x} {y+bend} {u} {v-8-bend} {u} {v-8}"
        out.append(f'<path d="{path}"/>')
        out.append(f'<path d="M{u-5} {v-10} l5 10 5 -10 Z" stroke="none" fill="{arrow}"/>')
    out.append('</g>')
    for key, (x, y, width) in layout.items():
        fg, fill, border, accent = ink, helper, outline, ink
        if key == "density":
            fg = accent = white if not dark else navy
            fill = border = main
        elif key in graph["isolated"]:
            fill, border, accent = check, amber, amber_text
        elif key in refs:
            fill, border, accent = result, blue, blue_text
        h = height(key)
        out.append(f'<g id="{key}" transform="translate({x} {y})">')
        out.append(f'<rect x="{-width//2}" y="{-h//2}" width="{width}" height="{h}" '
                   f'rx="9" fill="{fill}" stroke="{border}" stroke-width="{2 if key in refs else 1.5}"/>')
        if key in refs:
            out.append(f'<text y="{-10 if key == "density" else -19}" font-size="18" '
                       f'font-weight="bold" fill="{accent}">{refs[key]}</text>')
        lines = labels[key]
        for index, line in enumerate(lines):
            baseline = (22 if key == "density" else 18 if key in refs else 7)
            dy = baseline + 23 * (index - (len(lines)-1)/2)
            font = 'font-size="26" font-weight="bold"' if key == "density" else 'font-size="20"'
            out.append(f'<text y="{dy:g}" {font} fill="{fg}">{escape(line)}</text>')
        out.append('</g>')
    return "\n".join(out + ['</g>', '</svg>', ''])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    for theme in ("light", "dark"):
        svg = here / f"proof-{theme}.svg"
        content = render(theme == "dark")
        if options.write:
            svg.write_text(content)
        assert svg.read_text() == content, f"Stale {svg.name}, run with --write"
        print(f"{svg.name} matches the {len(labels)} declarations and {len(edges)} arrows in Figure 1.")
