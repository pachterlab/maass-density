import Maass.LocalDerivative

/-!
# Simultaneous good heights for the two horizontal edges

Use a grid of one more point than the number of distinct zeros near
the two edges. A zero can disqualify at most one point of this grid.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology Metric Maass.Density.Explicit
namespace Maass.Kuz
namespace Growth

lemma avoid_grid (T : ℝ) (S : Finset ℂ) :
    ∃ Y ∈ Icc T (T+1), ∀ w ∈ S, 1 / (3*(S.card+1:ℝ)) ≤ |Y - (|w.im|)| := by
  let n : ℝ := S.card + 1
  have hn : 0 < n := by unfold n; positivity
  let y (j : ℕ) := T + j / n
  let I := Finset.range (S.card+1)
  by_contra! hb
  have hf (i : ℕ) (hi : i ∈ I) :
      ∃ w ∈ S, |y i - (|w.im|)| < 1 / (3*n) := by
    have hi' : (i : ℝ) < n := by unfold n; exact_mod_cast Finset.mem_range.mp hi
    exact hb (y i) ⟨le_add_of_nonneg_right (by positivity),
      add_le_add_right ((div_le_one hn).mpr hi'.le) _⟩
  choose! f hmem hclose using hf
  obtain ⟨i,hi,j,hj,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=I) (t:=S) (f:=f) (by simp [I]) hmem
  have hx := abs_lt.mp (hclose i hi)
  have hy := abs_lt.mp (hclose j hj)
  rw [he] at hx
  have hh : |(i:ℝ)-j| < 1 := by
    have hsub : |y i-y j| < 1 / n := by
      have h1 : 1/n = 3*(1/(3*n)) := by field_simp
      rw [h1]; exact abs_lt.mpr ⟨by linarith [one_div_pos.mpr hn],
        by linarith [one_div_pos.mpr hn]⟩
    rw [show y i - y j = ((i:ℝ)-j)/n by unfold y; ring,abs_div,
      abs_of_pos hn,div_lt_div_iff_of_pos_right hn] at hsub
    exact hsub
  rcases lt_or_gt_of_ne hne with h|h
  · have h' : (i:ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [(abs_lt.mp hh).1]
  · have h' : (j:ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [(abs_lt.mp hh).2]




lemma near_edge {r t : ℝ} (hr : r ∈ Icc (2:ℝ) 3) {z : ℂ}
    (hx : z.re ∈ Icc (1-2:ℝ) 2) (hi : |z.im-t| ≤ 1) :
    z ∈ closedBall (anchor r t) 5 := by
  rw [mem_closedBall,dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_im,Complex.sub_re,anchor_im,anchor_re]
  have hh : |z.re-r| ≤ 4 := abs_le.mpr
    ⟨by linarith [hx.1,hr.2],by linarith [hx.2,hr.1]⟩
  linarith

lemma twice_bound {n V : ℝ} (hn : 0 ≤ n) (h : n * log 2 ≤ V) : n ≤ 2*V := by
  have hh : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

variable {L : ℂ → ℂ} {r D : ℝ}

/-- Growth on disks, nonvanishing at the centers, and a fixed strip
containing the zeros are enough. No symmetry of the ordinates is needed. -/
structure Control (L : ℂ → ℂ) (r D : ℝ) : Prop where
  entire : Differentiable ℂ L
  strip : ∀ z, L z = 0 → z.re ∈ Icc (0:ℝ) 1
  line : r ∈ Icc (2:ℝ) 3
  pos : 1 ≤ D
  disk : DiskBound L r D

lemma Control.ne (h : Control L r D) (t : ℝ) : L (anchor r t) ≠ 0 := by
  intro hz
  have hu := (h.strip _ hz).2
  rw [anchor_re] at hu
  linarith [h.line.1]

lemma Control.window (h : Control L r D) (t : ℝ) :
    ∃ s : Finset ℂ, (∀ z, z ∈ s ↔ z ∈ closedBall (anchor r t) 10 ∧ L z = 0) ∧
      (count L s : ℝ) ≤ 2 * (D * √(1+|t|)) ∧ (s.card : ℝ) ≤ 2 * (D * √(1+|t|)) := by
  obtain ⟨s,hs⟩ := finite_disk h.entire (h.ne t)
  have hc := twice_bound (by positivity) (local_bound h.entire (h.ne t) (h.disk t) hs).1
  have hh := card_bound h.entire (h.ne t) (s:=s) fun z hz => ((hs z).mp hz).2
  exact ⟨s,hs,hc,(Nat.cast_le.mpr hh).trans hc⟩



lemma Control.height (h : Control L r D) {T : ℝ} (ht : 1 ≤ T) :
    ∃ Y ∈ Icc T (T+1), AtHeight L 2 (66*D^2) Y := by
  classical
  obtain ⟨p,hp,hp',hp''⟩ := h.window T
  obtain ⟨m,hm,hm',hm''⟩ := h.window (-T)
  rw [abs_neg] at hm' hm''
  let S := p ∪ m
  let V := D * √(1+|T|)
  have hv : 1 ≤ V := one_le_mul_of_one_le_of_one_le h.pos (one_le_sqrt.mpr (by simp))
  have hs : (S.card:ℝ) ≤ 4*V := by
    have hh : (S.card:ℝ) ≤ (p.card:ℝ)+m.card := by exact_mod_cast Finset.card_union_le p m
    unfold V; linarith
  obtain ⟨Y,hY,hy⟩ := avoid_grid T S
  have h2 : 33*V^2 ≤ 66*D^2*Y := by
    unfold V
    rw [mul_pow,sq_sqrt (by positivity), abs_of_pos (by linarith : 0 < T)]
    nlinarith [mul_le_mul_of_nonneg_left (show 1+T ≤ 2*Y by linarith [hY.1]) (sq_nonneg D)]
  refine ⟨Y,hY,fun z hx hi => ?_⟩
  have apply_side (t : ℝ) (he : |t| = |T|) (hi' : |z.im-t| ≤ 1) (s : Finset ℂ)
      (hsub : s ⊆ S) (hmem : ∀ w, w ∈ s ↔ w ∈ closedBall (anchor r t) 10 ∧ L w = 0)
      (hc : (count L s:ℝ) ≤ 2*V) :
      L z ≠ 0 ∧ ‖logDeriv L z‖ ≤ 66*D^2*Y := by
    have hu := h.disk t
    rw [he] at hu
    have hsep (w : ℂ) (hw : w ∈ s) : 1/(3*(S.card+1:ℝ)) ≤ ‖z-w‖ := by
      refine (hy w (hsub hw)).trans ?_
      rw [← hi]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans
        (by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z-w))
    obtain ⟨hn,hb⟩ := local_derivative h.entire (h.ne t)
      (show 0 < V by linarith) hu hmem (near_edge h.line hx hi') (by positivity) hsep
    refine ⟨hn,hb.trans (le_trans ?_ h2)⟩
    rw [one_div,div_inv_eq_mul]
    have h3 : 3*(S.card+1:ℝ) ≤ 15*V := by linarith
    exact (add_le_add_left (mul_le_mul hc h3 (by positivity) (by linarith)) _).trans
      (by nlinarith)
  rcases le_total 0 z.im with hn|hn
  · rw [abs_of_nonneg hn] at hi
    exact apply_side T rfl (abs_le.mpr ⟨by linarith [hY.1], by linarith [hY.2]⟩)
      p Finset.subset_union_left hp hp'
  · rw [abs_of_nonpos hn] at hi
    exact apply_side (-T) (abs_neg _) (abs_le.mpr ⟨by linarith [hY.2], by linarith [hY.1]⟩)
      m Finset.subset_union_right hm hm'



theorem Control.good (h : Control L r D) : GoodHeights L 2 := by
  choose Y hy hh using fun n : ℕ => h.height (T:=n+1) (by simp)
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one h.pos
  refine ⟨66*D^2,Y,by positivity,?_,Eventually.of_forall hh⟩
  exact tendsto_atTop_mono (fun n => show (n:ℝ) ≤ Y n by linarith [(hy n).1])
    tendsto_natCast_atTop_atTop

variable {g : ℕ → ℂ} {t : ℝ}

lemma control (p : Maass.Density.Explicit.Profile g t) (he : HeckeLaw g) (h1 : g 1 = 1) :
    ∃ D, Control (mellin p.f) (center p) D := by
  obtain ⟨D,hd,h⟩ := completed_disk p he h1
  exact ⟨D,p.entire,p.strip,⟨(positions p).1,(positions p).2.1⟩,hd,h⟩

theorem good_heights (p : Maass.Density.Explicit.Profile g t)
    (he : HeckeLaw g) (h1 : g 1 = 1) : GoodHeights (mellin p.f) 2 := by
  obtain ⟨_,hc⟩ := control p he h1
  exact hc.good

#print axioms good_heights

end Growth

end Maass.Kuz
