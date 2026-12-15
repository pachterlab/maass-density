import Maass.VerticalGrowth

/-!
# Infinitely many zeros of the completed series

On a sequence of growing rectangles the two vertical edges reinforce
one another. Their total contribution outgrows both horizontal edges.
The unweighted argument principle therefore gives unbounded counts.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology Metric MeasureTheory Maass.Density.Explicit Maass.Contour
namespace Maass.Kuz
namespace Growth

variable {L : ℂ → ℂ} {r D K Y : ℝ}

lemma reflected (hd : Differentiable ℂ L) (hs : Symmetry L) (c Y : ℝ) :
    VIntegral (logDeriv L) (1-c) (-Y) Y = -VIntegral (logDeriv L) c (-Y) Y := by
  obtain ⟨ε,hε,hs⟩ := hs
  have heq : L ∘ (fun w : ℂ => 1-w) = (fun w => ε * L w) := funext hs
  have h (y : ℝ) : logDeriv L (↑(1-c:ℝ)+y*Complex.I) =
      -logDeriv L (c+↑(-y)*Complex.I) := by
    let z := anchor c (-y)
    have ht := logDeriv_comp (f:=L) (g:=fun w : ℂ => 1-w) (x:=z) (hd _) (by fun_prop)
    rw [heq,logDeriv_const_mul z ε hε,((hasDerivAt_id' z).const_sub 1).deriv,
      mul_neg_one] at ht
    rw [show ↑(1-c:ℝ)+y*Complex.I = 1-z by unfold z anchor; push_cast; ring]
    change logDeriv L (1-z) = -logDeriv L z
    rw [ht,neg_neg]
  unfold VIntegral
  rw [funext h,intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg
    (f:=fun y : ℝ => logDeriv L (↑c+y*Complex.I)),
    neg_neg,smul_neg]

lemma horizontal (h : AtHeight L 2 K Y) {t : ℝ} (ht : |t| = Y) :
    |(HIntegral (logDeriv L) (1-2) 2 t).im| ≤ 3*K*Y := by
  have hh : ‖HIntegral (logDeriv L) (1-2) 2 t‖ ≤ K*Y*|2-(1-2)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (1:ℝ)-2 ≤ 2)] at hx
    exact (h (anchor x t) (by rw [anchor_re]; exact ⟨hx.1.le,hx.2⟩)
      (by rw [anchor_im]; exact ht)).2
  refine (Complex.abs_im_le_norm _).trans (hh.trans_eq ?_)
  norm_num; ring

lemma contour_lower (hd : Differentiable ℂ L) (hs : Symmetry L)
    (hy : 0 < Y) (hh : AtHeight L 2 K Y)
    (hl : (3*K+1)*Y ≤ (VIntegral (logDeriv L) 2 (-Y) Y).im) :
    2*Y ≤ (RectangleIntegral (logDeriv L) (lo 2 Y) (hi 2 Y)).im := by
  have hu := horizontal hh (abs_of_pos hy)
  have hb := horizontal hh (show |-Y| = Y by rw [abs_neg,abs_of_pos hy])
  simp only [RectangleIntegral,lo,hi,Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,
    neg_zero,add_zero,Complex.ofReal_re,Complex.add_im,Complex.mul_I_im,zero_add,
    reflected hd hs,Complex.sub_im,Complex.add_im,Complex.neg_im]
  linarith [(abs_le.mp hu).2,(abs_le.mp hb).1]




lemma Control.contour_value (h : Control L r D) (hy : 0 < Y) (hh : AtHeight L 2 K Y)
    (S : Finset ℂ) (hz : ∀ z, z ∈ S ↔ L z = 0 ∧ |z.im| ≤ Y) :
    (RectangleIntegral (logDeriv L) (lo 2 Y) (hi 2 Y)).im = 2*π*count L S := by
  classical
  have hc : (1:ℝ) < 2 := by norm_num
  have hb : ∀ z ∈ RectangleBorder (lo 2 Y) (hi 2 Y), L z ≠ 0 := by
    intro z hzb h0
    have hx := ((in_box hc hy z).mp (rectangleBorder_subset_rectangle _ _ hzb)).1
    obtain ⟨ha,hu⟩ := h.strip z h0
    apply (hh z hx ?_).1 h0
    simp only [RectangleBorder,Set.mem_union,Complex.mem_reProdIm,Set.mem_singleton_iff,
      lo,hi,Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,
      Complex.ofReal_re,Complex.add_im,Complex.mul_I_im,zero_add] at hzb
    rcases hzb with (((⟨_,h1⟩|⟨h1,_⟩)|⟨_,h1⟩)|⟨h1,_⟩)
    · rw [h1,abs_neg,abs_of_pos hy]
    · linarith
    · rw [h1,abs_of_pos hy]
    · linarith
  have hs : (S:Set ℂ) ⊆ Complex.Rectangle (lo 2 Y) (hi 2 Y) := by
    intro z hzs
    obtain ⟨h0,h1⟩ := (hz _).mp hzs
    obtain ⟨ha,hu⟩ := h.strip z h0
    exact (in_box hc hy z).mpr ⟨⟨by linarith,by linarith⟩,h1⟩
  have he := Zeta23.Analytic.rectangleIntegral'_mul_logDeriv
    (g:=fun _ => (1:ℂ)) (re_edges hc Y) (im_edges hy 2)
    (fun z _ => h.entire.analyticAt z) analyticOnNhd_const hb S
    (fun z hzr => by simp [hz,((in_box hc hy z).mp hzr).2]) hs
  have he' : RectangleIntegral (logDeriv L) (lo 2 Y) (hi 2 Y) /
      (2*(π:ℂ)*Complex.I) = (count L S : ℂ) := by
    simpa only [RectangleIntegral',one_mul,mul_one,one_div,smul_eq_mul,
      inv_mul_eq_div,count,Nat.cast_sum] using he
  have hn : 2*(π:ℂ)*Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
  rw [(div_eq_iff hn).mp he',← mul_assoc,Complex.mul_I_im]
  simp
  ring

#print axioms Control.contour_value



theorem Control.infinite (h : Control L r D) (hs : Symmetry L)
    (hg : ∀ B : ℝ, ∀ᶠ Y in atTop, B*Y ≤ (VIntegral (logDeriv L) 2 (-Y) Y).im) :
    {z | L z = 0}.Infinite := by
  classical
  intro hfinite
  let S := hfinite.toFinset
  obtain ⟨K,ys,_,ht,hh⟩ := h.good
  have hn := ht.eventually (hg (3*K+1))
  obtain ⟨n,hb,hl,hp,hy⟩ := (hh.and (hn.and ((ht.eventually (eventually_gt_atTop 0)).and
    (ht.eventually (eventually_gt_atTop (π * count L S)))))).exists
  obtain ⟨s,hz,_⟩ := h.box (ys n)
  have hsub : s ⊆ S := fun z hw => hfinite.mem_toFinset.mpr ((hz z).mp hw).1
  have hc : count L s ≤ count L S :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have he := contour_lower h.entire hs hp hb hl
  rw [h.contour_value hp hb s hz] at he
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hc) Real.pi_pos.le]

variable {g : ℕ → ℂ} {t : ℝ}

theorem infinite_zeros (p : Maass.Density.Explicit.Profile g t)
    (he : HeckeLaw g) (h1 : g 1 = 1) : {z | mellin p.f z = 0}.Infinite := by
  obtain ⟨_,hc⟩ := control p he h1
  exact hc.infinite p.symmetry (vertical_lower p he h1)

theorem zero_list (p : Maass.Density.Explicit.Profile g t)
    (he : HeckeLaw g) (h1 : g 1 = 1) :
    ∃ (ρ : ℕ → ℂ) (q : ZeroList (mellin p.f) ρ), q.Quadratic := by
  obtain ⟨_,hc⟩ := control p he h1
  exact hc.enumerate (infinite_zeros p he h1)

#print axioms infinite_zeros
#print axioms zero_list

end Growth

end Maass.Kuz
