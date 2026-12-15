import Maass.BoxCount

/-!
# Growth on the right-hand edge of the argument-principle contour

Exchange the height and spectral parameter in the digamma estimate.
The prime-power series is uniformly bounded on the line of real part
two. Thus the mean real part of the logarithmic derivative grows
without bound as the interval increases.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology Metric MeasureTheory Maass.Density.Explicit Maass.Contour
namespace Maass.Kuz
namespace Growth

variable {g : ℕ → ℂ} {t : ℝ} {L : ℂ → ℂ}

lemma psi_swap {δ : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (t y : ℝ) :
    log (1+|y|) - (21+|eulerMascheroniConstant|+|t|) ≤
      (Complex.digamma (argument δ t (anchor 2 y))).re := by
  have hz : (anchor 2 t).re ∈ Icc (1/2:ℝ) 2 := by rw [anchor_re]; constructor <;> norm_num
  have hh := psi_error hδ hz y
  have he : argument δ y (anchor 2 t) = argument δ t (anchor 2 y) := by
    unfold argument anchor
    ring
  rw [he,anchor_im] at hh
  have hu := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re,mainTerm,Complex.ofReal_re] at hu
  linarith [(abs_le.mp hu).1,(abs_le.mp (log_parameter y)).2]

lemma vertical_growth (p : Maass.Density.Explicit.Profile g t) (he : HeckeLaw g) (h1 : g 1 = 1) :
    ∃ C : ℝ, ∀ y : ℝ, log (1+|y|) - C ≤ (logDeriv (mellin p.f) (anchor 2 y)).re := by
  let B := ∑' i, ‖term g 2 i 0‖
  refine ⟨21+|eulerMascheroniConstant|+|t|+log π+B,fun y => ?_⟩
  have hd : p.δ ∈ Icc (0:ℝ) 1 := by
    rcases p.parity with h|h <;> simp [h]
  have hp := psi_swap hd t y
  have hm := psi_swap hd (-t) y
  rw [abs_neg] at hm
  have hb : ‖Maass.Density.Explicit.series g 2 y‖ ≤ B := by
    have hn : (fun i => ‖term g 2 i y‖) = (fun i => ‖term g 2 i 0‖) :=
      funext fun i => term_norm g 2 i y
    have hs := norm_tsum_le_tsum_norm (show Summable (fun i => ‖term g 2 i y‖) by
      rw [hn]; exact Summable.norm (PrimeLog.prime_absolute p.abs h1 (by norm_num)))
    rw [hn] at hs
    exact hs
  have hs := (Complex.re_le_norm _).trans hb
  have hl : logDeriv (Maass.MellinK.dirichlet g) (anchor 2 y) =
      -Maass.Density.Explicit.series g 2 y := PrimeLog.euler p.abs h1 he (by norm_num) y
  rw [p.derivative (by rw [anchor_re]; norm_num),hl,gammaPart,Complex.add_re,Complex.sub_re,
    Complex.div_ofNat_re,Complex.add_re,Complex.ofReal_re,Complex.neg_re]
  linarith




lemma average_lower {f : ℝ → ℝ} (hf : Continuous f) {C B Y : ℝ}
    (hl : ∀ y : ℝ, log (1+|y|) - C ≤ f y) (hy : 2 * exp (2*B+4*C) ≤ Y) :
    B*Y ≤ ∫ y in -Y..Y, f y := by
  have hp : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have h₁ : (Y/2 - -Y)*(-C) ≤ ∫ y in -Y..Y/2, f y := by
    have hu (y : ℝ) (_ : y ∈ Icc (-Y) (Y/2)) : -C ≤ f y := by
      linarith [hl y,Real.log_nonneg (by simp : 1 ≤ 1+|y|)]
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using
      intervalIntegral.integral_mono_on (by linarith : -Y ≤ Y/2) (intervalIntegrable_const)
        (hf.intervalIntegrable _ _ (μ:=volume)) hu
  have h₂ : (Y - Y/2)*(2*B+3*C) ≤ ∫ y in Y/2..Y, f y := by
    have hu (y : ℝ) (he : y ∈ Icc (Y/2) Y) : 2*B+3*C ≤ f y := by
      have hh : 2*B+4*C ≤ log (1+|y|) :=
        (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [he.1,le_abs_self y])
      linarith [hl y]
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using
      intervalIntegral.integral_mono_on (by linarith : Y/2 ≤ Y) (intervalIntegrable_const)
        (hf.intervalIntegrable _ _ (μ:=volume)) hu
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-Y) (Y/2))
    (hf.intervalIntegrable (Y/2) Y)]
  linarith

lemma vertical_lower (p : Maass.Density.Explicit.Profile g t) (he : HeckeLaw g)
    (h1 : g 1 = 1) (B : ℝ) :
    ∀ᶠ Y in atTop, B*Y ≤ (VIntegral (logDeriv (mellin p.f)) 2 (-Y) Y).im := by
  obtain ⟨C,hl⟩ := vertical_growth p he h1
  let F := fun y : ℝ => logDeriv (mellin p.f) (anchor 2 y)
  have hc : Continuous F := by
    have ht : Continuous (anchor 2) := by unfold anchor; fun_prop
    apply continuous_iff_continuousAt.mpr
    intro y
    have hn := p.right_ne (z:=anchor 2 y) (by rw [anchor_re]; norm_num)
    exact (((p.entire.analyticAt _).deriv.continuousAt.div
      (p.entire.continuous.continuousAt) hn).comp ht.continuousAt)
  filter_upwards [eventually_ge_atTop (2*exp (2*B+4*C))] with Y hy
  rw [VIntegral,smul_eq_mul,Complex.I_mul_im]
  change B*Y ≤ Complex.reCLM (∫ y in -Y..Y, F y)
  rw [← Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  exact average_lower (Complex.continuous_re.comp hc) hl hy

#print axioms vertical_lower

end Growth

end Maass.Kuz
