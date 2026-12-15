import Maass.KLBound

/-!
# Holomorphic extension of the signed amplitude

Use separate square roots for sinh(πz/T)/(z/T) and cosh(πz). Each
factor avoids the branch cut on the entire closed strip used below.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate
namespace Maass.Kuz
open Maass.Density Maass.Density.ShortStrip

variable {z : ℂ} {T : ℝ} {g h : ℂ → ℂ} {M : ℕ}

lemma cosh_real_part (z : ℂ) :
    (Complex.cosh z).re = cosh z.re * cos z.im := by
  have he : Complex.cosh z = Complex.cosh (z.re:ℂ) * Complex.cos z.im +
      Complex.sinh z.re * (Complex.sin z.im * Complex.I) := by
    rw [← Complex.cosh_mul_I,← Complex.sinh_mul_I,← Complex.cosh_add,Complex.re_add_im]
  rw [he]
  simp [Complex.mul_re,Complex.mul_im,Complex.sinh_ofReal_re,Complex.cos_ofReal_re,
    Complex.sin_ofReal_re]

lemma den_right (hz : |z.im| ≤ edge) : den z ∈ Complex.slitPlane := by
  by_cases hn : z = 0
  · simp [hn,den,dslope_same,Complex.deriv_sinh,Complex.mem_slitPlane_iff,pi_pos]
  have ha : 0 ≤ sinh (π*z.re)*z.re := by
    rcases le_total 0 z.re with hu|hu
    · exact mul_nonneg (sinh_nonneg_iff.mpr (by positivity)) hu
    exact mul_nonneg_of_nonpos_of_nonpos (sinh_nonpos_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos pi_pos.le hu)) hu
  have hu : |π*z.im| ≤ π := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact mul_le_of_le_one_right pi_pos.le (hz.trans (by norm_num [edge]))
  have hb : 0 ≤ sin (π*z.im)*z.im := by
    rcases le_total 0 z.im with h'|h'
    · exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) (abs_le.mp hu).2) h'
    apply mul_nonneg_of_nonpos_of_nonpos _ h'
    rw [← neg_nonneg,← sin_neg]
    exact sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos pi_pos.le h')) (by linarith [(abs_le.mp hu).1])
  have hc : 0 < cos (π*z.im) := by
    simpa [Complex.mul_im] using δ_pos.trans_le (cos_lower (pi_bound hz))
  have hr : 0 ≤ (den z).re := by
    rw [den_eq hn,Complex.div_re,(sinh_coords _).1,(sinh_coords _).2]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,add_zero]
    rw [mul_right_comm (sinh _) _ z.re,mul_assoc (cosh _)]
    exact add_nonneg (div_nonneg (mul_nonneg ha hc.le) (Complex.normSq_nonneg _))
      (div_nonneg (mul_nonneg (cosh_pos _).le hb) (Complex.normSq_nonneg _))
  rw [Complex.mem_slitPlane_iff]
  rcases hr.eq_or_lt with he|he
  · exact Or.inr (fun hi => den_ne hz (Complex.ext he.symm hi))
  exact Or.inl he

lemma scaled_strip (ht : 1 ≤ T) (hz : |z.im| ≤ edge) : |(z/T).im| ≤ edge := by
  rw [Complex.div_ofReal_im,abs_div,abs_of_pos (show 0 < T by linarith)]
  exact (div_le_self (abs_nonneg _) ht).trans hz

def amplitude (g : ℂ → ℂ) (T : ℝ) (z : ℂ) :=
  Complex.sinh (π*z) * g (z/T * Complex.I) /
    (den (z/T) ^ (1/2:ℂ) * Complex.cosh (π*z) ^ (1/2:ℂ))

lemma amplitude_diff (hg : Differentiable ℂ g) (ht : 1 ≤ T) (hz : |z.im| ≤ edge) :
    DifferentiableAt ℂ (amplitude g T) z := by
  have ha := scaled_strip ht hz
  have hb : Complex.cosh (π*z) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff,cosh_real_part]
    exact Or.inl (mul_pos (cosh_pos _) (δ_pos.trans_le (cos_lower (pi_bound hz))))
  have hc : Complex.cosh (π*z) ≠ 0 := norm_pos_iff.mp
    (δ_pos.trans_le (cosh_lower (pi_bound hz)))
  have hd : DifferentiableAt ℂ (fun w : ℂ => den (w/T)) z :=
    (den_diff _).comp z (differentiableAt_id.div_const (T:ℂ))
  have he : DifferentiableAt ℂ (fun w : ℂ => Complex.cosh (π*w)) z := by fun_prop
  unfold amplitude
  exact DifferentiableAt.div (by fun_prop)
    ((hd.cpow_const (den_right ha)).mul (he.cpow_const hb))
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (den_ne ha)))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hc)))

lemma den_real (x : ℝ) : den x = ↑(quotient x) := by
  by_cases hx : x = 0
  · simp [hx,quotient,den,dslope_same,Complex.deriv_sinh]
  rw [den_eq (Complex.ofReal_ne_zero.mpr hx),quotient_ne hx]
  push_cast
  rfl

lemma amplitude_real (hg : Differentiable ℂ g) (he : Function.Even g)
    (hr : ∀ x : ℝ, conj (g x) = g x) (T t : ℝ) :
    amplitude g T t = ↑(sinh (π*t) * signedFactor g T t) := by
  obtain ⟨x,hx⟩ := root_real hg he hr (t/T)
  rw [amplitude,signedFactor,← Complex.ofReal_div,den_real,hx,Complex.ofReal_re,
    Real.sqrt_mul (quotient_pos _).le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_cpow (quotient_pos _).le,Complex.ofReal_cpow (cosh_pos _).le]
  push_cast
  ring


lemma strip_window (hw : PaleyWiener h M) (hg : Differentiable ℂ g)
    (hs : ∀ z, h z = g z ^ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, |z.im| ≤ edge →
      ‖h (z*Complex.I) / den z‖ * exp (|z.re|/2) ≤ D := by
  obtain ⟨C,hc,hC⟩ := band_bound hw
  obtain ⟨E,hE⟩ := compact_bound (fun z => h (z*Complex.I) / den z)
    (fun z hz => by
      have hh : Differentiable ℂ h := by rw [funext hs]; fun_prop
      exact ContinuousAt.div ((hh _).continuousAt.comp (by fun_prop : ContinuousAt
        (fun w : ℂ => w*Complex.I) z)) (den_diff _).continuousAt (den_ne hz))
  have hδ := δ_pos
  refine ⟨max (E*exp (1/2)) (C*4/δ),lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro z hz
  rcases le_total |z.re| 1 with hr|hr
  · apply le_trans _ (le_max_left _ _)
    exact mul_le_mul (hE z hz hr) (exp_le_exp.mpr (by linarith)) (exp_pos _).le
      ((norm_nonneg _).trans (hE z hz hr))
  have hn : z ≠ 0 := by intro h; norm_num [h] at hr
  have hp := norm_pos_iff.mpr (sinh_ne hz hn)
  have h1 : ‖z‖ ≤ exp |z.re| :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by
      unfold edge at hz
      linarith [Real.add_one_le_exp |z.re|])
  have h2 : exp (π/2*|z.re|) * exp |z.re| * exp (|z.re|/2) ≤ exp (π*|z.re|) := by
    rw [← exp_add,← exp_add]
    exact exp_le_exp.mpr (by nlinarith [abs_nonneg z.re,pi_gt_three])
  apply le_trans _ (le_max_right _ _)
  rw [den_eq hn,div_div_eq_mul_div,norm_div,norm_mul,div_mul_eq_mul_div,div_le_div_iff₀ hp hδ]
  calc
    _ ≤ C*exp (π/2*|z.re|) * exp |z.re| * exp (|z.re|/2) * δ := by gcongr; exact hC z
    _ = C * (δ*(exp (π/2*|z.re|) * exp |z.re| * exp (|z.re|/2))) := by ring
    _ ≤ C * (4*‖Complex.sinh (π*z)‖) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h2 hδ.le).trans
        (far_lower hz hr)) hc.le
    _ = _ := by ring

lemma hyp_strip (hz : |z.im| ≤ edge) :
    ‖Complex.sinh (π*z)‖^2 / ‖Complex.cosh (π*z)‖ ≤ exp (π*|z.re|)/δ := by
  have hδ := δ_pos
  have hc := hδ.trans_le (cosh_lower (pi_bound hz))
  have hs : ‖Complex.sinh (π*z)‖ ≤ cosh (π*z.re) := by
    rw [Complex.sinh,norm_div,Complex.norm_ofNat,cosh_eq]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply (norm_sub_le _ _).trans
    simp [Complex.norm_exp,Complex.mul_re]
  have he : δ*cosh (π*z.re) ≤ ‖Complex.cosh (π*z)‖ := by
    apply le_trans _ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [cosh_real_part,mul_comm]
    have h' := mul_le_mul_of_nonneg_left (cos_lower (pi_bound hz))
      (cosh_pos ((π:ℂ)*z).re).le
    simpa [Complex.mul_re] using h'
  rw [div_le_div_iff₀ hc hδ,pow_two,mul_assoc]
  exact mul_le_mul (hs.trans (cosh_upper _))
    ((mul_le_mul_of_nonneg_right hs hδ.le).trans (by rw [mul_comm]; exact he))
    (by positivity) (exp_pos _).le

lemma amplitude_sq (hs : ∀ z, h z = g z ^ 2) (T : ℝ) (z : ℂ) :
    ‖amplitude g T z‖^2 = ‖Complex.sinh (π*z)‖^2 / ‖Complex.cosh (π*z)‖ *
      ‖h (z/T * Complex.I) / den (z/T)‖ := by
  have hr (w : ℂ) : (w ^ (1/2:ℂ)) ^ (2:ℕ) = w := by
    rw [← Complex.cpow_mul_nat]
    norm_num
  rw [← norm_pow,amplitude,div_pow,mul_pow,mul_pow,hr,hr,← hs,norm_div,
    norm_mul,norm_mul,norm_pow,norm_div]
  ring

theorem amplitude_bound (hw : PaleyWiener h M) (hg : Differentiable ℂ g)
    (hs : ∀ z, h z = g z ^ 2) (ht : 1 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.im| ≤ edge →
      ‖amplitude g T z‖ ≤ C * exp ((π/2-1/(4*T))*|z.re|) := by
  obtain ⟨D,hd,hD⟩ := strip_window hw hg hs
  have hδ := δ_pos
  have ht' : 0 < T := by linarith
  refine ⟨√(D/δ),by positivity,fun z hz => ?_⟩
  have hf := hD _ (scaled_strip ht hz)
  rw [Complex.div_ofReal_re,abs_div,abs_of_pos ht'] at hf
  apply le_of_sq_le_sq _ (by positivity)
  rw [amplitude_sq hs,mul_pow,sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_right _ (exp_pos (|z.re|/T/2))
  rw [mul_assoc]
  calc
    _ ≤ exp (π*|z.re|)/δ * D :=
      mul_le_mul (hyp_strip hz) hf (by positivity) (by positivity)
    _ = _ := by
      rw [mul_assoc (D/δ),← exp_nat_mul,← exp_add]
      push_cast
      rw [show 2*((π/2-1/(4*T))*|z.re|) + |z.re|/T/2 = π*|z.re| by field_simp; ring]
      ring

#print axioms amplitude_bound

end Maass.Kuz
