import Maass.PeriodCancellation
import Maass.SquareCompact

/-!
# Uniform bound for Gaussian convolution in the cusp

Cancellation in each horizontal slice gives an evaluation bound in
terms of the norm on the quotient. The bound is uniform at all heights
at least one half.
-/
noncomputable section
set_option autoImplicit false
open Real Set MeasureTheory Filter Topology
namespace Maass.Kuz
namespace Cancellation
open HorizontalL2 StripWeight

def stripConstant := ∑' i, major 2 1 i

lemma stripConstant_nn : 0 ≤ stripConstant :=
  tsum_nonneg (fun _ => major_nn _ zero_lt_one _)

variable {W : Wave} {v : Surface}

lemma strip_energy (hw : ⇑v =ᵐ[quotientArea] W.f) :
    (∫ z, Radial.energy W z ∂area) ≤ stripConstant * ‖v‖^2 := by
  have hi : Integrable (fun z => ‖v z‖^2) quotientArea :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have he := Radial.energy_integrable hw
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  rw [← fundamental.covers] at he ⊢
  rw [integral_sum_measure he.norm,stripConstant,← tsum_mul_right]
  obtain ⟨h₁,h₂⟩ := integrable_sum_measure_iff.mp he
  apply h₂.tsum_le_tsum _ ((major_sum (σ:=2) (by norm_num) 1).mul_right _)
  intro i
  have hc := (integrable_map_measure (Radial.energy_meas W)
    (chart_meas i).aemeasurable).mp (h₁ i)
  rw [integral_map (chart_meas i).aemeasurable (Radial.energy_meas W).norm,
    SquareCompact.surface_norm,← integral_const_mul]
  apply integral_mono_ae hc.norm (hi.const_mul _)
  filter_upwards [region,hw] with z hz hv
  rw [hv]
  exact Radial.energy_bound W i z hz.1 hz.2

lemma strip_mean (hw : ⇑v =ᵐ[quotientArea] W.f) :
    (∫ y in Ioi (0:ℝ), (1+y^2)⁻¹ * mean W y) ≤ stripConstant * ‖v‖^2 := by
  refine le_trans (le_of_eq ?_) (strip_energy hw)
  have hi := Radial.energy_integrable hw
  rw [area,integrable_withDensity_iff_integrable_smul' jac_meas jac_lt,flat] at hi
  rw [area,integral_withDensity_eq_integral_toReal_smul jac_meas jac_lt,flat,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp : 0 < y := hy
  have he (x : ℝ) : Radial.energy W (y,x) = (y^2 / (1+y^2)) * ‖W (y,x)‖^2 :=
    indicator_of_mem (show (y,x) ∈ Ioi (0:ℝ) ×ˢ (univ:Set ℝ) from ⟨hy,mem_univ _⟩) _
  simp only [jac,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / y^2),smul_eq_mul,he,
    mean,μ,integral_const_mul]
  field_simp

#print axioms strip_mean


def factor (u : ℝ) := 2 * √(exp u) * (1 + 8/(π * exp u)^2)

lemma factor_pos (u : ℝ) : 0 < factor u := by unfold factor; positivity

lemma vertical {a y z : ℝ} (ha : 0 < a) (hy : 1/2 ≤ y) (hz : 0 < z) :
    exp (-π*a*(y/z+z/y)) * (1+z^2) ≤ (1+8/(π*a)^2) * z^2 := by
  have hy' : 0 < y := by linarith
  let r := π*a/(2*z)
  have hr : 0 < r := by unfold r; positivity
  have hq : r ≤ π*a*(y/z+z/y) := by
    rw [show r = π*a*((1/2)/z) by unfold r; ring]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hy hz.le).trans (le_add_of_nonneg_right (by positivity)))
      (by positivity)
  have ha' : exp (-π*a*(y/z+z/y)) ≤ exp (-r) := by
    rw [neg_mul,neg_mul]
    exact exp_le_exp.mpr (neg_le_neg hq)
  have hm : exp (-r) ≤ 2/r^2 := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    nlinarith [quadratic_le_exp_of_nonneg hr.le]
  have he : 2/r^2 = (8/(π*a)^2)*z^2 := by unfold r; field_simp; ring
  have hl := ha'.trans (hm.trans_eq he)
  have hu := ha'.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hr.le))
  nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg z)]

lemma point_bound (W : Wave) (u t w : ℝ) (ht : 1/2 ≤ exp t) :
    2 * Radial.density u t w 0 * Radial.average W w ≤
      factor u * (exp w * ((1+exp w^2)⁻¹ + (1+exp w^2)⁻¹ * mean W (exp w))) := by
  have hl := vertical (exp_pos u) ht (exp_pos w)
  have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * √(exp u) by positivity)
  have he : 2 * Radial.density u t w 0 ≤ factor u * (exp w * (1+exp w^2)⁻¹) := by
    simp only [Radial.density,Radial.gaussian,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,factor]
    rw [← mul_div_assoc,← mul_assoc (2 * _ * _) (exp w),← div_eq_mul_inv,
      div_le_div_iff₀ (exp_pos w) (by positivity)]
    convert hh using 1 <;> ring
  have hx := mul_le_mul he (Radial.average_le W w) (Radial.average_nonneg W w)
    (by have := factor_pos u; positivity)
  convert hx using 1
  ring



def base := ∫ y in Ioi (0:ℝ), (1+y^2)⁻¹

lemma base_nn : 0 ≤ base := by
  exact integral_nonneg (fun _ => by positivity)

def bound (u r : ℝ) := factor u * (base + stripConstant * r^2)

lemma bound_mono (u : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    bound u r ≤ bound u s :=
  mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs 2) stripConstant_nn) _)
    (factor_pos u).le

lemma convolution_bound {v : levelCusp} (hw : ⇑v.val =ᵐ[quotientArea] W.f)
    (u t x : ℝ) (ht : 1/2 ≤ exp t)
    (hi : Integrable (fun p => Radial.integrand W u t p x)) :
    ‖Radial.convolution u W.f t x‖ ≤ bound u ‖v‖ := by
  let f := fun p : Plane => (Radial.density u t p.1 p.2:ℂ) * W (exp p.1,x+p.2)
  have hphase : ‖e (-x)‖ = 1 := by simp [e,Complex.norm_exp]
  have he : Integrable f := by
    have hc : Continuous f :=
      (Complex.continuous_ofReal.comp (Radial.density_cont u t)).mul
        (W.cont.comp_continuous (by fun_prop) (fun _ => ⟨exp_pos _,mem_univ _⟩))
    exact hi.congr' hc.aestronglyMeasurable (ae_of_all _ fun p => by
      simp only [Radial.integrand,f,norm_mul,hphase,one_mul])
  change ‖∫ p, f p‖ ≤ _
  rw [Measure.volume_eq_prod] at he ⊢
  rw [integral_prod f he]
  let g := fun y : ℝ => (1+y^2)⁻¹ + (1+y^2)⁻¹ * mean W y
  have hg : IntegrableOn g (Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn.add (Radial.mean_integrable hw)
  have h₁ := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (f:=exp) (f':=exp) (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn g
  have h₂ := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (f:=exp) (f':=exp) (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [image_univ,Real.range_exp,integrableOn_univ] at h₁
  rw [image_univ,Real.range_exp,setIntegral_univ] at h₂
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae he.integral_prod_left.norm
    ((h₁.mp hg).const_mul (factor u)) ?_).trans ?_)
  · filter_upwards [he.prod_right_ae] with w hw'
    rw [abs_of_pos (exp_pos _),smul_eq_mul]
    exact (slice_bound hw u t w x hw').trans (point_bound W u t w ht)
  · rw [integral_const_mul,← h₂,bound]
    apply mul_le_mul_of_nonneg_left _ (factor_pos _).le
    dsimp only [g]
    rw [integral_add integrable_inv_one_add_sq.integrableOn (Radial.mean_integrable hw)]
    exact add_le_add le_rfl (strip_mean hw)

#print axioms convolution_bound



theorem wave_bound {v : levelCusp} (hw : ⇑v.val =ᵐ[quotientArea] W.f) {V : Wave} {u : ℝ}
    (h : ∀ t, ∀ᵐ x ∂μ, Radial.convolution u W.f t x = V (exp t,x))
    (z : Plane) (hz : 1/2 ≤ z.1) : ‖V z‖ ≤ bound u ‖v‖ := by
  obtain ⟨y,x⟩ := z
  change 1/2 ≤ y at hz
  have hy : 0 < y := by linarith
  let t := log y
  have ht : exp t = y := exp_log hy
  let g := fun b => ‖V (y,b)‖
  have hc : Continuous g := (V.horizontal hy).norm
  let B := bound u ‖v‖
  have he : (fun b => max (g b) B) =ᵐ[μ] fun _ => B := by
    filter_upwards [h t,(Radial.abs_integrable hw u t).prod_left_ae] with b hb hi
    rw [ht] at hb
    exact max_eq_right (by
      simpa only [hb] using convolution_bound hw u t b (by rwa [ht]) hi)
  have he' := he.filter_mono
    (ae_mono (Measure.restrict_mono (show Ioo (0:ℝ) 1 ⊆ Ioc 0 1 from Ioo_subset_Ioc_self) le_rfl))
  have hle : Ioo (0:ℝ) 1 ⊆ {b | g b ≤ B} := fun b hb =>
    max_eq_right_iff.mp (Measure.eqOn_open_of_ae_eq he' isOpen_Ioo
      (hc.max continuous_const).continuousOn continuousOn_const hb)
  have hm : fold x ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    unfold fold
    push_cast
    constructor <;> linarith [Int.le_ceil x,Int.ceil_lt_add_one x]
  have hd : g (fold x) ≤ B := closure_minimal hle (isClosed_le hc continuous_const) hm
  have hv : V (y,fold x) = V (y,x) := by
    simpa [chart,mat,frac] using V.invariant (.inl ()) (y,x) hy
  exact (congrArg norm hv.symm).le.trans hd

#print axioms wave_bound

end Cancellation

end Maass.Kuz
