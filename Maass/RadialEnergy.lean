import Maass.RadialEquation

/-!
# An untruncated energy estimate on the strip

The coefficient y²/(1+y²) is bounded at infinity and vanishes to
second order at zero. Thus all translated heights, including the
identity cell, admit a summable bound.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate
namespace Maass.Kuz
namespace Radial
open StripWeight HorizontalL2

def energy (W : Wave) (z : Plane) :=
  (Ioi 0 ×ˢ (univ : Set ℝ)).indicator
    (fun a => (a.1^2 / (1+a.1^2)) * ‖W a‖^2) z

lemma energy_meas (W : Wave) {μ : Measure Plane} : AEStronglyMeasurable (energy W) μ := by
  let s := Ioi (0:ℝ) ×ˢ (univ : Set ℝ)
  have hs : MeasurableSet s := measurableSet_Ioi.prod MeasurableSet.univ
  have hc : ContinuousOn (fun z : Plane => z.1^2 / (1+z.1^2) * ‖W z‖^2) s :=
    ((continuousOn_fst.pow 2).div (continuousOn_const.add (continuousOn_fst.pow 2))
      (fun z _ => by change (1:ℝ)+z.1^2 ≠ 0; positivity)).mul (W.cont.norm.pow 2)
  exact (aestronglyMeasurable_indicator_iff hs).mpr (hc.aestronglyMeasurable hs)

lemma energy_bound (W : Wave) (i : Cell) (z : Plane) (hy : 1/2 ≤ z.1) (hx : |z.2| ≤ 1) :
    ‖energy W (chart i z)‖ ≤ major 2 1 i * ‖W z‖^2 := by
  have hp : 0 < z.1 := by linarith
  by_cases h : chart i z ∈ Ioi (0:ℝ) ×ˢ (univ : Set ℝ)
  · rw [energy,indicator_of_mem h,W.invariant i z hp,Real.norm_of_nonneg (by positivity)]
    by_cases hz : W z = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    cases i with
    | inl =>
      simp only [major,Real.one_rpow]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    | inr i =>
      let b := (chart (.inr i) z).1
      have hb : 0 < b := h.1
      have he := StripWeight.chart_estimate W (σ:=2) (by norm_num) hb (.inr i) z hy hx
      have hm : chart (.inr i) z ∈ Ioc 0 b ×ˢ (univ : Set ℝ) := ⟨⟨hb,le_rfl⟩,mem_univ _⟩
      rw [StripWeight.energy,indicator_of_mem hm,W.invariant _ _ hp,Real.rpow_two,
        Real.norm_of_nonneg (by positivity)] at he
      apply (div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans
      exact le_of_mul_le_mul_right he (sq_pos_of_pos (norm_pos_iff.mpr hz))
  · rw [energy,indicator_of_notMem h,norm_zero]
    exact mul_nonneg (major_nn _ zero_lt_one i) (sq_nonneg _)

variable {W : Wave} {v : Surface}

theorem energy_integrable (hw : ⇑v =ᵐ[quotientArea] W.f) :
    Integrable (energy W) area := by
  have hi : Integrable (fun z => ‖v z‖^2) quotientArea :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hbound (i : Cell) :
      ∀ᵐ z ∂quotientArea, ‖(energy W ∘ chart i) z‖ ≤ major 2 1 i * ‖v z‖^2 := by
    filter_upwards [region,hw] with z hz he
    rw [he]
    exact energy_bound W i z hz.1 hz.2
  have hcomp (i : Cell) : Integrable (energy W ∘ chart i) quotientArea :=
    (hi.const_mul _).mono' ((energy_meas W).comp_aemeasurable
      (chart_meas i).aemeasurable) (hbound i)
  rw [← fundamental.covers,integrable_sum_measure_iff]
  refine ⟨fun i => (integrable_map_measure (energy_meas W)
    (chart_meas i).aemeasurable).mpr (hcomp i),?_⟩
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
    ?_ ((major_sum (σ:=2) (by norm_num) 1).mul_right (∫ z, ‖v z‖^2 ∂quotientArea))
  intro i
  rw [integral_map (chart_meas i).aemeasurable (energy_meas W).norm,
    ← integral_const_mul]
  exact integral_mono_ae (hcomp i).norm (hi.const_mul _) (hbound i)



lemma mean_integrable (hw : ⇑v =ᵐ[quotientArea] W.f) :
    IntegrableOn (fun y : ℝ => (1+y^2)⁻¹ * mean W y) (Ioi 0) := by
  have hi := energy_integrable hw
  rw [area,integrable_withDensity_iff_integrable_smul' jac_meas jac_lt,flat] at hi
  apply hi.integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp : 0 < y := hy
  have he (x : ℝ) : energy W (y,x) = (y^2 / (1+y^2)) * ‖W (y,x)‖^2 :=
    indicator_of_mem (show (y,x) ∈ Ioi (0:ℝ) ×ˢ (univ:Set ℝ) from ⟨hy,mem_univ _⟩) _
  simp only [jac,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / y^2),smul_eq_mul,he,
    mean,μ,integral_const_mul]
  field_simp

lemma mode_meas (W : Wave) :
    AEStronglyMeasurable (Gap.mode W 1) volume := by
  have he (u : ℝ) : Gap.mode W 1 u = conj (W.coeff 1 (exp u)) / (√(exp u):ℂ) := by
    have h := W.circle_coeff (exp_pos u) 1
    rw [Nat.cast_one] at h
    rw [Gap.mode,h]
  have hc : Continuous (fun u => W.coeff 1 (exp u)) :=
    (W.coeff_cont 1).comp_continuous Real.continuous_exp (fun _ => exp_pos _)
  rw [funext he]
  exact (hc.star.div (by fun_prop)
    (fun u => Complex.ofReal_ne_zero.mpr (by positivity))).aestronglyMeasurable

#print axioms mean_integrable



lemma tail_le {d y : ℝ} (hd : 0 < d) (hy : 0 < y) :
    exp (-(d * (y + y⁻¹))) / √y ≤ y * (2/d^2) * (1+y^2)⁻¹ := by
  have hs : √y ≤ 1 + y^2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [sq_nonneg (y-1),sq_nonneg (y^2)]⟩
  have hx : 0 ≤ d*(y + y⁻¹) := by positivity
  have he : (d*(y + y⁻¹))^2 ≤ 2 * exp (d*(y + y⁻¹)) := by
    nlinarith [quadratic_le_exp_of_nonneg hx]
  have ht : exp (-(d*(y + y⁻¹))) ≤ 2/(d*(y+y⁻¹))^2 := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact he
  apply (div_le_div_of_nonneg_right ht (sqrt_nonneg y)).trans
  have hy' : y ≤ √y * (1+y^2) := by
    nlinarith [mul_le_mul_of_nonneg_left hs (sqrt_nonneg y),Real.sq_sqrt hy.le]
  rw [show y+y⁻¹ = (1+y^2)/y by field_simp; ring]
  field_simp
  simpa only [mul_comm (√y)] using hy'

lemma first_le (W : Wave) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    tail d t * ‖Gap.mode W 1 t‖ ≤
    exp t * ((2/d^2)*((1+exp t^2)⁻¹ + (1+exp t^2)⁻¹ * mean W (exp t))) := by
  have hf := W.circle_coeff (exp_pos t) 1
  rw [Nat.cast_one] at hf
  have hb := StripWeight.bessel W (exp_pos t) {1}
  rw [Finset.sum_singleton] at hb
  rw [Gap.mode,hf,norm_div,Complex.norm_conj,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _),tail,exp_neg t]
  have hc : ‖W.coeff 1 (exp t)‖ ≤ 1 + mean W (exp t) := by
    nlinarith [sq_nonneg (‖W.coeff 1 (exp t)‖-1)]
  have hh := mul_le_mul (tail_le hd (exp_pos t)) hc (norm_nonneg _) (by positivity)
  convert hh using 1 <;> ring

theorem admissible (hw : ⇑v =ᵐ[quotientArea] W.f) : Admissible (Gap.mode W 1) := by
  refine ⟨mode_meas W,fun d hd => ?_⟩
  let g := fun y : ℝ => (2/d^2) * ((1+y^2)⁻¹ + (1+y^2)⁻¹ * mean W y)
  have hi : IntegrableOn g (Ioi 0) :=
    (integrable_inv_one_add_sq.integrableOn.add (mean_integrable hw)).const_mul _
  have he := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (f:=exp) (f':=exp) (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [image_univ,Real.range_exp,integrableOn_univ] at he
  refine (he.mp hi).mono' (AEStronglyMeasurable.mul (by unfold tail; fun_prop) (mode_meas W).norm)
    (ae_of_all _ fun t => ?_)
  rw [smul_eq_mul,abs_of_pos (exp_pos _),Real.norm_of_nonneg (by unfold tail; positivity)]
  exact first_le W hd t

#print axioms admissible

end Radial


namespace Joint.Smoothing

/-- The only analytic identity required here is on frequency one of
the continuous eigenvectors of the smoothing family. -/
def FirstTransform (s : Smoothing ℝ) : Prop :=
  ∀ (v : levelCusp) (χ : ℝ → ℂ), v ≠ 0 → (∀ i, s.op i v = χ i • v) →
    ∀ W : Wave, ⇑v.val =ᵐ[quotientArea] W.f → Radial.Eigen χ (Gap.mode W 1)

theorem of_transform (s : Smoothing ℝ) (h : s.FirstTransform) : Nonempty ModeBasis :=
  s.of_radial fun v χ hv he W hw => ⟨Radial.admissible hw,h v χ hv he W hw⟩

#print axioms of_transform
end Joint.Smoothing
end Maass.Kuz
