import Maass.RadialEnergy
import Maass.Macdonald

/-!
# Composition of the symmetric radial kernels

The product in the intermediate log height is an exponential in
exp(s) and exp(-s). Interchanging the two scales translates s.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Set Filter Topology
namespace Maass.Kuz
namespace Radial
namespace Compose

def left (t u v r : ℝ) := exp t * exp u + exp v * exp r
def right (t u v r : ℝ) := exp t / exp u + exp u / exp t + exp v / exp r + exp r / exp v

lemma left_pos (t u v r : ℝ) : 0 < left t u v r := by unfold left; positivity

lemma formula (t u v r s : ℝ) :
    weight t u s * weight s v r =
    exp (-π * (left t u v r / exp s + right t u v r * exp s)) := by
  unfold weight phase part left right
  rw [← exp_add]
  apply congrArg Real.exp
  simp only [exp_sub,exp_add]
  ring

lemma invariant (t u v r : ℝ) :
    left t u v r * right t u v r = left t v u r * right t v u r := by
  unfold left right
  field_simp
  ring

lemma translate (t u v r s : ℝ) :
    weight t u (s+log (left t u v r / left t v u r)) *
    weight (s+log (left t u v r / left t v u r)) v r = weight t v s * weight s u r := by
  have hp := left_pos t u v r
  have hq := left_pos t v u r
  rw [formula,formula,exp_add s,exp_log (div_pos hp hq)]
  have he : right t u v r * (exp s * (left t u v r / left t v u r)) =
      right t v u r * exp s := by
    field_simp
    nlinarith [invariant t u v r]
  rw [he,show left t u v r / (exp s * (left t u v r / left t v u r)) =
    left t v u r / exp s by field_simp]

theorem kernel (t u v r : ℝ) :
    (∫ s, weight t u s * weight s v r) = ∫ s, weight t v s * weight s u r := by
  have he := integral_add_right_eq_self (μ:=volume) (fun s => weight t u s * weight s v r)
    (log (left t u v r / left t v u r))
  simpa only [translate] using he.symm

#print axioms kernel



lemma tail_int {d : ℝ} (hd : 0 < d) : Integrable (tail d) := by
  refine (sch_line_int hd 0).norm.congr (ae_of_all _ fun s => ?_)
  simp [sch,tail,← Complex.ofReal_neg,← Complex.ofReal_exp,
    ← Complex.ofReal_add,← Complex.ofReal_mul]

def cost (t u v : ℝ) := 20 / (π * exp (t+u) * rate 0 v)^2

lemma rate_product (t u v s : ℝ) :
    part t u s * rate s v = π * exp (t+u) * rate 0 v := by
  have he : rate s v = exp s * rate 0 v := by
    simp only [rate,zero_add,zero_sub,exp_sub,exp_add,exp_neg,← mul_div_assoc,
      mul_min_of_nonneg _ _ (exp_pos s).le]
    ring_nf
  rw [he,part,exp_sub]
  field_simp

lemma first_bound (t u v s : ℝ) :
    weight t u s * (2/(rate s v)^2) ≤ cost t u v * tail (rate t u) s := by
  have hp := phase_pos t u s
  have ha : part t u s ≤ phase t u s := by
    unfold phase
    linarith [part_pos t s u,part_pos u s t]
  have hb := Schlafli.absorb hp.le
  have hh : part t u s ^ 2 * weight t u s ≤ 10 * tail (rate t u) s := by
    apply (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (part_pos t u s).le ha 2).trans (le_add_of_nonneg_right hp.le))
      (exp_pos _).le).trans
    apply hb.trans
    unfold tail
    gcongr
    exact phase_lower le_rfl _ _
  rw [cost,← rate_product t u v s]
  have h₁ := part_pos t u s
  have h₂ := rate_pos s v
  field_simp
  nlinarith



open StripWeight

def majorant (W : Wave) (r : ℝ) :=
  exp r * ((1+exp r^2)⁻¹ + (1+exp r^2)⁻¹ * mean W (exp r))

lemma majorant_nn (W : Wave) (r : ℝ) : 0 ≤ majorant W r := by
  have hh : 0 ≤ mean W (exp r) := integral_nonneg fun _ => sq_nonneg _
  unfold majorant
  positivity

variable {W : Wave} {x : Surface}

lemma majorant_int (hw : ⇑x =ᵐ[quotientArea] W.f) : Integrable (majorant W) := by
  let g := fun y : ℝ => (1+y^2)⁻¹ + (1+y^2)⁻¹ * mean W y
  have hi : IntegrableOn g (Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn.add (mean_integrable hw)
  have he := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (f:=exp) (f':=exp) (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [image_univ,Real.range_exp,integrableOn_univ] at he
  simpa only [smul_eq_mul,abs_of_pos (exp_pos _)] using he.mp hi

def pair (t u v : ℝ) (F : ℝ → ℂ) (s r : ℝ) :=
  ((weight t u s * weight s v r : ℝ):ℂ) * F r

lemma pair_bound (W : Wave) (t u v s r : ℝ) :
    ‖pair t u v (Gap.mode W 1) s r‖ ≤
      (cost t u v * tail (rate t u) s) * majorant W r := by
  have h₁ : 0 ≤ weight t u s := (exp_pos _).le
  have h₂ : 0 ≤ weight s v r := (exp_pos _).le
  rw [pair,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg h₁ h₂),mul_assoc]
  have he := (bounds (le_refl s) v r).1
  rw [Real.norm_of_nonneg h₂] at he
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
    (first_le W (rate_pos s v) r)) h₁).trans ?_
  convert mul_le_mul_of_nonneg_right (first_bound t u v s) (majorant_nn W r) using 1
  unfold majorant
  ring

lemma pair_int (hw : ⇑x =ᵐ[quotientArea] W.f) (t u v : ℝ) :
    Integrable (Function.uncurry (pair t u v (Gap.mode W 1))) (volume.prod volume) := by
  apply (((tail_int (rate_pos t u)).const_mul (cost t u v)).mul_prod (majorant_int hw)).mono'
  · have hh : Continuous (fun p : Plane => ((weight t u p.1 * weight p.1 v p.2:ℝ):ℂ)) := by
      unfold weight phase part
      fun_prop
    exact hh.aestronglyMeasurable.mul
      ((mode_meas W).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  exact ae_of_all _ fun p => pair_bound W t u v p.1 p.2

#print axioms pair_int



lemma product (F : ℝ → ℂ) (t u v : ℝ) :
    transform (transform F v) u t = ∫ s, ∫ r, pair t u v F s r := by
  unfold transform
  apply integral_congr_ae
  filter_upwards with s
  simp only [applyWeight,pair,Complex.ofReal_mul,mul_assoc]
  erw [integral_const_mul]
  rfl

theorem commute (hw : ⇑x =ᵐ[quotientArea] W.f) (t u v : ℝ) :
    transform (transform (Gap.mode W 1) v) u t =
      transform (transform (Gap.mode W 1) u) v t := by
  rw [product,product,integral_integral_swap (pair_int hw t u v),
    integral_integral_swap (pair_int hw t v u)]
  apply integral_congr_ae
  filter_upwards with r
  unfold pair
  erw [integral_mul_const,integral_mul_const,integral_complex_ofReal,integral_complex_ofReal,
    kernel t u v r]

#print axioms commute

end Compose
end Radial

end Maass.Kuz
