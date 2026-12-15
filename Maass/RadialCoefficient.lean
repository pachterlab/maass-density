import Maass.RadialGaussian
import Maass.RadialEnergy

/-!
# First Fourier coefficient of a radial convolution

Integrate first in the horizontal coordinate of the wave over a period.
Translation produces a phase, leaving the Fourier integral of the
Gaussian in the horizontal displacement.
-/
noncomputable section
set_option autoImplicit false
open Real Set MeasureTheory Filter Topology
open scoped ComplexConjugate
namespace Maass.Kuz
namespace Radial
open HorizontalL2 StripWeight

lemma shift_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : Function.Periodic f 1) (t : ℝ) :
    (∫ x, f (x+t) ∂μ) = ∫ x, f x ∂μ := by
  unfold μ
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_comp_add_right,
    zero_add,add_comm (1:ℝ) t,h.intervalIntegral_add_eq _ 0,zero_add]

lemma mode_period (W : Wave) (w : ℝ) :
    (∫ x, e (-x) * W (exp w,x) ∂μ) = Gap.mode W 1 w * (√(exp w):ℂ) := by
  have h := W.circle_coeff (exp_pos w) 1
  rw [Nat.cast_one] at h
  rw [Gap.mode,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity)),h,Wave.coeff]
  erw [← integral_conj (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul,starRingEnd_self_apply,Nat.cast_one,one_mul]
  congr 1
  rw [e,e,← Complex.exp_conj]
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,map_ofNat,Complex.ofReal_neg]
  ring_nf

lemma shift_mode (W : Wave) (w t : ℝ) :
    (∫ x, e (-x) * W (exp w,x+t) ∂μ) = e t * (Gap.mode W 1 w * (√(exp w):ℂ)) := by
  have hp : Function.Periodic (fun x => e (-x) * W (exp w,x)) 1 := by
    intro x
    have hw : W (exp w,x+1) = W (exp w,x) := W.periodic (exp_pos _) x
    have hi : e (-1) = 1 := by simpa using e_int (-1)
    dsimp only
    rw [hw,neg_add,e_add,hi,mul_one]
  rw [← mode_period,← shift_period hp t]
  erw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc,← e_add,show t + -(x+t) = -x by ring]



def average (W : Wave) (w : ℝ) := ∫ x, ‖W (exp w,x)‖ ∂μ

lemma average_le (W : Wave) (w : ℝ) : average W w ≤ 1 + mean W (exp w) := by
  have hc := (W.horizontal (exp_pos w)).norm
  have ho : (∫ _x, (1:ℝ) ∂μ) = 1 := by simp [μ,Measure.real]
  unfold average mean
  rw [← ho,← integral_add (integrable_const _) ((hc.pow 2).integrableOn_Ioc)]
  refine integral_mono (hc.integrableOn_Ioc) ((integrable_const _).add (hc.pow 2).integrableOn_Ioc)
    (fun x => ?_)
  dsimp only
  nlinarith [sq_nonneg (‖W (exp w,x)‖-1)]

lemma average_nonneg (W : Wave) (w : ℝ) : 0 ≤ average W w :=
  integral_nonneg fun _ => norm_nonneg _

def density (u t w d : ℝ) := gaussian (exp u) (exp t) (exp w) d / exp w

lemma density_cont (u t : ℝ) : Continuous (fun p : Plane => density u t p.1 p.2) := by
  unfold density gaussian
  fun_prop (disch:=intros; positivity)

lemma density_pos (u t w d : ℝ) : 0 < density u t w d := by
  unfold density gaussian
  positivity

def integrand (W : Wave) (u t : ℝ) (p : Plane) (x : ℝ) : ℂ :=
  e (-x) * ((density u t p.1 p.2 : ℂ) * W (exp p.1,x+p.2))

lemma integrand_cont (W : Wave) (u t : ℝ) :
    Continuous (Function.uncurry (integrand W u t)) := by
  have hc : Continuous (fun p : Plane × ℝ => W (exp p.1.1,p.2+p.1.2)) :=
    W.cont.comp_continuous (by fun_prop) (fun _ => ⟨exp_pos _,mem_univ _⟩)
  exact Continuous.mul (by unfold e; fun_prop)
    ((Complex.continuous_ofReal.comp ((density_cont u t).comp continuous_fst)).mul hc)

lemma integral_norm (W : Wave) (u t : ℝ) (p : Plane) :
    (∫ x, ‖integrand W u t p x‖ ∂μ) = density u t p.1 p.2 * average W p.1 := by
  have hp : Function.Periodic (fun x => ‖W (exp p.1,x)‖) 1 :=
    fun x => congrArg norm (W.periodic (exp_pos _) x)
  simp only [integrand,norm_mul,Complex.norm_real,Real.norm_of_nonneg (density_pos _ _ _ _).le,
    show ∀ x, ‖e x‖ = 1 by intro x; simp [e,Complex.norm_exp],one_mul]
  erw [integral_const_mul,shift_period hp p.2]
  rfl



lemma exp_bound {a y z d : ℝ} (hz : 0 < z)
    (hd : d ≤ π * a / y) (he : d ≤ π * a * y) :
    exp (-π*a*(y/z+z/y)) ≤ exp (-(d*(z+z⁻¹))) := by
  apply exp_le_exp.mpr
  rw [neg_mul,neg_mul,neg_le_neg_iff,mul_add d]
  convert add_le_add (mul_le_mul_of_nonneg_right hd hz.le)
    (mul_le_mul_of_nonneg_right he (inv_nonneg.mpr hz.le)) using 1
  ring

lemma mass_bound (W : Wave) (u t w d : ℝ) (hd : 0 < d)
    (h₁ : d ≤ π*exp u/exp t) (h₂ : d ≤ π*exp u*exp t) :
    (∫ x, density u t w x * average W w) ≤
      √(exp t) * (exp w * ((2/d^2) * ((1+exp w^2)⁻¹ + (1+exp w^2)⁻¹ * mean W (exp w)))) := by
  simp only [density,integral_mul_const, integral_div,
    gaussian_mass (exp_pos u) (exp_pos t) (exp_pos w)]
  have hb := (div_le_div_of_nonneg_right
    (exp_bound (exp_pos w) h₁ h₂) (sqrt_nonneg _)).trans
    (tail_le hd (exp_pos w))
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul hb (average_le W w) (average_nonneg W w) (by positivity))
    (sqrt_nonneg (exp t))
  convert hh using 1
  · have hs := Real.sq_sqrt (exp_pos w).le
    field_simp
    rw [hs]
  · ring



variable {v : Surface} {W : Wave}

lemma abs_integrable (hw : ⇑v =ᵐ[quotientArea] W.f) (u t : ℝ) :
    Integrable (Function.uncurry (integrand W u t)) (volume.prod μ) := by
  have hc := integrand_cont W u t
  have hm : AEStronglyMeasurable (Function.uncurry (integrand W u t)) (volume.prod μ) :=
    hc.aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ fun p => ?_,?_⟩
  · exact (hc.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc
  have hi := hm.norm.integral_prod_right'
  simp only [Function.uncurry,integral_norm] at hi ⊢
  rw [Measure.volume_eq_prod] at hi ⊢
  refine (integrable_prod_iff hi).mpr ⟨ae_of_all _ fun w => ?_,?_⟩
  · exact ((gaussian_int (exp_pos u) (exp_pos t) (exp_pos w)).div_const (exp w)).mul_const (average W w)
  let d := min (π*exp u/exp t) (π*exp u*exp t)
  have hd : 0 < d := by unfold d; positivity
  let g := fun y : ℝ => (2/d^2) * ((1+y^2)⁻¹ + (1+y^2)⁻¹ * mean W y)
  have hg : IntegrableOn g (Ioi 0) :=
    (integrable_inv_one_add_sq.integrableOn.add (mean_integrable hw)).const_mul _
  have he := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (f:=exp) (f':=exp) (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [image_univ,Real.range_exp,integrableOn_univ] at he
  refine ((he.mp hg).const_mul (√(exp t))).mono' hi.norm.integral_prod_right'
    (ae_of_all _ fun w => ?_)
  have hp (x : ℝ) : 0 ≤ density u t w x * average W w :=
    mul_nonneg (density_pos _ _ _ _).le (average_nonneg _ _)
  simp only [Real.norm_of_nonneg (hp _), Real.norm_of_nonneg (integral_nonneg hp),
    smul_eq_mul,abs_of_pos (exp_pos _)]
  exact mass_bound W u t w d hd (min_le_left _ _) (min_le_right _ _)

#print axioms abs_integrable

end Radial

end Maass.Kuz
