import Maass.LogArea
import Maass.RadialCoefficient

/-!
# Gaussian averages on the upper half-plane

The radial weight has finite strictly positive mass, independent of the
centre. Its expression in log coordinates is the density used in the
Fourier calculation.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory UpperHalfPlane Set Filter Topology Matrix
open scoped UpperHalfPlane ENNReal
namespace Maass.Kuz
namespace Hyperbolic

def K (u : ℝ) (z w : ℍ) : ℝ :=
  √(exp u) * exp (-2 * π * exp u * cosh (dist z w))

lemma K_pos (u : ℝ) (z w : ℍ) : 0 < K u z w := by unfold K; positivity

lemma K_cont (u : ℝ) : Continuous (Function.uncurry (K u)) := by
  unfold Function.uncurry K
  fun_prop

lemma K_section (u : ℝ) (z : ℍ) : Continuous (K u z) := by unfold K; fun_prop

lemma K_symm (u : ℝ) (z w : ℍ) : K u z w = K u w z := by rw [K,K,dist_comm]

lemma K_sl (u : ℝ) (g : SpecialLinearGroup (Fin 2) ℝ) (z w : ℍ) :
    K u (g • z) (g • w) = K u z w := by
  have he : dist (g • z) (g • w) = dist z w := (isometry_smul ℍ g).dist_eq _ _
  rw [K,K,he]

lemma K_auto (u : ℝ) (g : Gamma) (z w : ℍ) :
    K u (g • z) (g • w) = K u z w :=
  K_sl u (SpecialLinearGroup.map (Int.castRingHom ℝ) g) z w

lemma K_log (u : ℝ) (z : ℍ) (p : Plane) :
    exp (-p.1) • K u z (LogArea.chart z.re p) =
      Radial.density u (log z.im) p.1 p.2 := by
  have he : (LogArea.chart z.re p).im = exp p.1 := congrArg Prod.fst (LogArea.coords z.re p)
  have hr : (LogArea.chart z.re p).re = z.re+p.2 := congrArg Prod.snd (LogArea.coords z.re p)
  rw [smul_eq_mul,K,cosh_dist',he,hr,Radial.density,Radial.gaussian,exp_log z.im_pos,exp_neg,
    ← div_eq_inv_mul]
  congr 3
  have hz := z.im_pos
  field_simp
  ring



lemma density_major (u t w : ℝ) {d : ℝ} (hd : 0 < d)
    (h₁ : d ≤ π*exp u/exp t) (h₂ : d ≤ π*exp u*exp t) :
    (∫ x, Radial.density u t w x) ≤
    √(exp t) * (exp w * ((2/d^2)*(1+exp w^2)⁻¹)) := by
  simp only [Radial.density,integral_div,
    Radial.gaussian_mass (exp_pos u) (exp_pos t) (exp_pos w)]
  have hb := (div_le_div_of_nonneg_right
    (Radial.exp_bound (exp_pos w) h₁ h₂) (sqrt_nonneg _)).trans (Radial.tail_le hd (exp_pos w))
  convert mul_le_mul_of_nonneg_left hb (sqrt_nonneg (exp t)) using 1
  · field_simp
    rw [sq_sqrt (exp_pos w).le]
  · ring

theorem K_integrable (u : ℝ) (z : ℍ) : Integrable (K u z) := by
  rw [LogArea.integrable_iff z.re]
  simp_rw [K_log]
  let t := log z.im
  let f := fun p : Plane => Radial.density u t p.1 p.2
  have hm : AEStronglyMeasurable f (volume.prod volume) :=
    (Radial.density_cont u t).aestronglyMeasurable
  rw [Measure.volume_eq_prod]
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ fun w => ?_,?_⟩
  · exact (Radial.gaussian_int (exp_pos u) (exp_pos t) (exp_pos w)).div_const (exp w)
  let d := min (π*exp u/exp t) (π*exp u*exp t)
  have hd : 0 < d := by unfold d; positivity
  let g := fun y : ℝ => (2/d^2) * (1+y^2)⁻¹
  have hg : IntegrableOn g (Ioi 0) := integrable_inv_one_add_sq.integrableOn.const_mul _
  have he := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (f:=exp) (f':=exp) (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [image_univ,Real.range_exp,integrableOn_univ] at he
  refine ((he.mp hg).const_mul (√(exp t))).mono' hm.norm.integral_prod_right'
    (ae_of_all _ fun w => ?_)
  have hp (x : ℝ) : 0 ≤ Radial.density u t w x := (Radial.density_pos _ _ _ _).le
  simp only [f,Real.norm_of_nonneg (hp _),Real.norm_of_nonneg (integral_nonneg hp),
    smul_eq_mul,abs_of_pos (exp_pos _)]
  exact density_major u t w hd (min_le_left _ _) (min_le_right _ _)

def mass (u : ℝ) := ∫ w, K u default w

lemma mass_pos (u : ℝ) : 0 < mass u := by
  letI := upper_open_pos
  exact integral_pos_of_integrable_nonneg_nonzero (K_section u default) (K_integrable _ _)
    (fun _ => (K_pos _ _ _).le) (K_pos u default default).ne'

lemma K_mass (u : ℝ) (z : ℍ) : (∫ w, K u z w) = mass u := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (SpecialLinearGroup (Fin 2) ℝ) default z
  have hp : MeasurePreserving (fun w : ℍ => g • w) :=
    measurePreserving_smul (SpecialLinearGroup.toGL g) volume
  have he : MeasurableEmbedding (fun w : ℍ => g • w) :=
    (isometry_smul ℍ g).isClosedEmbedding.measurableEmbedding
  rw [← hg,← hp.integral_comp he]
  simp only [K_sl]
  rfl

#print axioms K_mass
#print axioms mass_pos

end Hyperbolic

end Maass.Kuz
