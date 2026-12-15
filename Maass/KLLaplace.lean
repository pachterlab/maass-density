import Maass.KLBeta

/-!
# Laplace transform of K at a hyperbolic cosine

Both hyperbolic sine factors stay on the left, so the identity holds
at x = 0 and t = 0. The proof uses an absolutely convergent double
integral and the Fourier transform of the sigmoid difference.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate
namespace Maass.Kuz

def laplaceRate (x u : ℝ) := 2*π*(cosh u + cosh x)
def laplaceTerm (t x y u : ℝ) := planeK t u * ↑(exp (-laplaceRate x u*y))
def laplaceK (t x y : ℝ) := waveK t y * ↑(exp (-(2*π*cosh x)*y))

lemma rate_pos (x u : ℝ) : 0 < laplaceRate x u :=
  mul_pos (by positivity) (add_pos (cosh_pos _) (cosh_pos _))

lemma laplaceTerm_norm (t x y u : ℝ) :
    ‖laplaceTerm t x y u‖ = exp (-laplaceRate x u*y) := by
  rw [laplaceTerm,norm_mul,planeK_norm,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le]

lemma laplaceTerm_mass (x u : ℝ) :
    (∫ y in Ioi (0:ℝ), exp (-laplaceRate x u*y)) = 1/laplaceRate x u := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (rate_pos _ _)),mul_zero,exp_zero,neg_div_neg_eq]

lemma laplaceTerm_int (t x : ℝ) : Integrable (Function.uncurry (laplaceTerm t x))
    ((volume.restrict (Ioi 0)).prod volume) := by
  apply (integrable_prod_iff' (by
    unfold Function.uncurry laplaceTerm planeK laplaceRate
    fun_prop)).mpr
  constructor
  · refine ae_of_all _ fun u => ?_
    have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (rate_pos x u)) 0
    unfold IntegrableOn at hi
    exact hi.mono' (by unfold Function.uncurry laplaceTerm planeK laplaceRate; fun_prop)
      (ae_of_all _ fun y => (laplaceTerm_norm t x y u).le)
  simp only [Function.uncurry,laplaceTerm_norm,laplaceTerm_mass]
  refine ((exp_abs_int one_pos).const_mul (1/π)).mono' ?_ (ae_of_all _ fun u => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold laplaceRate
    fun_prop
  rw [Real.norm_of_nonneg (by exact div_nonneg one_pos.le (rate_pos x u).le)]
  calc
    _ = 1/(2*π) * (1/(cosh u+cosh x)) := by rw [laplaceRate,div_mul_div_comm,one_mul]
    _ ≤ 1/(2*π) * (2*exp (-1*|u|)) := by gcongr; exact cosh_inv_bound x u
    _ = _ := by ring

lemma laplaceK_eq (t x : ℝ) {y : ℝ} (hy : 0 < y) :
    laplaceK t x y = 1/2 * ∫ u : ℝ, laplaceTerm t x y u := by
  erw [laplaceK,wave_integral t hy,mul_assoc,← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  rw [laplaceTerm,planeK,sch,Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,
    ← Complex.exp_add,laplaceRate,cosh_eq u,cosh_eq x]
  congr 1
  push_cast
  ring

lemma laplaceTerm_eq (t x u : ℝ) :
    ↑(2*π*sinh x) * (∫ y in Ioi (0:ℝ), laplaceTerm t x y u) = gapWave t x u := by
  unfold laplaceTerm
  erw [integral_const_mul,integral_complex_ofReal,laplaceTerm_mass,gapWave,gap_eq,
    mul_left_comm,← Complex.ofReal_mul]
  congr 2
  have hp := add_pos (cosh_pos u) (cosh_pos x)
  unfold laplaceRate
  field_simp

theorem laplace_transform (t x : ℝ) :
    ↑(2*sinh (π*t)*sinh x) * (∫ y in Ioi (0:ℝ), laplaceK t x y) = ↑(sin (t*x)) := by
  have he : (∫ y in Ioi (0:ℝ), laplaceK t x y) =
      1/2 * ∫ u : ℝ, ∫ y in Ioi (0:ℝ), laplaceTerm t x y u := by
    erw [← integral_integral_swap (laplaceTerm_int t x),← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hy => laplaceK_eq t x hy
  have h := gap_transform t x
  simp_rw [← laplaceTerm_eq] at h
  erw [integral_const_mul] at h
  rw [he]
  push_cast at h ⊢
  apply mul_left_cancel₀ (show (2:ℂ)*π ≠ 0 from mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))
  linear_combination (norm := ring!) h

#print axioms laplace_transform

end Maass.Kuz
