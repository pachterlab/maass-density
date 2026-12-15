import Maass.KLExpansion

/-!
# Fourier transform of the kernel in the Laplace transform of K

The substitution v = sigmoid u converts the Fourier transform of the
logistic density into a beta integral. The difference of two translates
of the sigmoid is sinh x / (cosh u + cosh x). Integration by parts
evaluates its transform without a contour crossing any poles.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate
namespace Maass.Kuz

def planeK (t u : ℝ) := Complex.exp (-(t:ℂ)*Complex.I*u)
def logisticD (u : ℝ) := sigmoid u * (1-sigmoid u)
def logisticWave (t u : ℝ) := planeK t u * logisticD u

lemma planeK_norm (t u : ℝ) : ‖planeK t u‖ = 1 := by
  simp [planeK,Complex.norm_exp,Complex.mul_re]

lemma logisticD_pos (u : ℝ) : 0 < logisticD u :=
  mul_pos (sigmoid_pos _) (sub_pos.mpr (sigmoid_lt_one _))

lemma logisticD_bound (u : ℝ) : logisticD u ≤ exp (-|u|) := by
  have h (x : ℝ) : sigmoid (-x) ≤ exp (-x) := by
    rw [← sigmoid_mul_rexp_neg]
    exact mul_le_of_le_one_left (exp_pos _).le (sigmoid_le_one _)
  rw [logisticD,← sigmoid_neg]
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu]
    exact (mul_le_of_le_one_left (sigmoid_nonneg _) (sigmoid_le_one _)).trans (h u)
  rw [abs_of_nonpos hu]
  have h' := h (-u)
  rw [neg_neg] at h' ⊢
  exact (mul_le_of_le_one_right (sigmoid_nonneg _) (sigmoid_le_one _)).trans h'

lemma logisticWave_int (t : ℝ) : Integrable (logisticWave t) := by
  refine (exp_abs_int one_pos).mono' ?_ (ae_of_all _ fun u => ?_)
  · have hc : Continuous sigmoid := continuous_sigmoid
    unfold logisticWave planeK logisticD
    fun_prop
  rw [logisticWave,norm_mul,planeK_norm,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (logisticD_pos _).le,neg_one_mul]
  exact logisticD_bound u

lemma logistic_beta (t : ℝ) :
    (∫ u : ℝ, logisticWave t u) =
      Complex.Gamma (1-t*Complex.I) * Complex.Gamma (1+t*Complex.I) := by
  rw [Complex.Gamma_mul_Gamma_eq_betaIntegral (by simp) (by simp),
    show (1:ℂ)-t*Complex.I+(1+t*Complex.I)=1+1 by ring,
    Complex.Gamma_add_one 1 one_ne_zero,Complex.Gamma_one,one_mul,one_mul,
    Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← Real.range_sigmoid,← image_univ]
  rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (hasDerivAt_sigmoid x).hasDerivWithinAt) sigmoid_injective.injOn,
    setIntegral_univ]
  apply integral_congr_ae
  filter_upwards with u
  have hx : (1:ℂ)-↑(sigmoid u) = ↑(sigmoid (-u)) := by
    rw [sigmoid_neg,Complex.ofReal_sub,Complex.ofReal_one]
  erw [abs_of_pos (logisticD_pos u),Complex.real_smul,hx,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (sigmoid_pos _).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (sigmoid_pos _).ne'),
    ← Complex.ofReal_log (sigmoid_nonneg _),← Complex.ofReal_log (sigmoid_nonneg _),
    ← sigmoid_mul_rexp_neg,log_mul (sigmoid_pos u).ne' (exp_pos _).ne',
    log_exp,← Complex.exp_add,logisticWave,planeK,mul_comm]
  congr 2
  push_cast
  ring

lemma logistic_reflection (t : ℝ) :
    ↑(sinh (π*t)) * (∫ u : ℝ, logisticWave t u) = ↑(π*t) := by
  by_cases ht : t = 0
  · simp [ht]
  have ht' : (t:ℂ)*Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hn : (↑(sinh (π*t)):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by simp [ht,pi_ne_zero])
  rw [logistic_beta,add_comm (1:ℂ),Complex.Gamma_add_one _ ht',mul_comm (Complex.Gamma _),
    mul_assoc (↑t*Complex.I),Complex.Gamma_mul_Gamma_one_sub,← mul_assoc (π:ℂ),
    Complex.sin_mul_I,← Complex.ofReal_mul,← Complex.ofReal_sinh]
  rw [Complex.ofReal_mul]
  field_simp


def gapK (x u : ℝ) := sigmoid (u+x) - sigmoid (u-x)
def gapWave (t x u : ℝ) := planeK t u * gapK x u

lemma gap_eq (x u : ℝ) : gapK x u = sinh x / (cosh u + cosh x) := by
  have h : 0 < cosh u + cosh x := add_pos (cosh_pos _) (cosh_pos _)
  rw [eq_div_iff h.ne',gapK,sigmoid_def,sigmoid_def,neg_add,neg_sub,
    exp_add,exp_sub,cosh_eq,cosh_eq,sinh_eq,exp_neg,exp_neg]
  field_simp
  ring

lemma cosh_exp_lower (u : ℝ) : exp |u| ≤ 2*cosh u := by
  rw [← cosh_abs,cosh_eq]
  linarith [exp_pos (-|u|)]

lemma cosh_inv_bound (x u : ℝ) :
    1/(cosh u+cosh x) ≤ 2 * exp (-1*|u|) := by
  rw [neg_one_mul,exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ (add_pos (cosh_pos _) (cosh_pos _)) (exp_pos _)]
  linarith [cosh_exp_lower u,cosh_pos x]

lemma gapWave_int (t x : ℝ) : Integrable (gapWave t x) := by
  have hc : Continuous sigmoid := continuous_sigmoid
  refine ((exp_abs_int one_pos).const_mul (|sinh x| * 2)).mono'
    (by unfold gapWave planeK gapK; fun_prop) (ae_of_all _ fun u => ?_)
  rw [gapWave,norm_mul,planeK_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,gap_eq,
    abs_div,abs_of_pos (add_pos (cosh_pos _) (cosh_pos _)),mul_assoc]
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (cosh_inv_bound x u) (abs_nonneg (sinh x))

lemma shifted_logistic (t x u : ℝ) :
    planeK t u * ↑(logisticD (u+x)) = planeK t (-x) * logisticWave t (u+x) := by
  rw [logisticWave,← mul_assoc,planeK,planeK,planeK,← Complex.exp_add]
  push_cast
  ring_nf

lemma gap_deriv (t x u : ℝ) :
    HasDerivAt (gapWave t x)
      ((-(t:ℂ)*Complex.I)*gapWave t x u +
        (planeK t (-x) * logisticWave t (u+x) - planeK t x * logisticWave t (u-x))) u := by
  have ha : HasDerivAt (planeK t) (planeK t u * (-t*Complex.I)) u := by
    unfold planeK
    simpa using (((hasDerivAt_id' (u:ℂ)).const_mul (-(t:ℂ)*Complex.I)).cexp.comp_ofReal)
  have hb : HasDerivAt (gapK x) (logisticD (u+x)-logisticD (u-x)) u := by
    simpa [gapK,logisticD,Function.comp_def] using
      (((hasDerivAt_sigmoid (u+x)).comp u ((hasDerivAt_id' u).add_const x)).sub
        ((hasDerivAt_sigmoid (u-x)).comp u ((hasDerivAt_id' u).sub_const x)))
  have he := shifted_logistic t (-x) u
  rw [neg_neg,← sub_eq_add_neg] at he
  rw [← he,← shifted_logistic]
  convert ha.mul hb.ofReal_comp using 1
  rw [Complex.ofReal_sub,gapWave]
  ring

lemma gap_limit (t x : ℝ) (l : Filter ℝ)
    (hl : Tendsto (fun u => |u|) l atTop) :
    Tendsto (gapWave t x) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hl)
  have he : Tendsto (fun u => |sinh x| * (2*exp (-1*|u|))) l (𝓝 0) := by
    simpa [Function.comp_def] using (hh.const_mul 2).const_mul |sinh x|
  refine squeeze_zero (fun _ => norm_nonneg _) (fun u => ?_) he
  rw [gapWave,norm_mul,planeK_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,gap_eq,
    abs_div,abs_of_pos (add_pos (cosh_pos _) (cosh_pos _))]
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (cosh_inv_bound x u) (abs_nonneg (sinh x))


lemma planeK_sub (t x : ℝ) :
    planeK t (-x) - planeK t x = 2*↑(sin (t*x))*Complex.I := by
  rw [planeK,planeK,Complex.ofReal_neg,Complex.ofReal_sin,Complex.ofReal_mul,
    show -(t:ℂ)*Complex.I*(-↑x) = (↑t*↑x)*Complex.I by ring,
    show -(t:ℂ)*Complex.I*↑x = -(↑t*↑x)*Complex.I by ring,
    Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  ring

theorem gap_transform (t x : ℝ) :
    ↑(sinh (π*t)) * (∫ u : ℝ, gapWave t x u) = 2*(π:ℂ)*↑(sin (t*x)) := by
  by_cases ht : t = 0
  · simp [ht]
  have ha := (gapWave_int t x).const_mul (-(t:ℂ)*Complex.I)
  have hb := ((logisticWave_int t).comp_add_right x).const_mul (planeK t (-x))
  have hc := ((logisticWave_int t).comp_sub_right x).const_mul (planeK t x)
  have hl := gap_limit t x atBot
    (tendsto_neg_atBot_atTop.congr' (by filter_upwards [eventually_le_atBot (0:ℝ)]
                                       with u hu using (abs_of_nonpos hu).symm))
  have hr := gap_limit t x atTop
    (tendsto_id.congr' (by filter_upwards [eventually_ge_atTop (0:ℝ)]
                           with u hu using (abs_of_nonneg hu).symm))
  have he := integral_of_hasDerivAt_of_tendsto (gap_deriv t x) (ha.add (hb.sub hc)) hl hr
  erw [integral_add ha (hb.sub hc),integral_sub hb hc,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add_right_eq_self (logisticWave t),
    integral_sub_right_eq_self (logisticWave t),← sub_mul,planeK_sub,sub_zero] at he
  have hf := logistic_reflection t
  rw [Complex.ofReal_mul π t] at hf
  apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero)
  linear_combination (norm := ring!) -↑(sinh (π*t)) * he +
    (2*↑(sin (t*x))*Complex.I) * hf

#print axioms gap_transform

end Maass.Kuz
