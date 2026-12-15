import Maass.Theorem12

/-! # Signed and absolute moments of the Kuznetsov transform -/

noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real MeasureTheory FourierTransform
open scoped ContDiff

namespace Maass.Density

/-- Smooth factorization at zero on the real line. -/
def Vanishes (w : ℝ → ℝ) (m : ℕ) :=
  ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ x, w x = x^(2*m) * f x

/-- Pointwise estimate predicted by the strip shift and integration by parts. -/
def TransformDecay (w : ℝ → ℝ) (m : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, ∀ v,
    |transform w T v| * exp (|v| * (15/16)) ≤ A * T^2 * bump (T*v)^(m+1)

variable {w : ℝ → ℝ} {m : ℕ}

def integrand (w : ℝ → ℝ) (T t : ℝ) := t * w (t/T) * tanh (π*t)

def scaled (w : ℝ → ℝ) (T x : ℝ) : ℂ := ↑((2/π) * integrand w T (π*x))



lemma integrand_int (hw : Admissible w) {T : ℝ} (ht : 0 < T) :
    Integrable (integrand w T) := by
  have h1 : Integrable (fun t => t * w (t/T)) := by
    have h := (hw.integrable.comp_div ht.ne').const_mul T
    convert h using 1
    ext t
    dsimp
    field_simp
  apply h1.mul_bdd (c := 1)
  · apply Continuous.aestronglyMeasurable
    simp only [tanh_eq_sinh_div_cosh]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => (cosh_pos _).ne')
  · exact ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact (abs_tanh_lt_one _).le

lemma scaled_int (hw : Admissible w) {T : ℝ} (ht : 0 < T) : Integrable (scaled w T) :=
  (((integrand_int hw ht).comp_mul_left' pi_pos.ne').const_mul (2/π)).ofReal

lemma scaled_cont (hw : Admissible w) (T : ℝ) : Continuous (scaled w T) := by
  have hw' := hw.continuous
  unfold scaled integrand
  simp only [tanh_eq_sinh_div_cosh]
  fun_prop (disch := first | exact (cosh_pos _).ne' | intro; exact (cosh_pos _).ne')

lemma scaled_even (he : Function.Even w) (T : ℝ) : Function.Even (scaled w T) := by
  intro x
  unfold scaled integrand
  rw [mul_neg,neg_div,he,mul_neg,tanh_neg,neg_mul,neg_mul_neg]

lemma transform_eq (hw : Admissible w) (he : Function.Even w) {T : ℝ} (ht : 0 < T)
    (v : ℝ) : 𝓕 (scaled w T) v = (transform w T v : ℂ) := by
  let g := scaled w T
  have h1 : 𝓕 g (-v) = 𝓕 g v := by
    rw [Real.fourier_eq',Real.fourier_eq',← integral_neg_eq_self]
    simp [g,scaled_even he T _]
  have hreal : ↑(𝓕 g v).re = 𝓕 g v := by
    rw [← Complex.conj_eq_iff_re]
    nth_rw 2 [← h1]
    rw [Real.fourier_eq',Real.fourier_eq']
    erw [← integral_conj (𝕜 := ℂ) (μ := (volume : Measure ℝ))]
    simp [smul_eq_mul,← Complex.exp_conj,g,scaled,map_ofNat]
    rfl
  rw [← hreal]
  congr 1
  rw [Real.fourier_eq']
  have hi : Integrable (fun x : ℝ => Complex.exp (↑(-2*π*inner ℝ x v) * Complex.I) • g x) := by
    apply (scaled_int hw ht).norm.mono'
    · have hg : Continuous g := scaled_cont hw T
      fun_prop
    · filter_upwards with x
      simp [Complex.norm_exp,g]
  change RCLike.re (∫ x : ℝ, Complex.exp (↑(-2*π*inner ℝ x v) * Complex.I) • g x) = _
  erw [← integral_re hi]
  let f := fun t => integrand w T t * cos (2*t*v)
  calc
    _ = ∫ x : ℝ, (2/π) * f (π*x) := by
      apply integral_congr_ae
      filter_upwards with x
      change (Complex.exp (↑(-2 * π * inner ℝ x v)*Complex.I) * scaled w T x).re = _
      have hh : inner ℝ x v = v*x := by rfl
      rw [scaled,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
        Complex.exp_ofReal_mul_I_re,hh,show -2 * π * (v*x) = -(2*(π*x)*v) by ring,cos_neg]
      unfold f
      ring
    _ = _ := by
      rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr pi_pos),
        smul_eq_mul]
      change (2/π)*(π⁻¹ * ∫ t, f t) = (2/π^2)*(∫ t, f t)
      ring


lemma iterated_cast (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    iteratedDeriv j (fun x => (g x : ℂ)) = fun x => ((iteratedDeriv j g x : ℝ) : ℂ) := by
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    have he : deriv (fun x => (g x : ℂ)) = fun x => ((deriv g x : ℝ) : ℂ) := by
      funext x
      have hd := ((contDiff_infty_iff_deriv.mp hg).1 x).hasDerivAt
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd).deriv
    rw [iteratedDeriv_succ',he,ih _ (contDiff_infty_iff_deriv.mp hg).2,iteratedDeriv_succ']

lemma flat_scaled (hv : Vanishes w m) (T : ℝ) {j : ℕ} (hj : j ≤ 2*m) :
    iteratedDeriv j (scaled w T) 0 = 0 := by
  obtain ⟨p,hp,h⟩ := hv
  let g := fun x : ℝ => (2/π) * π * (π/T)^(2*m) * p (π*x/T) * tanh (π*(π*x))
  have hg : ContDiff ℝ ∞ g := by
    unfold g
    simp only [tanh_eq_sinh_div_cosh]
    fun_prop (disch := first | exact (cosh_pos _).ne' | intro; exact (cosh_pos _).ne')
  let f := fun x : ℝ => x^(2*m+1)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have he : scaled w T = fun x => ((f*g) x : ℂ) := by
    funext x
    rw [scaled,integrand,h,Pi.mul_apply,show π * x / T = π / T * x by ring,mul_pow]
    unfold f g
    rw [show π / T * x = π*x/T by ring]
    congr 1
    ring
  rw [he,iterated_cast (f*g) (hf.mul hg)]
  dsimp only
  rw [iteratedDeriv_mul (n := j)
    (hf.of_le (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)) |>.contDiffAt)
    (hg.of_le (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)) |>.contDiffAt)]
  suffices (∑ i ∈ range (j+1), (j.choose i:ℝ) * iteratedDeriv i f 0 *
      iteratedDeriv (j-i) g 0) = 0 by rw [this,Complex.ofReal_zero]
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  rw [show f = (fun x : ℝ => x^(2*m+1)) from rfl,iteratedDeriv_pow,
    zero_pow (by omega),mul_zero,mul_zero,zero_mul]

lemma signed_moment (hw : Admissible w) (he : Function.Even w) (hv : Vanishes w m)
    {T : ℝ} (ht : 0 < T)
    (hi : ∀ j ≤ 2*m, Integrable (fun v => transform w T v * v^j)) {j : ℕ} (hj : j ≤ 2*m) :
    (∫ v : ℝ, transform w T v * v^j) = 0 := by
  let f := scaled w T
  have hF : ∀ j : ℕ, (j:ℕ∞) ≤ ((2*m:ℕ):ℕ∞) →
      Integrable (fun v : ℝ => v^j • 𝓕 f v) := by
    intro i h
    simp_rw [show ∀ v, 𝓕 f v = (transform w T v:ℂ) from transform_eq hw he ht]
    convert (hi i (ENat.coe_le_coe.mp h)).ofReal (𝕜 := ℂ) using 1
    funext v
    simp [Complex.real_smul,mul_comm]
  have hi' : Integrable (𝓕 f) := by simpa using hF 0 (by simp)
  have hinv : 𝓕 (𝓕 f) = f := by
    funext t
    simpa only [Real.fourierInv_eq_fourier_neg,neg_neg,scaled_even he T _,f] using
      (scaled_int hw ht).fourierInv_fourier_eq hi' (scaled_cont hw T |>.continuousAt (x := -t))
  have hd : iteratedDeriv j (𝓕 (𝓕 f)) 0 = 0 := by rw [hinv]; exact flat_scaled hv T hj
  rw [Real.iteratedDeriv_fourier hF (ENat.coe_le_coe.mpr hj),Real.fourier_eq'] at hd
  let k := (-2*(π:ℂ)*Complex.I)^j
  have hk : k ≠ 0 := by unfold k; exact pow_ne_zero _ (by simp [pi_ne_zero])
  have hz : k * (↑(∫ v : ℝ, transform w T v * v^j):ℂ) = 0 := by
    erw [← integral_complex_ofReal,← integral_const_mul]
    refine Eq.trans ?_ hd
    apply integral_congr_ae
    filter_upwards with v
    simp [k,f,transform_eq hw he ht,smul_eq_mul,mul_pow]
    ring
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hk)


#print axioms flat_scaled
#print axioms signed_moment


lemma transform_cont (hw : Admissible w) {T : ℝ} (ht : 0 < T) :
    Continuous (transform w T) := by
  have hi := integrand_int hw ht
  unfold transform
  refine continuous_const.mul ?_
  apply continuous_of_dominated (bound := fun t => ‖integrand w T t‖) _ _ hi.norm
  · exact ae_of_all _ fun t => by fun_prop
  · intro v
    exact hi.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun t : ℝ => cos (2*t*v)).aestronglyMeasurable
  · intro v
    filter_upwards with t
    rw [norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

lemma absolute_bound {A T : ℝ} (ht : 1 ≤ T) (ha : 0 < A)
    (h : ∀ v, |transform w T v| * exp (|v| * (15/16)) ≤ A * T^2 * bump (T*v)^(m+1)) (v : ℝ) :
    |transform w T v| * size m v ≤ A * T^2 / T^(2*m) * bump (T*v) := by
  have hp : 0 < T := by linarith
  have hl : (T*v)^2 * bump (T*v) ≤ 1 := by
    unfold bump
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hu : ((T*v)^2 * bump (T*v))^m ≤ 1 := pow_le_one₀ (mul_nonneg (sq_nonneg _) (bump_pos _).le) hl
  have he : size m v ≤ |v|^(2*m) * exp (|v| * (15/16)) := by
    unfold size
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by norm_num)
      (abs_nonneg _))) (by positivity)
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  calc
    _ ≤ |v|^(2*m) * (A * T^2 * bump (T*v)^(m+1)) :=
      mul_le_mul_of_nonneg_left (h v) (by positivity)
    _ = (A*T^2 / T^(2*m) * bump (T*v)) * ((T*v)^2 * bump (T*v))^m := by
      rw [mul_pow ((T*v)^2),← pow_mul,mul_pow T]
      simp only [pow_mul, sq_abs]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_right (by unfold bump; positivity) hu


lemma transform_moments (hw : Admissible w) (he : Function.Even w) (hv : Vanishes w m)
    (hb : TransformDecay w m) : Moments (transform w) m := by
  obtain ⟨A,ha,h⟩ := hb
  refine ⟨A*π,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with T hT ht
  have hp : 0 < T := by linarith
  have hi := bump_integrable.comp_mul_left' hp.ne'
  have hcont := transform_cont hw hp
  have hu := absolute_bound ht ha hT
  have hbig : Integrable (fun v => |transform w T v| * size m v) :=
    (hi.const_mul (A*T^2 / T^(2*m))).mono'
      (by unfold size; fun_prop) (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs,abs_of_nonneg (by unfold size; positivity)]
        exact hu v)
  have hsmall : Integrable (transform w T) := by
    apply (hi.const_mul (A*T^2)).mono' hcont.aestronglyMeasurable
    filter_upwards with v
    rw [Real.norm_eq_abs]
    refine (le_mul_of_one_le_right (abs_nonneg _) (one_le_exp_iff.mpr
      (by positivity : (0:ℝ) ≤ |v| * (15/16)))).trans ((hT v).trans ?_)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (bump_pos _).le
      (pow_le_one₀ (bump_pos _).le (bump_le _))) (by positivity)
  have hj (j : ℕ) (hjm : j ≤ 2*m) : Integrable (fun v => transform w T v * v^j) := by
    apply (hsmall.norm.add hbig).mono' (by fun_prop)
    filter_upwards with v
    simp only [norm_mul,norm_pow,Real.norm_eq_abs,Pi.add_apply]
    rcases le_total |v| 1 with hv'|hv'
    · exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hv')).trans
        (le_add_of_nonneg_right (by unfold size; positivity))
    · exact (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hv' hjm).trans
        (Kernel.size_lower _ _)) (abs_nonneg _)).trans (le_add_of_nonneg_left (abs_nonneg _))
  refine ⟨fun j h' => ⟨hj j h',signed_moment hw he hv hp hj h'⟩,hbig,?_⟩
  refine (integral_mono hbig (hi.const_mul _) hu).trans (le_of_eq ?_)
  rw [integral_const_mul,Measure.integral_comp_mul_left,bump_integral,
    abs_of_pos (inv_pos.mpr hp),smul_eq_mul,rpow_sub hp,rpow_one,
    show 2*(m:ℝ) = ((2*m:ℕ):ℝ) by push_cast; rfl,rpow_natCast]
  field_simp

#print axioms transform_moments
end Maass.Density
