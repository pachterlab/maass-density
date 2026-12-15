import Maass.Macdonald

/-!
# Gaussian integrations for the orbital pairing

Use the same transform parameter d > 0 on the geometric and cosine
sides, and keep the common scalar outside both kernels.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate
namespace Maass.Kuz

def heatScale (d : ℝ) := √(π/d) * exp (-(2*π^2/d))

lemma gaussian_phase {d : ℝ} (hd : 0 < d) (a : ℝ) :
    (∫ u : ℝ, e (a*u) * ↑(exp (-d*u^2))) =
      ↑(√(π/d) * exp (-(π^2*a^2/d))) := by
  have h := fourierIntegral_gaussian (b := (d:ℂ)) (by simpa using hd) (↑(2*π*a):ℂ)
  have h1 (u : ℝ) : e (a*u) * ↑(exp (-d*u^2)) =
      Complex.exp (Complex.I * ↑(2*π*a) * ↑u) * Complex.exp (-(d:ℂ)*↑u^2) := by
    unfold e
    push_cast
    ring_nf
  simp_rw [h1]
  rw [h,sqrt_eq_rpow,Complex.ofReal_mul (_ ^ ((1:ℝ)/2)),Complex.ofReal_cpow (by positivity)]
  push_cast
  congr 2
  ring

lemma gaussian_cos {d : ℝ} (hd : 0 < d) (a : ℝ) :
    (∫ u : ℝ, cos (2*π*(a*u)) * exp (-d*u^2)) = √(π/d) * exp (-(π^2*a^2/d)) := by
  have hi : Integrable (fun u : ℝ => e (a*u) * ↑(exp (-d*u^2))) := by
    refine (integrable_exp_neg_mul_sq hd).mono' (by unfold e; fun_prop) ?_
    filter_upwards with u
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    simp [e,Complex.norm_exp,Complex.mul_re]
  have h := congrArg Complex.re (gaussian_phase hd a)
  rw [Complex.ofReal_re] at h
  rw [← h]
  change _ = RCLike.re (∫ u : ℝ, e (a*u) * ↑(exp (-d*u^2)))
  erw [← integral_re hi]
  apply integral_congr_ae
  filter_upwards with u
  change _ = (e (a*u) * ↑(exp (-d*u^2))).re
  rw [e,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    mul_right_comm _ Complex.I,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_mul,
    ← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re]

lemma heatScale_pos {d : ℝ} (hd : 0 < d) : 0 < heatScale d := by unfold heatScale; positivity

lemma heat_cos {d : ℝ} (hd : 0 < d) (v : ℝ) :
    (∫ q : ℝ, cos (4*π*q*cosh v) * exp (-d*q^2)) =
      heatScale d * exp (-(2*π*(π/d))*cosh (2*v)) := by
  simp_rw [show ∀ q : ℝ, 4*π*q*cosh v = 2*π*(2*cosh v*q) from fun q => by ring]
  rw [gaussian_cos hd,heatScale,mul_assoc,← exp_add,cosh_two_mul,sinh_sq]
  congr 2
  ring

lemma heat_geometry {d y v : ℝ} (hd : 0 < d) (hy : 0 < y) (hv : 0 < v) :
    (↑(√(y*v)):ℂ) * (∫ u : ℝ, e (-(y+v)*u) * ↑(exp (-(d*y*v)*(1+u^2)))) =
      ↑(heatScale d * macWeight y (π/d) v) := by
  have he (u : ℝ) : e (-(y+v)*u) * ↑(exp (-(d*y*v)*(1+u^2))) =
      ↑(exp (-(d*y*v))) * (e (-(y+v)*u) * ↑(exp (-(d*y*v)*u^2))) := by
    rw [mul_add,mul_one,exp_add,Complex.ofReal_mul,mul_left_comm]
  simp_rw [he]
  erw [integral_const_mul,gaussian_phase (show 0 < d*y*v by positivity)]
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul]
  congr 1
  have hf : √(y*v) * √(π/(d*y*v)) = √(π/d) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [heatScale,macWeight,mul_assoc (√(π/d)),← exp_add,
    show √(y*v) * (exp (-(d*y*v)) * (√(π/(d*y*v)) * exp (-(π^2* (-(y+v))^2/(d*y*v))))) =
      (√(y*v) * √(π/(d*y*v))) * (exp (-(d*y*v)) * exp (-(π^2* (-(y+v))^2/(d*y*v)))) by ring,
    hf,← exp_add]
  congr 2
  field_simp
  ring

#print axioms heat_geometry
#print axioms heat_cos


def heatWeight (z v : ℝ) := exp (-(2*π*z)*cosh (2*v))

lemma heat_int {z : ℝ} (hz : 0 < z) : Integrable (heatWeight z) := by
  refine (integrable_exp_neg_mul_sq (show 0 < π*z by positivity)).mono'
    (by unfold heatWeight; fun_prop) (ae_of_all _ fun v => ?_)
  rw [heatWeight,Real.norm_of_nonneg (exp_pos _).le,exp_le_exp,cosh_eq]
  linarith [mul_le_mul_of_nonneg_left (two_cosh (2*v)) (show 0 ≤ π*z by positivity)]

lemma heat_recombine (z t v : ℝ) :
    ↑(cos (2*t*v) * heatWeight z v) =
      (sch (π*z) t ↑(2*v) + sch (π*z) t ↑(2*(-v))) / 2 := by
  have he (u : ℝ) : sch (π*z) t ↑(2*u) =
      ↑(heatWeight z u) * Complex.exp (-(↑(2*t*u):ℂ)*Complex.I) := by
    rw [sch_real_line,heatWeight,Complex.ofReal_exp,← Complex.exp_add,cosh_eq]
    congr 1
    push_cast
    ring
  have hh : heatWeight z (-v) = heatWeight z v := by simp [heatWeight]
  rw [he,he,hh,Complex.exp_mul_I,Complex.exp_mul_I,mul_neg (2*t),Complex.ofReal_neg,neg_neg,
    Complex.cos_neg,Complex.sin_neg,Complex.ofReal_mul,Complex.ofReal_cos]
  ring

lemma heat_wave (t : ℝ) {z : ℝ} (hz : 0 < z) :
    ↑(∫ v, cos (2*t*v) * heatWeight z v) = waveK t z := by
  let f := fun x : ℝ => sch (π*z) t x
  have h := sch_line_int (mul_pos pi_pos hz) t
  have hi : Integrable (fun v : ℝ => f (2*v)) :=
    (integrable_comp_mul_left_iff f (by norm_num : (2:ℝ) ≠ 0)).mpr h
  rw [← integral_complex_ofReal]
  simp_rw [heat_recombine]
  erw [integral_div,integral_add hi hi.comp_neg,
    integral_neg_eq_self (fun v : ℝ => f (2*v)),Measure.integral_comp_mul_left f,
    abs_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num),Complex.real_smul,wave_integral _ hz]
  unfold f
  push_cast
  ring!

lemma cosine_interchange {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (p : ℝ → ℝ → ℝ) (hp : Continuous (Function.uncurry p)) :
    (∫ x, (∫ y, f y * cos (p x y)) * g x) =
      ∫ y, f y * ∫ x, cos (p x y) * g x := by
  have hi : Integrable (Function.uncurry (fun x y => f y * cos (p x y) * g x)) := by
    have hh := hg.mul_prod hf
    apply hh.norm.mono'
    · have he : AEStronglyMeasurable (fun q : ℝ × ℝ => cos (p q.1 q.2)) volume :=
        (Real.continuous_cos.comp hp).aestronglyMeasurable
      exact (he.mul hh.aestronglyMeasurable).congr (ae_of_all _ fun _ => by
        simp only [Function.uncurry,Pi.mul_apply]; ring)
    filter_upwards with q
    simp only [Function.uncurry,Real.norm_eq_abs,abs_mul]
    rw [mul_comm |g _|]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) (abs_nonneg _)
  have h := integral_integral_swap hi
  simp_rw [integral_mul_const] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards with y
  simp_rw [mul_assoc,integral_const_mul]


open Maass.Density

def gaussianMean (B : ℝ → ℂ) (d : ℝ) :=
  ∫ q : ℝ, B (q^2) * ↑(exp (-d*q^2))

def heatSpectrum (w : ℝ → ℝ) (T z : ℝ) :=
  (2/(π:ℂ)^2) * ∫ t, ↑(integrand w T t) * waveK t z

lemma gaussian_osc {G : ℝ → ℝ → ℝ} {T d : ℝ} (hg : Integrable (G T)) (hd : 0 < d) :
    gaussianMean (fun r => osc G T (4*π*√r)) d =
      ↑(heatScale d * ∫ v, G T v * heatWeight (π/d) v) := by
  have he (q v : ℝ) : cos (4*π*√(q^2)*cosh v) = cos (4*π*q*cosh v) := by
    rw [sqrt_sq_eq_abs]
    rcases abs_cases q with h|h
    · rw [h.1]
    rw [h.1,mul_neg,neg_mul,cos_neg]
  have h := cosine_interchange hg (integrable_exp_neg_mul_sq hd)
    (fun q v => 4*π*q*cosh v) (by unfold Function.uncurry; fun_prop)
  have hi (v : ℝ) : (∫ q : ℝ, cos (4*π*q*cosh v) * exp (-d*q^2)) =
      heatScale d * heatWeight (π/d) v := heat_cos hd v
  unfold gaussianMean osc
  simp_rw [he,← Complex.ofReal_mul]
  erw [integral_complex_ofReal,h]
  simp_rw [hi,mul_left_comm (G T _) (heatScale d),integral_const_mul]

lemma heat_transform {w : ℝ → ℝ} {T z : ℝ} (hi : Integrable (integrand w T)) (hz : 0 < z) :
    ↑(∫ v, transform w T v * heatWeight z v) = heatSpectrum w T z := by
  have h := cosine_interchange hi (heat_int hz) (fun v t => 2*t*v)
    (by unfold Function.uncurry; fun_prop)
  unfold transform
  simp_rw [mul_assoc (2/π^2)]
  unfold integrand at h
  rw [integral_const_mul,h,Complex.ofReal_mul,← integral_complex_ofReal]
  unfold heatSpectrum integrand
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_pow]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.ofReal_mul,heat_wave t hz]

theorem gaussian_kernel {w : ℝ → ℝ} {T d : ℝ} (hd : 0 < d)
    (hi : Integrable (integrand w T)) (hg : Integrable (transform w T)) :
    gaussianMean (localKernel w T) d =
      ↑(heatScale d) * heatSpectrum w T (π/d) := by
  unfold localKernel
  rw [gaussian_osc hg hd,Complex.ofReal_mul,heat_transform hi (by positivity)]

theorem gaussian_window {h : ℂ → ℂ} {M : ℕ} (hw : PaleyWiener h M) (hm : 1 ≤ M) :
    ∀ᶠ T : ℝ in atTop, ∀ d : ℝ, 0 < d →
      gaussianMean (localKernel (window h) T) d =
        ↑(heatScale d) * heatSpectrum (window h) T (π/d) := by
  have ha := hw.data.admissible hm
  have he := even_window hw.data.even
  obtain ⟨_,_,hg⟩ := transform_moments ha he (hw.data.vanishes hm)
    (transform_decay ha he hw.strip_bounds)
  filter_upwards [hg,eventually_gt_atTop (0:ℝ)] with T hT ht
  have hi := (hT.1 0 (Nat.zero_le _)).1
  simp only [pow_zero,mul_one] at hi
  exact fun _ hd => gaussian_kernel hd (integrand_int ha ht) hi

#print axioms gaussian_window

end Maass.Kuz
