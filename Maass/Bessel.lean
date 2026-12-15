import Mathlib

/-!
Lemma 3.7, tested at the opposite end from the numerical check.
Set t = 2r. For each large t, send x to 0 from the right before
letting t grow. The printed correction would change the modulus at order
1/t. Gamma reflection shows the normalized modulus is constant up to an
exponentially small error.
-/
noncomputable section
open Filter Topology Real
open scoped ComplexConjugate
namespace Maass
namespace Bessel

def nu (t : ℝ) : ℂ := ↑t * Complex.I

def coeff (t : ℝ) : ℕ → ℂ
  | 0 => (Complex.Gamma (nu t + 1))⁻¹
  | n+1 => -coeff t n / ((n+1 : ℂ) * (nu t + (n+1:ℂ)))

/-- Frobenius series for J_{it}, with its unit-modulus power factored out. -/
def series (t x : ℝ) : ℂ := ∑' n : ℕ, coeff t n * (↑(x/2 : ℝ) : ℂ)^(2*n)
def J (t x : ℝ) : ℂ :=
  Complex.exp ((↑(t * log (x/2)) : ℂ) * Complex.I) * series t x

lemma gamma_arg (t : ℝ) (n : ℕ) : 1 ≤ ‖nu t + (n+1:ℂ)‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  simp [nu]

lemma coeff_formula (t : ℝ) (n : ℕ) :
    coeff t n = (-1)^n / ((n.factorial:ℂ) * Complex.Gamma (nu t + n + 1)) := by
  induction n with
  | zero => simp [coeff, one_div]
  | succ n ih =>
    have hn : nu t + (n+1:ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [gamma_arg t n])
    rw [coeff, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Complex.Gamma_add_one _ hn,
      ← add_assoc (nu t), pow_succ]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

lemma coeff_bound (t : ℝ) (n : ℕ) : ‖coeff t n‖ ≤ ‖coeff t 0‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [coeff.eq_2, norm_div, norm_neg, norm_mul]
    apply le_trans _ ih
    apply div_le_self (norm_nonneg _)
    apply one_le_mul_of_one_le_of_one_le _ (gamma_arg t n)
    apply le_trans _ (Complex.re_le_norm _)
    simp

lemma series_zero (t : ℝ) : series t 0 = coeff t 0 := by
  unfold series
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

lemma norm_J_limit (t : ℝ) :
    Tendsto (fun x => ‖J t x‖) (𝓝[>] 0) (𝓝 ‖coeff t 0‖) := by
  have hc : ContinuousOn (series t) (Set.Icc (-1) 1) := by
    apply continuousOn_tsum (u := fun n : ℕ => ‖coeff t 0‖ * (1/4:ℝ)^n)
    · intro i
      fun_prop
    · exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num)).mul_left _
    intro n x hx
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul]
    have h : |x/2|^2 ≤ 1/4 := by
      rw [sq_abs]
      nlinarith [hx.1,hx.2]
    exact mul_le_mul (coeff_bound t n) (pow_le_pow_left₀ (sq_nonneg _) h n)
      (by positivity) (norm_nonneg _)
  have h := hc.continuousAt (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1))
  simpa only [J, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, series_zero] using
    (h.norm.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0:ℝ)) _)

lemma gamma_norm {t : ℝ} (ht : 0 < t) :
    ‖Complex.Gamma (nu t + 1)‖^2 = π*t / sinh (π*t) := by
  have hn : nu t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.Gamma_conj,
    Complex.Gamma_add_one _ hn]
  have he : conj (nu t + 1) = 1 - nu t := by simp [nu]; ring
  rw [he, mul_assoc, Complex.Gamma_mul_Gamma_one_sub]
  unfold nu
  rw [← mul_assoc (π:ℂ), Complex.sin_mul_I, Complex.ofReal_div,
    Complex.ofReal_sinh, Complex.ofReal_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, ← mul_assoc]
  field_simp

def scaled (t : ℝ) := √t * exp (-(π*t/2)) * ‖coeff t 0‖

lemma scaled_sq {t : ℝ} (ht : 0 < t) :
    scaled t ^ 2 = (1 - exp (-(π*t)) ^ 2) / (2 * π) := by
  have hs := sinh_pos_iff.mpr (mul_pos pi_pos ht)
  rw [scaled, coeff, norm_inv, mul_pow, mul_pow, inv_pow, gamma_norm ht,
    sq_sqrt ht.le, inv_div]
  rw [sq, ← Real.exp_add, show -(π*t/2) + -(π*t/2) = -(π*t) by ring,
    Real.sinh_eq, Real.exp_neg]
  field_simp


def radius (t x : ℝ) := √(t^2+x^2)
def xi (z : ℝ) := √(1+z^2) + log (z/(1+√(1+z^2)))
def correction (t x : ℝ) :=
  1 + 1/(8 * radius t x) - 5*t^2/(24 * (radius t x)^3)
def mainTerm (c : ℂ) (t x : ℝ) : ℂ :=
  c * Complex.exp (↑(t * xi (x/t)) * Complex.I) *
    ↑(exp (π*t/2) / √(radius t x) * correction t x)
def err (t x : ℝ) :=
  exp (π*t/2) / (√(radius t x) * (radius t x)^2) +
    exp (-(π*t/2)) / √(radius t x)

/-- Even allowing an arbitrary lower threshold on the order. -/
def Printed : Prop :=
  ∃ (c : ℂ) (C N : ℝ), 0 < C ∧ ∀ t : ℝ, N ≤ t → 1 ≤ t →
    ∀ x : ℝ, 0 < x → ‖J t x - mainTerm c t x‖ ≤ C * err t x

lemma small_limit {c : ℂ} {C t : ℝ} (ht : 1 ≤ t)
    (h : ∀ x : ℝ, 0 < x → ‖J t x - mainTerm c t x‖ ≤ C * err t x) :
    |scaled t - ‖c‖ * (1 - 1/(12*t))| ≤ C * (1/t^2 + exp (-(π*t))) := by
  have hp : 0 < t := by linarith
  have hr : radius t 0 = t := by simp [radius, sqrt_sq hp.le]
  have hcorr : correction t 0 = 1 - 1/(12*t) := by
    unfold correction
    rw [hr]
    field_simp
    ring
  have hc : 0 ≤ 1 - 1/(12*t) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  let g (x : ℝ) := ‖c‖ * |exp (π*t/2) / √(radius t x) * correction t x|
  have hg : ContinuousAt g 0 := by
    have hR : ContinuousAt (radius t) 0 := by unfold radius; fun_prop
    have hs : radius t 0 ≠ 0 := by rw [hr]; positivity
    have hs' : √(radius t 0) ≠ 0 := by rw [hr]; positivity
    unfold g correction
    fun_prop (disch := first | positivity | assumption)
  have he : ContinuousAt (fun x => C * err t x) 0 := by
    have hR : ContinuousAt (radius t) 0 := by unfold radius; fun_prop
    have hs : radius t 0 ≠ 0 := by rw [hr]; positivity
    have hs' : √(radius t 0) ≠ 0 := by rw [hr]; positivity
    unfold err
    fun_prop (disch := first | positivity | assumption)
  have hl : |‖coeff t 0‖ - g 0| ≤ C * err t 0 := by
    apply le_of_tendsto_of_tendsto ((norm_J_limit t).sub
      (hg.tendsto.mono_left nhdsWithin_le_nhds)).abs (he.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h' := (abs_norm_sub_norm_le _ _).trans (h x hx)
    simpa only [mainTerm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, g] using h'
  unfold g err at hl
  rw [hr, hcorr, abs_of_nonneg (by positivity : 0 ≤ exp (π*t/2) / √t * (1 - 1/(12*t)))] at hl
  have heq : exp (-(π*t)) = (exp (π*t/2))⁻¹ ^ 2 := by
    rw [← Real.exp_neg, sq, ← Real.exp_add]
    congr 1
    ring
  rw [scaled,heq,Real.exp_neg]
  rw [Real.exp_neg] at hl
  have hmul := mul_le_mul_of_nonneg_left hl (show 0 ≤ √t * (exp (π*t/2))⁻¹ by positivity)
  rw [← abs_of_nonneg (show 0 ≤ √t * (exp (π*t/2))⁻¹ by positivity), ← abs_mul,
    abs_of_nonneg (show 0 ≤ √t * (exp (π*t/2))⁻¹ by positivity)] at hmul
  convert hmul using 1
  · congr 1
    field_simp
  · field_simp


def B := √(1/(2*π))
lemma B_pos : 0 < B := by unfold B; positivity

lemma e_bound {t : ℝ} (ht : 1 ≤ t) : exp (-(π*t)) ≤ 1/t^2 := by
  have hp : 0 < t := by linarith
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h : 2*t ≤ π*t := by gcongr; linarith [Real.pi_gt_three]
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  nlinarith [Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ π*t)]

lemma exact_bound {t : ℝ} (ht : 1 ≤ t) : |scaled t - B| ≤ B/t^2 := by
  have hp : 0 < t := by linarith
  have hB : B^2 = 1/(2*π) := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ scaled t := by unfold scaled; positivity
  have hsq : scaled t ^ 2 = B ^ 2 * (1 - exp (-(π*t)) ^ 2) := by
    rw [scaled_sq hp, hB]
    ring
  have he : exp (-(π*t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [pi_pos])
  have hlow : B*(1 - exp (-(π*t))) ≤ scaled t := by
    apply le_of_sq_le_sq _ hn
    rw [mul_pow,hsq]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [Real.exp_pos (-(π*t))]
  have hhigh : scaled t ≤ B := by
    apply le_of_sq_le_sq _ B_pos.le
    rw [hsq]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_nonneg (exp (-(π*t)))])
  rw [abs_of_nonpos (sub_nonpos.mpr hhigh)]
  have hb := mul_le_mul_of_nonneg_left (e_bound ht) B_pos.le
  rw [← mul_div_assoc, mul_one] at hb
  linarith

theorem lemma37_false : ¬ Printed := by
  rintro ⟨c,C,N,hC,h⟩
  let K := B + 2*C
  have hK : 0 < K := by unfold K; linarith [B_pos]
  have approx (t : ℝ) (ht : N ≤ t) (h1 : 1 ≤ t) :
      |‖c‖ * (1 - 1/(12*t)) - B| ≤ K/t^2 := by
    have ha := small_limit h1 (h t ht h1)
    rw [abs_sub_comm] at ha
    have hb := exact_bound h1
    apply le_trans (abs_sub_le _ (scaled t) _)
    apply le_trans (add_le_add ha hb)
    have he := mul_le_mul_of_nonneg_left (e_bound h1) hC.le
    unfold K
    rw [add_div, show 2*C/t^2 = C*(1/t^2) + C*(1/t^2) by ring]
    linarith
  have hlim : Tendsto (fun t : ℝ => K/t^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have hlim' : Tendsto (fun t : ℝ => 1/(12*t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have heq : ‖c‖ = B := by
    have hle : |‖c‖ * (1 - 0) - B| ≤ 0 := by
      apply le_of_tendsto_of_tendsto
        (((tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim')).sub tendsto_const_nhds).abs) hlim
      filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with t ht h1
      exact approx t ht h1
    simpa [sub_eq_zero] using hle
  obtain ⟨t,ht⟩ := exists_gt (max (max N 1) (12*K/B))
  simp only [max_lt_iff] at ht
  have hp : 0 < t := by linarith [ht.1.2]
  have ha := approx t ht.1.1.le ht.1.2.le
  rw [heq, show B*(1-1/(12*t))-B = -(B/(12*t)) by ring, abs_neg,
    abs_of_pos (div_pos B_pos (by positivity))] at ha
  field_simp at ha
  linarith [(div_lt_iff₀ B_pos).mp ht.2]

end Bessel

end Maass
