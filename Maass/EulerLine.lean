import Maass.ZeroContour

/-!
# Evaluating the Euler part of the right vertical integral

Fourier inversion first evaluates a single exponential, for an arbitrary
real frequency. Absolute convergence on one line justifies integration of
the whole series. The support of the original test makes this sum finite.
-/
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset MeasureTheory FourierTransform
open scoped ContDiff
namespace Maass.Density.Explicit

variable {F : ℝ → ℂ} {b T c : ℝ}

/-- Restriction of the contour weight to the line Re z = c. -/
def W (F : ℝ → ℂ) (T c y : ℝ) := weight F T (c + y*Complex.I)

lemma W_continuous (hF : Continuous F) (hf : tsupport F ⊆ Set.Icc (-b) b) (T c : ℝ) :
    Continuous (W F T c) := by
  have hw : Continuous (weight F T) :=
    continuous_iff_continuousAt.mpr fun z => (weight_analytic hF hf z trivial).continuousAt
  exact hw.comp (by fun_prop : Continuous (fun y : ℝ => (c:ℂ) + y*Complex.I))

lemma W_integrable (hF : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (ht : 1 < T) (hl : 1 < log T) (c : ℝ) : Integrable (W F T c) := by
  refine (bump_integrable.const_mul (shiftSize F * T^(2*b*|c-1/2|))).mono'
    (W_continuous hF.continuous hf _ _).aestronglyMeasurable ?_
  filter_upwards with y
  simpa [W,weight_shift] using shift_decay hF hf hl (one_pos.trans ht) (c-1/2) y

def tilt (F : ℝ → ℂ) (T c v : ℝ) :=
  F v * Complex.exp ↑(v * (2 * log T) * (c-1/2))

lemma W_scaled (ht : 1 < T) (c r : ℝ) :
    W F T c (π/log T*r) = 𝓕⁻ (tilt F T c) r := by
  rw [Real.fourierInv_eq',W,weight,laplace]
  apply integral_congr_ae
  filter_upwards with v
  rw [tilt,smul_eq_mul,mul_left_comm _ (F v),← Complex.exp_add,show ∀ a b : ℝ, inner ℝ a b = b*a from fun _ _ => rfl]
  push_cast
  congr 2
  have hp : (↑(log T):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (log_pos ht).ne'
  field_simp [hp]
  ring

theorem integrate_frequency (hF : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (ht : 1 < T) (hl : 1 < log T) (c x : ℝ) :
    (∫ y : ℝ, W F T c y * Complex.exp (-(x:ℂ) * (c+y*Complex.I))) =
      ↑(π/log T) * F (x/(2*log T)) * ↑(exp (x * (-(1/2:ℝ)))) := by
  have hp := log_pos ht
  have ht' : 0 < π/log T := by positivity
  have hi : Integrable (𝓕⁻ (tilt F T c)) := by
    simpa only [W_scaled ht] using (W_integrable hF hf ht hl c).comp_mul_left' ht'.ne'
  have hi' : Integrable (𝓕 (tilt F T c)) := by
    have hh : 𝓕 (tilt F T c) = fun r : ℝ => 𝓕⁻ (tilt F T c) (-1*r) := by
      ext1 r
      simp [Real.fourierInv_eq_fourier_neg]
    rw [hh]
    exact hi.comp_mul_left' (by norm_num)
  have hc : Continuous (tilt F T c) := by
    have := hF.continuous
    unfold tilt
    fun_prop
  have hcs : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc (Set.Subset.trans subset_closure hf)
  have htint : Integrable (tilt F T c) := hc.integrable_of_hasCompactSupport hcs.mul_right
  let g := fun y : ℝ => W F T c y * Complex.exp (-(x:ℂ) * (c+y*Complex.I))
  let v := x/(2*log T)
  have hscaled : (∫ r, g (π/log T*r)) = 𝓕 (𝓕⁻ (tilt F T c)) v *
      Complex.exp (-(x:ℂ)*c) := by
    rw [Real.fourier_eq']
    erw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with r
    dsimp only [g,v]
    rw [W_scaled ht,smul_eq_mul,mul_comm _ (𝓕⁻ (tilt F T c) r),mul_assoc,← Complex.exp_add,
      show ∀ a b : ℝ, inner ℝ a b = b*a from fun _ _ => rfl]
    push_cast
    congr 2
    field_simp
    ring
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr ht')] at hscaled
  erw [Complex.real_smul,
    Complex.ofReal_inv,inv_mul_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.mpr ht'.ne'),
    htint.fourier_fourierInv_eq hi' (hc.continuousAt (x := v)),tilt,mul_assoc (F v),
    ← Complex.exp_add] at hscaled
  change (∫ y, g y) = _
  rw [hscaled,mul_assoc _ (F _) _,Complex.ofReal_exp]
  dsimp [v]
  push_cast
  congr 3
  field_simp [Complex.ofReal_ne_zero.mpr hp.ne']
  ring

/-- The exponent is k+1. The correction at the square is λ(1) = 1. -/
def coeffPower (g : ℕ → ℂ) (p : ℕ) : ℕ → ℂ
  | 0 => g p
  | 1 => g (p^2) - 1
  | k+2 => diffAt g p k

/-- Positive sign, so this term is subtracted from the gamma part. -/
def term (g : ℕ → ℂ) (c : ℝ) (i : ℕ × ℕ) (y : ℝ) : ℂ :=
  if i.2.Prime then
    (log i.2:ℝ) * coeffPower g i.2 i.1 *
      Complex.exp (-↑(log ((i.2:ℝ)^(i.1+1))) * (c+y*Complex.I))
  else 0

def series (g : ℕ → ℂ) (c y : ℝ) : ℂ := ∑' i, term g c i y

def Absolute (g : ℕ → ℂ) (c : ℝ) : Prop := Summable (fun i => term g c i 0)

lemma term_norm (g : ℕ → ℂ) (c : ℝ) (i : ℕ × ℕ) (y : ℝ) :
    ‖term g c i y‖ = ‖term g c i 0‖ := by
  by_cases h : i.2.Prime
  · simp only [term,if_pos h,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
      Complex.neg_im,Complex.ofReal_im,neg_zero,zero_mul,sub_zero,Complex.add_re,
      Complex.I_re,mul_zero,add_zero]
  · simp [term,h]

lemma term_continuous (g : ℕ → ℂ) (c : ℝ) (i : ℕ × ℕ) :
    Continuous (term g c i) := by
  unfold term
  split <;> fun_prop

variable {g : ℕ → ℂ}

lemma Absolute.integrable (ha : Absolute g c) (hw : Integrable (W F T c)) :
    Integrable (fun y => W F T c y * series g c y) := by
  have hs := Summable.norm ha
  have hc : Continuous (series g c) := continuous_tsum (term_continuous _ _) hs
    (fun i y => (term_norm g c i y).le)
  apply hw.mul_bdd (c := ∑' i, ‖term g c i 0‖) hc.aestronglyMeasurable
  filter_upwards with y
  have he : (fun i => ‖term g c i y‖) = (fun i => ‖term g c i 0‖) :=
    funext (fun i => term_norm g c i y)
  have hh := norm_tsum_le_tsum_norm (show Summable (fun i => ‖term g c i y‖) by rw [he]; exact hs)
  rw [he] at hh
  exact hh

/-- The prime-power weights after integration, indexed by exponent minus one
and then base. Composite bases have zero coefficient. -/
def localWeight (g : ℕ → ℂ) (F : ℝ → ℂ) (T : ℝ) (i : ℕ × ℕ) : ℂ :=
  if i.2.Prime then wt F T i.2 (i.1+1) * coeffPower g i.2 i.1 else 0

lemma integrate_term (hF : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (ht : 1 < T) (hl : 1 < log T) (c : ℝ) (g : ℕ → ℂ) (i : ℕ × ℕ) :
    (∫ y, W F T c y * term g c i y) = (2*π:ℂ) * localWeight g F T i := by
  by_cases hp : i.2.Prime
  · have hp' : 0 < (i.2:ℝ) := by exact_mod_cast hp.pos
    simp only [term,localWeight,if_pos hp]
    simp_rw [mul_left_comm (W F T c _) (_ * coeffPower _ _ _)]
    erw [integral_const_mul,integrate_frequency hF hf ht hl,wt,
      Real.rpow_def_of_pos (by positivity : 0 < (i.2:ℝ)^(i.1+1)),log_pow,freq]
    push_cast
    ring
  · simp [term,localWeight,hp]

theorem Absolute.integrate_series (ha : Absolute g c)
    (hF : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (ht : 1 < T) (hl : 1 < log T) :
    HasSum (localWeight g F T)
      ((2*π:ℂ)⁻¹ * ∫ y, W F T c y * series g c y) := by
  have hw := W_integrable hF hf ht hl c
  let U := fun i y => W F T c y * term g c i y
  have hu (i) : Integrable (U i) := hw.mul_bdd
    (c := ‖term g c i 0‖) (term_continuous g c i).aestronglyMeasurable
      (ae_of_all _ fun y => (term_norm g c i y).le)
  have hs : Summable (fun i => ∫ y, ‖U i y‖) := by
    have hn := (Summable.norm ha).mul_left (∫ y, ‖W F T c y‖)
    refine hn.congr fun i => ?_
    rw [← integral_mul_const]
    exact integral_congr_ae <| ae_of_all _ fun y => by
      dsimp only [U]
      rw [norm_mul,term_norm g c i y]
  have hi := (hasSum_integral_of_summable_integral_norm hu hs).mul_left (2*π:ℂ)⁻¹
  have hn : (2*π:ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne')
  simpa only [U,integrate_term hF hf ht hl,inv_mul_cancel_left₀ hn,← tsum_mul_left,series]
    using hi

lemma local_support {k p : ℕ} (ht : 1 < T) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hn : localWeight g F T (k,p) ≠ 0) :
    p.Prime ∧ (p:ℝ)^(k+1) ≤ T^(2*b) := by
  by_cases hp : p.Prime
  · exact ⟨hp,support_power ht hp.one_le hf
      (fun h => hn (by simp [localWeight,h]))⟩
  · exact absurd (by simp [localWeight,hp]) hn

lemma local_support_ge_two {k p : ℕ} (ht : 1 < T) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hk : 1 ≤ k) (hn : localWeight g F T (k,p) ≠ 0) : p ∈ primes T b := by
  obtain ⟨hp,h⟩ := local_support ht hf hn
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have ht' := one_pos.trans ht
  have hsq := (pow_le_pow_right₀ hp1 (by omega : 2 ≤ k+1)).trans h
  rw [mul_comm (2:ℝ),Real.rpow_mul ht'.le,Real.rpow_two] at hsq
  have hh : (p:ℝ) ≤ T^b := by nlinarith [show 0 < T^b by positivity]
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,Nat.le_floor hh⟩,hp⟩

lemma local_exponents {k p : ℕ} (ht : 1 < T) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hn : localWeight g F T (k+2,p) ≠ 0) : k ∈ exponents b T := by
  obtain ⟨hp,h⟩ := local_support ht hf hn
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht' := one_pos.trans ht
  have hh := Real.log_le_log (by positivity) ((pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 2) hp2 (k+2+1)).trans h)
  rw [log_pow,log_rpow ht'] at hh
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  rw [exponents,mem_range]
  apply Nat.le_floor
  rw [le_div_iff₀ h2]
  push_cast at hh ⊢
  linarith

/-- Identify the finite sums in the averaging proof. All cutoffs follow
from support, including the exponent bound for the higher powers. -/
theorem local_sum {s : Spectrum} {u : ℕ} (ht : 1 < T)
    (hf : tsupport F ⊆ Set.Icc (-b) b) (hs : Summable (localWeight (eig s u) F T)) :
    (∑' i, localWeight (eig s u) F T i) = heckeEuler s F b T u := by
  rw [hs.tsum_prod,← hs.prod.sum_add_tsum_nat_add 2,Finset.sum_range_succ,
    Finset.sum_range_one,heckeEuler]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [tsum_eq_sum (s := primes T (2*b)) (by
      intro p hp
      by_contra hn
      obtain ⟨hp',hh⟩ := local_support ht hf hn
      rw [pow_one] at hh
      exact hp (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.one_le,Nat.le_floor hh⟩,hp'⟩))]
    exact sum_congr rfl fun p hp => by simp [localWeight,(prime_range hp).2.2,coeffPower]
  · rw [tsum_eq_sum (s := primes T b) (by
      intro p hp
      by_contra hn
      exact hp (local_support_ge_two ht hf le_rfl hn)),block,block,← sum_sub_distrib]
    exact sum_congr rfl fun p hp => by
      simp [localWeight,(prime_range hp).2.2,coeffPower,mul_sub]
  · rw [tsum_eq_sum (s := exponents b T) (by
      intro k hk
      rw [tsum_eq_sum (s := ∅) (by
        intro p _
        by_contra hn
        exact hk (local_exponents ht hf hn)),sum_empty])]
    refine sum_congr rfl fun k _ => ?_
    rw [tsum_eq_sum (s := primes T b) (by
      intro p hp
      by_contra hn
      exact hp (local_support_ge_two ht hf (by omega) hn))]
    exact sum_congr rfl fun p hp => by simp [localWeight,(prime_range hp).2.2,coeffPower]

theorem euler_integral {s : Spectrum} {u : ℕ} (ha : Absolute (eig s u) c)
    (hF : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (ht : 1 < T) (hl : 1 < log T) :
    (π:ℂ)⁻¹ * (∫ y, W F T c y * series (eig s u) c y) = 2 * heckeEuler s F b T u := by
  have hh := ha.integrate_series hF hf ht hl
  rw [← local_sum ht hf hh.summable,hh.tsum_eq]
  field_simp [Real.pi_ne_zero]

#print axioms integrate_frequency
#print axioms Absolute.integrate_series
#print axioms local_sum
#print axioms euler_integral
end Maass.Density.Explicit
