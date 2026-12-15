import Maass.EulerDerivative

/-!
# Bounds on vertical lines for the completed functions

Use real parts for which both gamma arguments have the form
1/2 + n + i v. The same exponential decay then occurs at the
center of a disk and on the edges of a larger vertical strip.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology Maass.MellinK
namespace Maass.Kuz
namespace Growth

variable {g : ℕ → ℂ}

lemma dirichlet_bound (h : PrimeLog.Right g) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 2 ≤ z.re → ‖dirichlet g z‖ ≤ C := by
  have hs := (abs_summable (h 2 (by norm_num))).norm
  refine ⟨(∑' n, ‖LSeries.term g 2 n‖) + 1, by positivity,fun z hz => ?_⟩
  have ha := h z (by linarith)
  rw [abs_eq_series ha]
  exact (norm_tsum_le_tsum_norm (abs_summable ha).norm).trans
    (((abs_summable ha).norm.tsum_le_tsum
      (LSeries.norm_term_le_of_re_le_re g (by simpa using hz : (2:ℂ).re ≤ z.re)) hs).trans
        (le_add_of_nonneg_right zero_le_one))

lemma inv_bound (h : PrimeLog.Right g) (he : HeckeLaw g) (h1 : g 1 = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 2 ≤ z.re → 1 ≤ ‖dirichlet g z‖ * C := by
  have hi : Function.Injective (fun p : Nat.Primes => p.val) := Subtype.val_injective
  have hn := (abs_summable (h 2 (by norm_num))).norm.comp_injective hi
  have hm := (abs_summable (PrimeLog.right_one 2 (by norm_num))).norm.comp_injective
    ((Nat.pow_left_injective (by decide : 2 ≠ 0)).comp hi)
  let B (p : Nat.Primes) := ‖LSeries.term 1 2 (p.val^2)‖ + ‖LSeries.term g 2 p.val‖
  have hb : Summable B := hm.add hn
  refine ⟨exp (∑' p, B p), exp_pos _,fun z hz => ?_⟩
  have hr : 1 < z.re := by linarith
  have h2 : (2:ℂ).re ≤ z.re := by simpa using hz
  have hp := (tail_product (h z hr) hr).hasProd
  have hf (p : Nat.Primes) : ‖1 + factorTail g z p.val‖ ≤ exp (B p) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,add_comm]
    exact (add_le_add_left ((norm_sub_le _ _).trans
      (add_le_add (LSeries.norm_term_le_of_re_le_re 1 h2 _) (LSeries.norm_term_le_of_re_le_re g h2 _))) 1).trans
      (Real.add_one_le_exp _)
  have ht : ‖PrimeLog.inverseSeries g z‖ ≤ exp (∑' p, B p) := by
    apply le_of_tendsto hp.norm
    filter_upwards with s
    refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun p _ => hf p)).trans ?_
    rw [← exp_sum]
    exact exp_le_exp.mpr (hb.sum_le_tsum s (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hx : ‖dirichlet g z‖ * ‖PrimeLog.inverseSeries g z‖ = 1 := by
    rw [← norm_mul,show dirichlet g z * PrimeLog.inverseSeries g z = 1 from
      he.euler_inverse h1 (h z hr) hr,norm_one]
  exact hx.ge.trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))




def gv (n : ℕ) (v : ℝ) : ℂ := 1/2 + n + v*Complex.I

lemma gamma_shift (n : ℕ) (v : ℝ) :
    Complex.Gamma (gv (n+1) v) = gv n v * Complex.Gamma (gv n v) := by
  have hh : (gv n v).re = 1/2+n := by simp [gv]
  have hne : gv n v ≠ 0 := fun h => by rw [h,Complex.zero_re] at hh; linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  rw [show gv (n+1) v = gv n v+1 by unfold gv; push_cast; ring,Complex.Gamma_add_one _ hne]

lemma gamma_base (v : ℝ) :
    π ≤ ‖Complex.Gamma (gv 0 v)‖^2 * exp (π*|v|) ∧
      ‖Complex.Gamma (gv 0 v)‖^2 * exp (π*|v|) ≤ 2*π := by
  have hn : cosh (π*v) = cosh (π*|v|) := by
    rcases le_total 0 v with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,mul_neg,Real.cosh_neg]
  have he : exp (-(π*|v|)) ≤ exp (π*|v|) :=
    Real.exp_le_exp.mpr (neg_le_self (by positivity))
  simp only [gv,Nat.cast_zero,add_zero,arch_gamma_half,hn]
  rw [div_mul_eq_mul_div,le_div_iff₀ (cosh_pos _),div_le_iff₀ (cosh_pos _),cosh_eq]
  constructor <;> nlinarith [pi_pos,exp_pos (-(π*|v|))]

lemma gamma_lower (v : ℝ) : π/4 ≤ ‖Complex.Gamma (gv 1 v)‖^2 * exp (π*|v|) := by
  have hh : 1/2 ≤ ‖gv 0 v‖ := by simpa [gv] using Complex.re_le_norm (gv 0 v)
  rw [gamma_shift 0,norm_mul,mul_pow,mul_assoc]
  calc
    _ = (1/2:ℝ)^2 * π := by ring
    _ ≤ _ := mul_le_mul (by gcongr) (gamma_base v).1 pi_pos.le (sq_nonneg _)

lemma gamma_upper (n : ℕ) (v : ℝ) :
    ‖Complex.Gamma (gv n v)‖^2 * exp (π*|v|) ≤ 2*π*(n+1+|v|)^(2*n) := by
  induction n with
  | zero => simpa using (gamma_base v).2
  | succ n ih =>
    have hh : ‖gv n v‖ ≤ (n:ℝ)+1+|v| := by
      apply (norm_add_le _ _).trans
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      have he := norm_add_le (1/2:ℂ) n
      simp only [norm_div,norm_one,Complex.norm_ofNat,Complex.norm_natCast] at he
      linarith
    rw [gamma_shift,norm_mul,mul_pow,mul_assoc]
    calc
      _ ≤ ((n:ℝ)+1+|v|)^2 * (2*π*(n+1+|v|)^(2*n)) :=
        mul_le_mul (by gcongr) ih (by positivity) (by positivity)
      _ = 2*π*(n+1+|v|)^(2*(n+1)) := by rw [Nat.mul_add,Nat.mul_one,pow_add]; ring
      _ ≤ _ := by push_cast; gcongr; linarith



def scale (n : ℕ) := π ^ (-(1+2*(n:ℝ)))

lemma factor_sq (δ t : ℝ) (z : ℂ) (n : ℕ) (hz : z.re + δ = 1 + 2*(n:ℝ)) :
    ‖factor δ t z‖^2 = scale n ^ 2 * ‖Complex.Gamma (gv n ((z.im-t)/2))‖^2 *
      ‖Complex.Gamma (gv n ((z.im+t)/2))‖^2 := by
  have h (v : ℝ) : (z+δ+v*Complex.I)/2 = gv n ((z.im+v)/2) := by
    apply Complex.ext <;> simp [gv]
    linarith
  have hh : (z+δ-t*Complex.I)/2 = gv n ((z.im-t)/2) := by
    simpa [sub_eq_add_neg] using h (-t)
  rw [factor,hh,h t,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos pi_pos,
    Complex.neg_re,Complex.add_re,Complex.ofReal_re,hz,mul_pow,mul_pow,scale]

lemma factor_lower (δ t : ℝ) (z : ℂ) (hz : z.re = 3-δ) :
    scale 1 ^ 2 * (π/4)^2 ≤ ‖factor δ t z‖^2 * exp (π*|z.im|) * exp (π*|t|) := by
  let u := (z.im-t)/2
  let v := (z.im+t)/2
  have hh : |u| + |v| ≤ |z.im| + |t| := by
    unfold u v
    rw [abs_div,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith [abs_sub z.im t,abs_add_le z.im t]
  rw [factor_sq δ t z 1 (by push_cast; linarith),mul_assoc _ (exp _) (exp _),← exp_add]
  have he : exp (π*|u|) * exp (π*|v|) ≤ exp (π*|z.im| + π*|t|) := by
    rw [← exp_add,exp_le_exp,← mul_add,← mul_add]
    gcongr
  have hl := mul_le_mul (gamma_lower u) (gamma_lower v) (by positivity) (by positivity)
  calc
    _ ≤ scale 1 ^ 2 * (‖Complex.Gamma (gv 1 u)‖^2 * exp (π*|u|) *
        (‖Complex.Gamma (gv 1 v)‖^2 * exp (π*|v|))) := by
      rw [sq (π/4)]
      exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
    _ = scale 1 ^ 2 * ‖Complex.Gamma (gv 1 u)‖^2 * ‖Complex.Gamma (gv 1 v)‖^2 *
        (exp (π*|u|) * exp (π*|v|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)



lemma factor_upper (δ t : ℝ) (z : ℂ) (hz : z.re = 35-δ) :
    ‖factor δ t z‖^2 * exp (π*|z.im|) ≤
      (scale 17 ^ 2 * (2*π)^2 * (18+|t|)^68) * (1+|z.im|)^68 := by
  let u := (z.im-t)/2
  let v := (z.im+t)/2
  have hh : |z.im| ≤ |u| + |v| := by
    simpa only [show u+v = z.im by unfold u v; ring] using abs_add_le u v
  have h (w : ℝ) (hw : |w| ≤ |z.im| + |t|) :
      ‖Complex.Gamma (gv 17 w)‖^2 * exp (π*|w|) ≤
        2*π*((18+|t|)*(1+|z.im|))^34 := by
    refine (gamma_upper 17 w).trans ?_
    norm_num
    gcongr
    nlinarith [abs_nonneg z.im, mul_nonneg (abs_nonneg t) (abs_nonneg z.im)]
  have hu := h u (by unfold u; rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
                     linarith [abs_sub z.im t, abs_nonneg z.im, abs_nonneg t])
  have hv := h v (by unfold v; rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
                     linarith [abs_add_le z.im t, abs_nonneg z.im, abs_nonneg t])
  have he : exp (π*|z.im|) ≤ exp (π*|u|) * exp (π*|v|) := by
    rw [← exp_add,exp_le_exp,← mul_add]
    gcongr
  rw [factor_sq δ t z 17 (by push_cast; linarith)]
  refine (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ scale 17 ^ 2 * ‖Complex.Gamma (gv 17 u)‖^2 * ‖Complex.Gamma (gv 17 v)‖^2)).trans ?_
  calc
    _ = scale 17 ^ 2 * (‖Complex.Gamma (gv 17 u)‖^2 * exp (π*|u|) *
        (‖Complex.Gamma (gv 17 v)‖^2 * exp (π*|v|))) := by ring
    _ ≤ scale 17 ^ 2 * ((2*π*((18+|t|)*(1+|z.im|))^34) *
        (2*π*((18+|t|)*(1+|z.im|))^34)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hu hv (by positivity) (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [← sq (2*π*((18+|t|)*(1+|z.im|))^34), mul_pow (2*π),← pow_mul,
        mul_pow (18+|t|), ← mul_assoc,← mul_assoc]

#print axioms inv_bound
#print axioms factor_lower
#print axioms factor_upper

end Growth

end Maass.Kuz
