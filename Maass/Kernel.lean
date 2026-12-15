import Mathlib

/-!
# The oscillatory estimate in the Kuznetsov term

A bounded modification of cosh(v) - 1 outside [-1,1] lets us expand
first in the change of phase and then in v. The cost of the discarded
tail requires only an exponential moment with rate strictly below one.
-/

noncomputable section
set_option autoImplicit false
open Real Filter Topology Finset MeasureTheory
namespace Maass.Density

def osc (G : ℝ → ℝ → ℝ) (T X : ℝ) : ℂ :=
  ↑(∫ v : ℝ, G T v * cos (X * cosh v))

def size (m : ℕ) (v : ℝ) := |v|^(2*m) * exp (|v| * (15/16))

def Moments (G : ℝ → ℝ → ℝ) (m : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
    (∀ j ≤ 2*m, Integrable (fun v => G T v * v^j) ∧ (∫ v : ℝ, G T v * v^j) = 0) ∧
    Integrable (fun v => |G T v| * size m v) ∧
    (∫ v : ℝ, |G T v| * size m v) ≤ A * T^(1-2*(m:ℝ))

namespace Kernel

def cut (v : ℝ) := if |v| ≤ 1 then cosh v - 1 else 0

lemma cut_bound (v : ℝ) : |cut v| ≤ v^2 := by
  unfold cut
  split
  · rename_i hv
    have h1 : v^2 ≤ 1 := by nlinarith [sq_abs v,abs_nonneg v]
    have h2 := add_one_le_exp (-(v^2/2))
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h2
    rw [abs_of_nonneg (sub_nonneg.mpr (one_le_cosh _))]
    have h3 : exp (v^2/2) ≤ 2 := by nlinarith [exp_pos (v^2/2)]
    nlinarith [cosh_le_exp_half_sq v, mul_le_mul_of_nonneg_left h3 (sq_nonneg v)]
  · simpa using sq_nonneg v

lemma size_lower (m : ℕ) (v : ℝ) : |v|^(2*m) ≤ size m v :=
  le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))

lemma tail_bound (m : ℕ) {X : ℝ} (hx : 0 < X) (v : ℝ) :
    |cos (X*cosh v) - cos (X+X*cut v)| ≤ 2 * X^(15/16:ℝ) * size m v := by
  unfold cut size
  split
  · rw [show X+X*(cosh v - 1) = X*cosh v by ring,sub_self,abs_zero]
    positivity
  · rename_i hv
    simp only [mul_zero,add_zero]
    have he : cosh v ≤ exp |v| := by
      rw [cosh_eq]
      linarith [exp_le_exp.mpr (le_abs_self v), exp_le_exp.mpr (neg_le_abs v)]
    have hl : |cos (X*cosh v) - cos X| ≤ X*exp |v| := by
      apply (abs_cos_sub_cos_le _ _).trans
      rw [abs_of_nonneg (by nlinarith [one_le_cosh v] : 0 ≤ X*cosh v-X)]
      nlinarith
    have hu : |cos (X*cosh v) - cos X| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [neg_one_le_cos X,cos_le_one X,
        neg_one_le_cos (X*cosh v),cos_le_one (X*cosh v)]
    calc
      _ ≤ 2 * (X*exp |v|)^(15/16:ℝ) := by
        rcases le_total 1 (X*exp |v|) with h|h
        · nlinarith [one_le_rpow h (show (0:ℝ) ≤ 15/16 by norm_num)]
        · have h' := rpow_le_rpow_of_exponent_ge (show 0 < X*exp |v| by positivity)
            h (show (15/16:ℝ) ≤ 1 by norm_num)
          rw [rpow_one] at h'
          exact hl.trans (h'.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
      _ ≤ _ := by
        rw [mul_rpow hx.le (exp_pos _).le,exp_mul,← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
          (one_le_pow₀ (not_le.mp hv).le)) (by positivity)


def a (k : ℕ) (X : ℝ) := iteratedDeriv k cos X / k.factorial

lemma a_bound (k : ℕ) (X : ℝ) : |a k X| ≤ 1 := by
  have hp : 1 ≤ (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [a,abs_div,abs_of_pos (by linarith : 0 < (k.factorial:ℝ))]
  exact (div_le_one (by linarith)).mpr ((abs_iteratedDeriv_cos_le_one _ _).trans hp)

lemma cos_taylor (n : ℕ) (X y : ℝ) :
    |cos (X+y) - ((∑ k ∈ range n, a (k+1) X * y^(k+1)) + cos X)| ≤ |y|^(n+1) := by
  by_cases h : X = X + y
  · have : y = 0 := by linarith
    simp [this]
  have hu : UniqueDiffOn ℝ (Set.uIcc X (X+y)) := uniqueDiffOn_Icc (by grind)
  obtain ⟨u,_,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) (f := cos)
    h (by fun_prop)
  rw [taylor_within_apply,add_sub_cancel_left] at he
  have ha : ∀ k, ((k.factorial:ℝ)⁻¹ * y^k) •
      iteratedDerivWithin k cos (Set.uIcc X (X+y)) X = a k X * y^k := by
    intro k
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (by fun_prop) Set.left_mem_uIcc,smul_eq_mul,a]
    ring
  simp_rw [ha] at he
  rw [sum_range_succ',show a 0 X = cos X by simp [a],pow_zero,mul_one] at he
  rw [he, show iteratedDeriv (n+1) cos u * y^(n+1) / ↑(n+1).factorial =
    a (n+1) u * y^(n+1) by unfold a; ring,abs_mul,abs_pow]
  exact mul_le_of_le_one_left (by positivity) (a_bound _ _)

def poly (m k : ℕ) (v : ℝ) :=
  taylorWithinEval (fun t => (cosh t - 1)^k) (2*m) Set.univ 0 v

lemma poly_formula (m k : ℕ) :
    ∃ c : ℕ → ℝ, ∀ v, poly m k v = ∑ i ∈ range (2*m+1), c i * v^i := by
  refine ⟨fun i => (i.factorial:ℝ)⁻¹ *
    iteratedDerivWithin i (fun t => (cosh t - 1)^k) Set.univ 0, fun v => ?_⟩
  rw [poly,taylor_within_apply]
  apply sum_congr rfl
  intro i _
  rw [sub_zero,smul_eq_mul]
  ring


lemma approximate (m k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, |cut v ^ k - poly m k v| ≤ C * |v|^(2*m) := by
  have he := (taylor_isLittleO_univ (x₀ := 0) (n := 2*m) (f := fun t => (cosh t - 1)^k)
    (by fun_prop)).bound (show (0:ℝ) < 1 by norm_num)
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp he
  let δ := min 1 ε
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨c,hc⟩ := poly_formula m k
  let S := ∑ i ∈ range (2*m+1), |c i|
  have hs : 0 ≤ S := by unfold S; positivity
  refine ⟨1+(1+S)/δ^(2*m),by positivity,fun v => ?_⟩
  by_cases hv : |v| < δ
  · have h1 := h (y := v) (by rw [Real.dist_eq,sub_zero]; exact hv.trans_le (min_le_right _ _))
    rw [cut,if_pos (hv.le.trans (min_le_left _ _))]
    simp only [Real.norm_eq_abs,sub_zero,one_mul,abs_pow] at h1
    exact h1.trans (le_mul_of_one_le_left (by positivity) (by simp; positivity))
  have hv' := not_lt.mp hv
  let r := |v|^(2*m) / δ^(2*m)
  have hr : 1 ≤ r := (one_le_div (by positivity)).mpr (by gcongr)
  have hp : |poly m k v| ≤ S * r := by
    rw [hc]
    unfold S
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul,abs_pow]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rcases le_total |v| 1 with h1|h1
    · exact (pow_le_one₀ (abs_nonneg _) h1).trans hr
    · have hi' : i ≤ 2*m := Nat.le_of_lt_succ (mem_range.mp hi)
      exact (pow_le_pow_right₀ h1 hi').trans (le_div_self (by positivity) (by positivity)
        (pow_le_one₀ hd.le (min_le_left _ _)))
  have hcut : |cut v| ≤ 1 := by
    by_cases h1 : |v| ≤ 1
    · exact (cut_bound v).trans (by nlinarith [sq_abs v, abs_nonneg v])
    · simp [cut,h1]
  calc
    _ ≤ |cut v ^ k| + |poly m k v| := abs_sub _ _
    _ ≤ r + S * r := add_le_add (by rw [abs_pow]; exact (pow_le_one₀ (abs_nonneg _) hcut).trans hr) hp
    _ = (1+S)/δ^(2*m) * |v|^(2*m) := by unfold r; ring
    _ ≤ _ := by gcongr; linarith


def approxCos (n : ℕ) (X v : ℝ) :=
  (∑ k ∈ range n, (a (k+1) X * X^(k+1)) * poly (n+1) (k+1) v) + cos X

def scale (m : ℕ) (X : ℝ) := X^(15/16:ℝ) + X^m

lemma scale_bound {X : ℝ} (hx : 0 < X) {j m : ℕ} (hj : 1 ≤ j) (hm : j ≤ m) :
    X^j ≤ scale m X := by
  unfold scale
  rcases le_total X 1 with h|h
  · have he : (15/16:ℝ) ≤ (j:ℝ) := by
      have : (1:ℝ) ≤ j := by exact_mod_cast hj
      linarith
    have hh := rpow_le_rpow_of_exponent_ge hx h he
    rw [rpow_natCast] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ h hm).trans (le_add_of_nonneg_left (by positivity))

lemma pointwise (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 < X → ∀ v : ℝ,
    |cos (X*cosh v) - approxCos n X v| ≤ C * scale (n+1) X * size (n+1) v := by
  choose C hC h using (approximate (n+1))
  let S := ∑ k ∈ range n, C (k+1)
  have hs : 0 ≤ S := sum_nonneg fun i _ => (hC _).le
  refine ⟨2+1+S,by positivity,fun X hx v => ?_⟩
  let R := scale (n+1) X
  have hr : 0 ≤ R := by unfold R scale; positivity
  have hv : 0 ≤ size (n+1) v := by unfold size; positivity
  have h1 : |cos (X*cosh v) - cos (X+X*cut v)| ≤ 2 * R * size (n+1) v := by
    refine (tail_bound (n+1) hx v).trans ?_
    have : X^(15/16:ℝ) ≤ R := le_add_of_nonneg_right (by positivity)
    gcongr
  let Q := ∑ k ∈ range n, a (k+1) X * (X*cut v)^(k+1)
  have h2 : |cos (X+X*cut v) - (Q + cos X)| ≤ R * size (n+1) v := by
    refine (cos_taylor n X (X*cut v)).trans ?_
    rw [abs_mul,abs_of_pos hx,mul_pow]
    apply mul_le_mul (scale_bound hx (by omega) le_rfl) _ (by positivity) hr
    refine (pow_le_pow_left₀ (abs_nonneg _) (cut_bound v) _).trans ?_
    rw [← pow_mul]
    simpa only [sq_abs, pow_mul] using size_lower (n+1) v
  have h3 : |Q + cos X - approxCos n X v| ≤ S * R * size (n+1) v := by
    unfold Q approxCos S
    rw [add_sub_add_right_eq_sub,← sum_sub_distrib,sum_mul,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [mul_pow,← mul_assoc,← mul_sub,abs_mul,abs_mul,abs_pow,abs_of_pos hx]
    have h4 : |a (k+1) X| * X^(k+1) ≤ R :=
      (mul_le_of_le_one_left (by positivity) (a_bound _ _)).trans
        (scale_bound hx (by omega) (Nat.succ_le_succ (mem_range.mp hk).le))
    apply (mul_le_mul h4 (h (k+1) v) (abs_nonneg _) hr).trans
    rw [mul_left_comm R,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (size_lower _ _) (mul_nonneg (hC _).le hr)
  rw [show (2+1+S) * scale (n+1) X * size (n+1) v =
    2 * R * size (n+1) v + R * size (n+1) v + S * R * size (n+1) v by unfold R; ring]
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add h1 h2)) h3)


lemma cancellation {n : ℕ} {g : ℝ → ℝ} (X : ℝ)
    (hg : ∀ j ≤ 2*(n+1), Integrable (fun v => g v * v^j) ∧ (∫ v : ℝ, g v * v^j) = 0) :
    Integrable (fun v => g v * approxCos n X v) ∧
    (∫ v : ℝ, g v * approxCos n X v) = 0 := by
  have h0 : Integrable g ∧ (∫ v : ℝ, g v) = 0 := by simpa using hg 0 (by omega)
  have hp (k : ℕ) : Integrable (fun v => g v * poly (n+1) k v) ∧
      (∫ v : ℝ, g v * poly (n+1) k v) = 0 := by
    obtain ⟨c,hc⟩ := poly_formula (n+1) k
    have hi : ∀ i ∈ range (2*(n+1)+1), Integrable (fun v => g v * (c i * v^i)) := by
      intro i h
      simpa only [mul_left_comm] using
        (hg i (Nat.le_of_lt_succ (mem_range.mp h))).1.const_mul (c i)
    simp_rw [hc,mul_sum]
    refine ⟨integrable_finset_sum _ hi,?_⟩
    rw [integral_finset_sum _ hi]
    apply sum_eq_zero
    intro i h
    simp_rw [mul_left_comm (g _) (c i),integral_const_mul,
      (hg i (Nat.le_of_lt_succ (mem_range.mp h))).2,mul_zero]
  have hi (k : ℕ) (_ : k ∈ range n) :
      Integrable (fun v => g v * (a (k+1) X * X^(k+1) * poly (n+1) (k+1) v)) := by
    simpa only [mul_left_comm] using
      (hp (k+1)).1.const_mul (a (k+1) X * X^(k+1))
  simp_rw [approxCos,mul_add,mul_sum]
  have hs := integrable_finset_sum _ hi
  refine ⟨hs.add (h0.1.mul_const _),?_⟩
  rw [integral_add hs (h0.1.mul_const _),integral_mul_const,h0.2,zero_mul,add_zero,
    integral_finset_sum _ hi]
  apply sum_eq_zero
  intro k _
  simp_rw [mul_left_comm (g _) (a _ _ * _),integral_const_mul,(hp (k+1)).2,mul_zero]

#print axioms pointwise


end Kernel

open Kernel in
theorem oscillatory_bound {m : ℕ} (hm : 0 < m) {G : ℝ → ℝ → ℝ} (hg : Moments G m) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ X : ℝ, 0 < X →
      ‖osc G T X‖ ≤ B * T^(1-2*(m:ℝ)) * (X^(15/16:ℝ) + X^(m:ℝ)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨A,ha,he⟩ := hg
  obtain ⟨C,hc,hk⟩ := pointwise n
  refine ⟨C*A,by positivity,?_⟩
  filter_upwards [he] with T hT
  intro X hx
  have h0 : Integrable (G T) := by simpa using (hT.1 0 (by omega)).1
  have hi : Integrable (fun v => G T v * cos (X*cosh v)) := by
    apply h0.norm.mono' (h0.aestronglyMeasurable.mul (by fun_prop :
      Continuous (fun v => cos (X*cosh v))).aestronglyMeasurable)
    filter_upwards with v
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  obtain ⟨hp,hz⟩ := cancellation X hT.1
  rw [osc,Complex.norm_real,← sub_zero (∫ v : ℝ, G T v * cos (X*cosh v)),← hz,
    ← integral_sub hi hp]
  have hscale : 0 ≤ C * scale (n+1) X := by unfold scale; positivity
  refine (norm_integral_le_of_norm_le (hT.2.1.const_mul (C * scale (n+1) X)) ?_).trans ?_
  · filter_upwards with v
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,mul_left_comm (C * scale (n+1) X)]
    exact mul_le_mul_of_nonneg_left (hk X hx v) (abs_nonneg _)
  · rw [integral_const_mul,rpow_natCast]
    exact (mul_le_mul_of_nonneg_left hT.2.2 hscale).trans (le_of_eq (by unfold scale; rw [pow_succ X n]; ring))

#print axioms oscillatory_bound

end Maass.Density
