import Maass.Theorem12

/-! # The Euler factors in the explicit formula

The formal argument needs only the bound p^(1/8) at finite places.
It treats the two local parameters separately, including all powers
allowed by the Fourier support.
-/

noncomputable section
set_option autoImplicit false
open Finset Real Filter Topology
namespace Maass.Density

structure LocalFactors (s : Spectrum) where
  α : ℕ → ℕ → ℂ
  β : ℕ → ℕ → ℂ
  first : ∀ u p, p.Prime → α u p + β u p = s.hecke u p
  second : ∀ u p, p.Prime → α u p ^ 2 + α u p * β u p + β u p ^ 2 = s.hecke u (p^2)
  det : ∀ u p, p.Prime → α u p * β u p = 1
  boundA : ∀ u p, p.Prime → ‖α u p‖ ≤ (p:ℝ)^(1/8:ℝ)
  boundB : ∀ u p, p.Prime → ‖β u p‖ ≤ (p:ℝ)^(1/8:ℝ)

variable {s : Spectrum} {b T : ℝ} {F : ℝ → ℂ}

def localTerm (a : LocalFactors s) (F : ℝ → ℂ) (T : ℝ) (u p j : ℕ) : ℂ :=
  wt F T p j * (a.α u p ^ j + a.β u p ^ j)

def highPowers (a : LocalFactors s) (F : ℝ → ℂ) (b T : ℝ) (u : ℕ) : ℂ :=
  ∑ p ∈ primes T (2*b), ∑ k ∈ range ⌊2*b*log T/log 2⌋₊, localTerm a F T u p (k+3)

def eulerSum (a : LocalFactors s) (F : ℝ → ℂ) (b T : ℝ) (u : ℕ) : ℂ :=
  (∑ p ∈ primes T (2*b), localTerm a F T u p 1) +
  (∑ p ∈ primes T b, localTerm a F T u p 2) + highPowers a F b T u

lemma hecke_split (a : LocalFactors s) (F : ℝ → ℂ) (b T : ℝ) (u : ℕ) :
    F 0 - 2 * eulerSum a F b T u = model s F b T u - 2 * highPowers a F b T u := by
  have h1 : (∑ p ∈ primes T (2*b), localTerm a F T u p 1) =
      block F (fun _ => eig s u) 1 (2*b) T := by
    apply sum_congr rfl
    intro p hp
    have h := (prime_range hp).2.2
    dsimp only
    rw [localTerm,pow_one,pow_one,a.first _ _ h,eig,pow_one,if_neg h.ne_one]
  have h2 : (∑ p ∈ primes T b, localTerm a F T u p 2) =
      block F (fun _ => eig s u) 2 b T - block F (fun _ _ => 1) 2 b T := by
    unfold block
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    have h := (prime_range hp).2.2
    have he := a.second u p h
    rw [a.det _ _ h] at he
    have hn : p^2 ≠ 1 := by nlinarith [h.two_le]
    dsimp only
    rw [localTerm,eig,if_neg hn,← he]
    ring
  rw [eulerSum,h1,h2,model,correction]
  ring

def ratio : ℝ := (2:ℝ)^(-(3/8:ℝ))
def majorant (p : ℕ) := (p:ℝ)^(-(17/16:ℝ))

lemma local_bound (a : LocalFactors s) {A : ℝ} (ha : 0 ≤ A) (hF : ∀ x, ‖F x‖ ≤ A)
    (ht : 1 < T) (u p : ℕ) (hp : p.Prime) (k : ℕ) :
    ‖localTerm a F T u p (k+3)‖ ≤ (16*A / log T) * majorant p * ratio^k := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < (p:ℝ) := by linarith
  have hlog := log_nonneg (show 1 ≤ (p:ℝ) by linarith)
  have ht' := log_pos ht
  have h1 : log (p:ℝ) ≤ 16 * (p:ℝ)^(1/16:ℝ) := by
    convert log_le_rpow_div hpos.le (show (0:ℝ) < 1/16 by norm_num) using 1
    ring
  have h2 (j : ℕ) : ‖a.α u p ^ j + a.β u p ^ j‖ ≤
      2 * ((p:ℝ)^(1/8:ℝ))^j := by
    apply (norm_add_le _ _).trans
    rw [norm_pow,norm_pow,two_mul]
    exact add_le_add (pow_le_pow_left₀ (by positivity) (a.boundA u p hp) j)
      (pow_le_pow_left₀ (by positivity) (a.boundB u p hp) j)
  rw [localTerm,wt,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ log p / (2*log T)),
    abs_of_nonneg (by positivity : 0 ≤ ((p:ℝ)^(k+3))^(-(1/2:ℝ)))]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul
    (div_le_div_of_nonneg_right h1 (by positivity)) (hF _) (norm_nonneg _) (by positivity))
      (by positivity)) (h2 _) (norm_nonneg _) (by positivity)).trans ?_
  have hr : (p:ℝ)^(-(3/8:ℝ)) ≤ ratio :=
    rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr k)
    (by unfold majorant; positivity))
  have he : (p:ℝ)^(1/16:ℝ) * (((p:ℝ)^(k+3))^(-(1/2:ℝ))) *
      ((p:ℝ)^(1/8:ℝ))^(k+3) = majorant p * ((p:ℝ)^(-(3/8:ℝ)))^k := by
    unfold majorant
    rw [← rpow_natCast_mul hpos.le,← rpow_mul_natCast hpos.le,← rpow_mul_natCast hpos.le,
      ← rpow_add hpos,← rpow_add hpos,← rpow_add hpos]
    congr 1
    push_cast
    ring
  rw [mul_assoc (16*A/log T),← he]
  exact le_of_eq (by ring)


theorem high_powers_bound (a : LocalFactors s) (hf : BoundedTest F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 < T → ∀ b u, ‖highPowers a F b T u‖ ≤ C / log T := by
  obtain ⟨A,ha,hF⟩ := hf
  have hr : 0 ≤ ratio := by unfold ratio; positivity
  have hr' : ratio < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hg := hasSum_geometric_of_lt_one hr hr'
  have hm : Summable majorant := Real.summable_nat_rpow.mpr (by norm_num)
  have hn (p : ℕ) : 0 ≤ majorant p := by unfold majorant; positivity
  have hs : 0 ≤ ∑' p, majorant p := tsum_nonneg hn
  have hp := sub_pos.mpr hr'
  refine ⟨16*A*(∑' p,majorant p)*(1-ratio)⁻¹,by positivity,fun T ht b u => ?_⟩
  have hl := log_pos ht
  let S := range ⌊2*b*log T/log 2⌋₊
  have hS : (∑ k ∈ S, ratio^k) ≤ (1-ratio)⁻¹ :=
    (hg.summable.sum_le_tsum S (fun i _ => by positivity)).trans_eq hg.tsum_eq
  unfold highPowers
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ primes T (2*b), 16*A/log T * majorant p * (1-ratio)⁻¹ := by
      apply sum_le_sum
      intro p h
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum fun k _ => local_bound a ha hF ht u p (prime_range h).2.2 k).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hS (by unfold majorant; positivity)
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hm.sum_le_tsum _ (fun i _ => hn i)) (by positivity)) (by positivity)).trans
          (le_of_eq (by ring))

/-- Per-form explicit formula retaining the conductor term and all
local powers. The gamma error is uniform in the spectral parameter. -/
def AllPowersFormula (a : LocalFactors s) (F : ℝ → ℂ) (b : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ u,
    ∃ E : ℂ, ‖E‖ ≤ C/log T ∧
    HasSum (fun j => test F (((2*log T:ℝ):ℂ) * (s.rho u j - 1/2) / (2*π*Complex.I)))
      (F 0 * ↑(log (1+(s.t u)^2) / (2*log T)) - 2 * eulerSum a F b T u + E)

theorem per_form {a : LocalFactors s} (hf : BoundedTest F) (he : AllPowersFormula a F b) :
    ExplicitFormula s F b := by
  obtain ⟨C,hc,h⟩ := he
  obtain ⟨B,hb,hB⟩ := high_powers_bound a hf
  refine ⟨C+2*B+‖F 0‖,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T hT ht
  intro u
  have hl := log_pos ht
  obtain ⟨E,hE,hs⟩ := hT u
  refine ⟨hs.summable,?_⟩
  have h1 : log (1+(s.t u)^2) / (2*log T) = 1 + conductorError T (s.t u)/(2*log T) := by
    unfold conductorError
    field_simp
    ring
  have hid : statistic s F T u - model s F b T u =
      E - 2 * highPowers a F b T u + F 0 * ↑(conductorError T (s.t u)/(2*log T)) := by
    rw [statistic,hs.tsum_eq,h1,Complex.ofReal_add,Complex.ofReal_one]
    linear_combination hecke_split a F b T u
  rw [hid]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [norm_mul,Complex.norm_ofNat,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<2*log T)]
  refine (add_le_add_left (add_le_add hE (mul_le_mul_of_nonneg_left (hB T ht b u)
    (by norm_num : (0:ℝ) ≤ 2))) _).trans ?_
  field_simp
  nlinarith [norm_nonneg (F 0),mul_nonneg (show 0 ≤ C+2*B by positivity) (abs_nonneg (conductorError T (s.t u))),
    mul_nonneg (norm_nonneg (F 0)) (abs_nonneg (conductorError T (s.t u)))]

#print axioms high_powers_bound
#print axioms per_form
end Maass.Density
