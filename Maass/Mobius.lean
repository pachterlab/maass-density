import Maass.MeanSquare
import Maass.Reciprocal

/-!
# Finite Möbius approximation on the one-line

Multiplying the zeta polynomial by a truncated Möbius inverse kills the
coefficients from 2 through the length of the inverse. For the remaining
coefficients, a divisor bound and the mean square lemma suffice.
-/

noncomputable section
set_option autoImplicit false
open Real Filter Topology Finset MeasureTheory
open ArithmeticFunction hiding log
open scoped ComplexConjugate
namespace Maass.Dirichlet

variable {N K m n : ℕ} {t R : ℝ}

def pairs (N K : ℕ) := Icc 1 N ×ˢ Icc 1 K
def fiber (N K n : ℕ) := (pairs N K).filter (fun x => x.1*x.2 = n)

lemma fiber_subset (N K n : ℕ) : fiber N K n ⊆ n.divisorsAntidiagonal := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hm,hn⟩ := mem_product.mp hx
  have hp : 0 < x.1 := (mem_Icc.mp hm).1
  have hq : 0 < x.2 := (mem_Icc.mp hn).1
  exact Nat.mem_divisorsAntidiagonal.mpr ⟨he,he ▸ (mul_pos hp hq).ne'⟩

lemma fiber_small (h : n ≤ N) (h' : N ≤ K) :
    fiber N K n = n.divisorsAntidiagonal := by
  refine Subset.antisymm (fiber_subset N K n) ?_
  intro x hx
  obtain ⟨he,hne⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have hp : 0 < x.1 := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at he; exact hne he.symm)
  have hq : 0 < x.2 := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at he; exact hne he.symm)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp,?_⟩,mem_Icc.mpr ⟨hq,?_⟩⟩,he⟩
  · exact (Nat.le_mul_of_pos_right _ hq).trans (he.le.trans h)
  · exact (Nat.le_mul_of_pos_left _ hp).trans (he.le.trans (h.trans h'))

def mu (n : ℕ) : ℂ := (moebius n : ℤ)
def num (N K n : ℕ) : ℂ := ∑ x ∈ fiber N K n, mu x.1
def coeff (N K n : ℕ) : ℂ := num N K n / n
def moll (N : ℕ) := series (Icc 1 N) (fun n => mu n/n) (-2)
def line (t : ℝ) : ℂ := 1 + 2*t*Complex.I

lemma mu_bound (n : ℕ) : ‖mu n‖ ≤ 1 := by
  rw [mu,Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := n))

lemma num_small (h : n ≤ N) (h' : N ≤ K) :
    num N K n = if n = 1 then 1 else 0 := by
  rw [num,fiber_small h h',Nat.sum_divisorsAntidiagonal (fun a _ => mu a)]
  have he := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (coe_zeta_mul_coe_moebius (R := ℂ))
  simpa only [coe_zeta_mul_apply,intCoe_apply,one_apply,mu] using he

lemma num_bound (N K n : ℕ) : ‖num N K n‖ ≤ n.divisors.card := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => mu_bound x.1)).trans ?_)
  have hh := card_le_card (fiber_subset N K n)
  have he := Nat.sum_divisorsAntidiagonal (n := n) (fun _ _ => (1:ℕ))
  simp at he
  simp [he] at hh
  simpa using hh

lemma poly_eq (K : ℕ) (t : ℝ) :
    OneLine.poly (line t) (K+1) =
      series (Icc 1 K) (fun n => (n:ℂ)⁻¹) (-2) t := by
  rw [OneLine.poly,series,show Ico 1 (K+1) = Icc 1 K by ext; simp]
  apply sum_congr rfl
  intro n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have he : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 from (Nat.ne_of_gt (mem_Icc.mp hn).1))
  rw [OneLine.term,line,Complex.ofReal_natCast,neg_add,Complex.cpow_add _ _ he,
    Complex.cpow_neg_one,Complex.cpow_def_of_ne_zero he,wave,Complex.ofReal_mul,
    ← Complex.ofReal_natCast n,Complex.ofReal_log hn'.le]
  push_cast
  congr 2
  ring

lemma combine (t : ℝ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    mu m / m * wave (-2 * log m) t * ((n:ℂ)⁻¹ * wave (-2 * log n) t) =
      mu m / ↑(m*n:ℕ) * wave (-2 * log ↑(m*n:ℕ)) t := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Nat.cast_mul,Nat.cast_mul,log_mul hm'.ne' hn'.ne',mul_add,wave_add,
    div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

lemma convolution (N K : ℕ) (t : ℝ) :
    moll N t * OneLine.poly (line t) (K+1) =
      series (Icc 1 (N*K)) (coeff N K) (-2) t := by
  rw [poly_eq,moll,series,series,series,sum_mul_sum]
  let f := fun x : ℕ × ℕ => mu x.1 / x.1 * wave (-2 * log x.1) t *
      ((x.2:ℂ)⁻¹ * wave (-2 * log x.2) t)
  have hp : ∀ x ∈ pairs N K, x.1*x.2 ∈ Icc 1 (N*K) := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
    obtain ⟨h₃,h₄⟩ := mem_Icc.mp hb
    exact mem_Icc.mpr ⟨Nat.mul_pos h₁ h₃,Nat.mul_le_mul h₂ h₄⟩
  refine (sum_product (Icc 1 N) (Icc 1 K) f).symm.trans ?_
  erw [← sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1*x.2) hp]
  apply sum_congr rfl
  intro n _
  rw [coeff,num,Finset.sum_div,sum_mul]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  rw [← he]
  exact combine t (mem_Icc.mp ha).1 (mem_Icc.mp hb).1

lemma error_eq (hN : 1 ≤ N) (hK : N ≤ K) (t : ℝ) :
    moll N t * OneLine.poly (line t) (K+1) - 1 =
      series (Ioc N (N*K)) (coeff N K) (-2) t := by
  have hle := Nat.le_mul_of_pos_right N (hN.trans hK)
  have he : Icc 1 (N*K) = Icc 1 N ∪ Ioc N (N*K) := by ext; simp; omega
  have hd : Disjoint (Icc 1 N) (Ioc N (N*K)) := by
    rw [disjoint_left]
    intro i hi hi'
    exact (mem_Ioc.mp hi').1.not_ge (mem_Icc.mp hi).2
  rw [convolution,series,he,sum_union hd,series,add_comm,add_sub_assoc]
  suffices (∑ n ∈ Icc 1 N, coeff N K n * wave (-2*log n) t) = 1 by rw [this,sub_self,add_zero]
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hN⟩)]
  · simp [coeff,num_small hN hK,wave]
  · intro n hn hne
    simp [coeff,num_small (mem_Icc.mp hn).2 hK,hne]

lemma tail_sq (hN : 1 ≤ N) (hK : N ≤ K) :
    ∑ n ∈ Ioc N K, ((n:ℝ)⁻¹)^2 ≤ 1/N := by
  suffices ∑ n ∈ Ioc N K, ((n:ℝ)⁻¹)^2 ≤ 1/N - 1/K by
    exact this.trans (sub_le_self _ (by positivity))
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K h ih =>
    have hp : 0 < (K:ℝ) := by exact_mod_cast hN.trans h
    rw [sum_Ioc_succ_top h,Nat.cast_succ]
    have he : ((K+1:ℝ)⁻¹)^2 ≤ 1/K - 1/(K+1:ℝ) := by field_simp; linarith
    linarith

theorem mollified_mean {B : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N) (hK : N ≤ K)
    (hb : ∀ n : ℕ, 0 < n → n ≤ N*K → (n.divisors.card:ℝ) ≤ B) :
    (∫ t in Set.Ioc (-R) R, ‖moll N t * OneLine.poly (line t) (K+1) - 1‖^2) ≤
      B^2 * (2*R/N + 4*(1+log ↑(N*K:ℕ))^2) := by
  have h (n : ℕ) (hn : n ∈ Ioc N (N*K)) : ‖coeff N K n‖ ≤ B/n := by
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    rw [coeff,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right ((num_bound _ _ _).trans (hb n (by omega) hr)) (by positivity)
  have hs : Ioc N (N*K) ⊆ Icc 1 (N*K) := by intro n hn; simp at *; omega
  simp_rw [error_eq hN hK]
  refine (mean_square hR (by norm_num : 1 ≤ |(-2:ℝ)|) hs h).trans ?_
  have htail : ∑ n ∈ Ioc N (N*K), ‖coeff N K n‖^2 ≤ B^2 * (1/N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (tail_sq hN (Nat.le_mul_of_pos_right N (hN.trans hK))) (sq_nonneg B))
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    rw [← mul_pow,← div_eq_mul_inv]
    exact pow_le_pow_left₀ (norm_nonneg _) (h n hn) _
  exact (add_le_add_left (mul_le_mul_of_nonneg_left htail
    (by positivity : 0 ≤ 2*R)) _).trans_eq (by ring)

#print axioms mollified_mean

lemma local_factor (d : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ p k : ℕ, 2 ≤ p →
      (k+1)^d ≤ (if p < (2^d) then C else 1) * p^k := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt d (show (1:ℝ) < 2 by norm_num)).eventually
      (gt_mem_nhds zero_lt_one))
  refine ⟨(N+1)^d+2,by omega, fun p k hp => ?_⟩
  split
  · by_cases h : N ≤ k+1
    · have he : (k+1)^d ≤ 2^(k+1) := by
        have hh := (div_lt_one (by positivity : (0:ℝ) < 2^(k+1))).mp (hN _ h)
        exact_mod_cast hh.le
      refine he.trans ?_
      rw [pow_succ']
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hp _)
    · exact (Nat.pow_le_pow_left (by omega : k+1 ≤ N+1) d).trans
        ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  · rename_i h
    rw [one_mul]
    have he : k+1 ≤ 2^k := Nat.lt_two_pow_self
    refine (Nat.pow_le_pow_left he d).trans ?_
    rw [← pow_mul,mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by omega) _

lemma divisor_bound (d : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n : ℕ, 0 < n → n.divisors.card^d ≤ B*n := by
  obtain ⟨C,hc,h⟩ := local_factor d
  refine ⟨C^(2^d),one_le_pow₀ hc,fun n hn => ?_⟩
  let f (p : ℕ) := if p < (2^d) then C else 1
  have hf : ∏ p ∈ n.primeFactors, f p ≤ C^(2^d) := by
    rw [show (∏ p ∈ n.primeFactors, f p) = C^((n.primeFactors.filter (· < (2^d))).card) by
      simp [f,← prod_filter]]
    apply pow_le_pow_right₀ hc
    exact (card_le_card (show n.primeFactors.filter (· < (2^d)) ⊆ range (2^d) from fun _ hp =>
      mem_range.mpr (mem_filter.mp hp).2)).trans (card_range _).le
  rw [Nat.card_divisors hn.ne',← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (f p * p ^ n.factorization p) :=
      prod_le_prod' fun p hp => h p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ _ := by rw [prod_mul_distrib,← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hn.ne']
                exact Nat.mul_le_mul_right n hf


lemma divisor_power {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N n : ℕ, 1 ≤ N → 1 ≤ n → n ≤ N^5 →
      (n.divisors.card:ℝ) ≤ C * (N:ℝ)^ε := by
  obtain ⟨d,hd⟩ := exists_nat_gt (5/ε)
  have hd' : 0 < d := by exact_mod_cast (lt_trans (by positivity) hd : (0:ℝ) < d)
  obtain ⟨C,hC,h⟩ := divisor_bound d
  have hc : (1:ℝ) ≤ C := by exact_mod_cast hC
  refine ⟨C,hc,fun N n hN hn h' => ?_⟩
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  apply le_of_pow_le_pow_left₀ hd'.ne' (by positivity)
  rw [mul_pow,← rpow_mul_natCast (by positivity)]
  have he : (n.divisors.card:ℝ)^d ≤ C*(N:ℝ)^5 := by
    exact_mod_cast ((h n hn).trans (Nat.mul_le_mul_left C h'))
  refine he.trans (mul_le_mul (le_self_pow₀ hc hd'.ne') ?_ (by positivity) (by positivity))
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hN' (by push_cast; linarith [(div_lt_iff₀ hε).mp hd])

def size (N : ℕ) := 1+log N
def reach (N : ℕ) := (N:ℝ)*(size N)^2
def residual (N : ℕ) (t : ℝ) := moll N t * OneLine.poly (line t) (N^4+1) - 1

lemma size_ge (hn : 1 ≤ N) : 1 ≤ size N :=
  le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hn))

lemma size_le (hn : 1 ≤ N) : size N ≤ N := by
  unfold size
  linarith [log_le_sub_one_of_pos (show 0 < (N:ℝ) by exact_mod_cast hn)]

lemma reach_pos (hn : 1 ≤ N) : 0 < reach N := by
  have := size_ge hn
  unfold reach
  positivity

lemma residual_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      (∫ t in Set.Ioc (-reach N) (reach N), ‖residual N t‖^2) ≤
        C * ((N:ℝ)^ε)^2 * (size N)^2 := by
  obtain ⟨B,hb,h⟩ := divisor_power hε
  refine ⟨102 * B^2,by nlinarith,fun N hn => ?_⟩
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hs := size_ge hn
  have he : N * N^4 = N^5 := by ring
  refine (mollified_mean (reach_pos hn).le hn (le_self_pow₀ hn (by decide : (4:ℕ) ≠ 0))
    (B := B * (N:ℝ)^ε) (fun n hn' hle => h N n hn hn' (he ▸ hle))).trans ?_
  rw [he,Nat.cast_pow,log_pow]
  push_cast
  have hg : 0 ≤ log N := log_nonneg (by exact_mod_cast hn)
  have hr : 2*reach N/N = 2*(size N)^2 := by unfold reach; field_simp
  rw [hr]
  have hl : 1 + 5*log N ≤ 5*size N := by unfold size; linarith
  calc
    _ ≤ (B * (N:ℝ)^ε)^2 * (2*(size N)^2 + 4*(5*size N)^2) := by gcongr
    _ = _ := by ring

#print axioms residual_bound

lemma moll_bound (N : ℕ) (t : ℝ) : ‖moll N t‖ ≤ size N := by
  have h := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  unfold moll series
  refine (norm_sum_le _ _).trans (le_trans ?_ h)
  apply sum_le_sum
  intro n _
  rw [norm_mul,wave_norm,mul_one,norm_div,Complex.norm_natCast,← one_div]
  exact div_le_div_of_nonneg_right (mu_bound _) (by positivity)

lemma reach_bound (hn : 1 ≤ N) : reach N ≤ (N:ℝ)^3 := by
  have := size_ge hn
  have := size_le hn
  unfold reach
  calc
    _ ≤ (N:ℝ)*N^2 := by gcongr
    _ = _ := by ring

def inv (t : ℝ) := (riemannZeta (line t))⁻¹

lemma inv_bound :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ N : ℕ, 1 ≤ N → ∀ t : ℝ, |t| ≤ reach N →
      ‖inv t‖ ≤ D*(size N)^10 := by
  obtain ⟨B,hb,h⟩ := OneLine.line_bound
  refine ⟨max 1 (B*3^10),le_max_left _ _,fun N hn t ht => ?_⟩
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h₁ : 1+|t| ≤ 2*(N:ℝ)^3 := by
    linarith [ht.trans (reach_bound hn),one_le_pow₀ hN (n := 3)]
  have h₂ : 1+log (1+|t|) ≤ 3*size N := by
    have he := log_le_log (by positivity) h₁
    rw [log_mul (by norm_num) (by positivity),log_pow] at he
    unfold size
    push_cast at he
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  refine (h t).trans ?_
  have : 0 ≤ log (1+|t|) := log_nonneg (by simp)
  calc
    _ ≤ B * (3*size N)^10 := by gcongr
    _ = B*3^10 * (size N)^10 := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

lemma poly_error (hn : 1 ≤ N) (ht : |t| ≤ reach N) (ht' : t ≠ 0) :
    ‖riemannZeta (line t) - OneLine.poly (line t) (N^4+1)‖ ≤ 6/N + 1/|t| := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h₁ : ‖line t‖ ≤ 3*(N:ℝ)^3 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [line,abs_mul]
    linarith [ht.trans (reach_bound hn),one_le_pow₀ hN (n := 3)]
  have h₂ : |t| ≤ ‖1-line t‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [line,abs_mul]
    linarith [abs_nonneg t]
  have hne : line t ≠ 1 := by
    intro e
    rw [e,sub_self,norm_zero] at h₂
    exact (abs_pos.mpr ht').not_ge h₂
  refine (OneLine.closed_bound (by simp [line]) hne (Nat.succ_pos _)).trans ?_
  push_cast
  refine add_le_add ?_ (one_div_le_one_div_of_le (abs_pos.mpr ht') h₂)
  calc
    _ ≤ 2*(3*(N:ℝ)^3)/(N:ℝ)^4 := by gcongr; linarith
    _ = _ := by field_simp; ring

lemma residual_cont (N : ℕ) : Continuous (residual N) := by
  unfold residual
  simp_rw [poly_eq]
  exact ((series_cont _ _ _).mul (series_cont _ _ _)).sub continuous_const

lemma weighted_error {A W : ℝ} (hn : 1 ≤ N) (ht : |t| ≤ reach N)
    (ha : 0 ≤ A) (hw : |W| ≤ A) (hw' : |W| ≤ A*|t|/N) :
    |W| * ‖moll N t - inv t‖ ≤
      (A * ‖residual N t‖ + size N * (7*A/N)) * ‖inv t‖ := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hs := size_ge hn
  by_cases ht' : t = 0
  · rw [ht',abs_zero,mul_zero,zero_div] at hw'
    rw [le_antisymm hw' (abs_nonneg W),zero_mul]
    positivity
  have hz := riemannZeta_ne_zero_of_one_le_re (s := line t) (by simp [line])
  let Z := riemannZeta (line t)
  let P := OneLine.poly (line t) (N^4+1)
  have he : moll N t - inv t = (residual N t + moll N t * (Z-P)) * inv t := by
    rw [residual,inv]
    dsimp [P,Z]
    field_simp
    ring
  have hwz : |W| * ‖Z-P‖ ≤ 7*A/N := by
    refine (mul_le_mul_of_nonneg_left (poly_error hn ht ht') (abs_nonneg _)).trans ?_
    rw [mul_add]
    refine (add_le_add (mul_le_mul_of_nonneg_right hw (by positivity : (0:ℝ) ≤ 6/N))
      (mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ 1/|t|))).trans_eq ?_
    have := abs_pos.mpr ht'
    field_simp
    ring
  rw [he,norm_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans ?_
  rw [mul_add,norm_mul,mul_left_comm |W| ‖moll N t‖]
  exact add_le_add (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
    (mul_le_mul (moll_bound N t) hwz (by positivity) (by linarith))

def gap (N : ℕ) (t : ℝ) := ‖residual N t‖ + 1/N

lemma approx_bound {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t : ℝ, |t| ≤ reach N →
      ∀ W : ℝ, |W| ≤ A → |W| ≤ A*|t|/N →
      ‖W*(‖inv t‖^2 - ‖moll N t‖^2)‖ ≤ C*(size N)^21 * gap N t := by
  obtain ⟨D,hD,h⟩ := inv_bound
  refine ⟨7*A*D*(D+1),by positivity,fun N hn t ht W hw hw' => ?_⟩
  have hs := size_ge hn
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have h₁ : ‖inv t‖ + ‖moll N t‖ ≤ (D+1)*(size N)^10 := by
    rw [add_mul,one_mul]
    exact add_le_add (h N hn t ht) ((moll_bound N t).trans (le_self_pow₀ hs (by decide)))
  have h₂ : A*‖residual N t‖ + size N*(7*A/N) ≤ 7*A*size N*gap N t := by
    unfold gap
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (show A ≤ 7*A*size N by nlinarith) (norm_nonneg _)) (by exact le_of_eq (by ring))
  rw [Real.norm_eq_abs,abs_mul,sq_sub_sq,mul_comm (‖inv t‖ + ‖moll N t‖),abs_mul,abs_of_nonneg (by positivity :
    0 ≤ ‖inv t‖ + ‖moll N t‖),abs_sub_comm,← mul_assoc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (abs_nonneg _))
    h₁ (by positivity) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (weighted_error hn ht ha.le hw hw') (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₂ (h N hn t ht)
    (norm_nonneg _) (by unfold gap; positivity)) (by positivity)).trans_eq ?_
  ring

lemma gap_cont (N : ℕ) : Continuous (gap N) := (residual_cont N).norm.add continuous_const

lemma gap_mean {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      (∫ t in Set.Ioc (-reach N) (reach N), (gap N t)^2) ≤
        C * ((N:ℝ)^ε)^2 * (size N)^2 := by
  obtain ⟨C,hC,h⟩ := residual_bound hε
  refine ⟨2*C+4,by linarith,fun N hn => ?_⟩
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have ht := reach_pos hn
  have hi (f : ℝ → ℝ) (hf : Continuous f) :
      IntegrableOn f (Set.Ioc (-reach N) (reach N)) :=
    hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have he (t : ℝ) : (gap N t)^2 ≤ 2*‖residual N t‖^2 + 2*(1/(N:ℝ))^2 := by
    unfold gap
    nlinarith [sq_nonneg (‖residual N t‖ - 1/N)]
  have hi' := hi (fun t => 2*‖residual N t‖^2)
    (continuous_const.mul ((residual_cont N).norm.pow 2))
  have hc := hi (fun _ => 2*(1/(N:ℝ))^2) continuous_const
  refine (integral_mono (hi _ ((gap_cont N).pow 2)) (hi'.add hc) he).trans ?_
  erw [integral_add hi' hc,integral_const_mul,← intervalIntegral.integral_of_le (neg_le_self ht.le)
    (f := fun _ => 2*(1/(N:ℝ))^2),intervalIntegral.integral_const,smul_eq_mul]
  have h₁ : (reach N - -reach N) * (2*(1/(N:ℝ))^2) ≤ 4*((N:ℝ)^ε)^2 * size N^2 := by
    rw [show (reach N - -reach N) * (2*(1/(N:ℝ))^2) = 4*size N^2/N by
      unfold reach; field_simp; ring]
    refine (div_le_self (by positivity) hN).trans ?_
    rw [mul_right_comm]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_rpow hN hε.le))
  exact (add_le_add (mul_le_mul_of_nonneg_left (h N hn) (by norm_num : (0:ℝ) ≤ 2)) h₁).trans_eq
    (by ring)

#print axioms approx_bound
#print axioms gap_mean

end Maass.Dirichlet
