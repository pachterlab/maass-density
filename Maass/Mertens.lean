import Mathlib

/-! # Mertens' first estimate and smooth prime sums on the logarithmic scale -/

noncomputable section
set_option autoImplicit false
open Finset Real Filter Topology MeasureTheory
open scoped ArithmeticFunction
namespace Maass.Mertens

def vm (x : ℝ) := ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / (d:ℝ)
def ps (x : ℝ) := ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, log p / p

lemma factorial_id (n : ℕ) :
    (∑ d ∈ Ioc 0 n, Λ d * (↑(n/d):ℝ)) = log n.factorial := by
  rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum,ArithmeticFunction.vonMangoldt_mul_zeta]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (by omega),ih,Nat.factorial_succ,Nat.cast_mul,
      log_mul (by positivity) (by positivity),ArithmeticFunction.log_apply,add_comm]

lemma vm_bounds {n : ℕ} (hn : 1 ≤ n) :
    log n - 1 ≤ vm n ∧ vm n ≤ log n + (log 4+4) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hl : (n:ℝ) * log n - n ≤ log n.factorial := by
    have h := log_le_log (by positivity) (pow_div_factorial_le_exp n hp.le n)
    rw [log_exp,log_div (by positivity) (by positivity),log_pow] at h
    linarith
  have hu : log n.factorial ≤ (n:ℝ) * log n := by
    have h : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    simpa only [log_pow] using log_le_log (by positivity) h
  unfold vm
  rw [Nat.floor_natCast]
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_sub,mul_one,mul_sum]
    refine hl.trans ?_
    rw [← factorial_id]
    apply sum_le_sum
    intro d _
    rw [mul_div_left_comm]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
  · apply le_of_mul_le_mul_right _ hp
    rw [sum_mul,add_mul,mul_comm (log _)]
    refine le_trans ?_ (add_le_add hu (Chebyshev.psi_le_const_mul_self hp.le))
    rw [← factorial_id,Chebyshev.psi,Nat.floor_natCast,← sum_add_distrib]
    apply sum_le_sum
    intro d _
    rw [div_mul_eq_mul_div,mul_div_assoc,← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    simpa only [Nat.floor_div_natCast,Nat.floor_natCast] using
      (Nat.lt_floor_add_one ((n:ℝ)/d)).le

lemma vm_real {x : ℝ} (hx : 1 ≤ x) : log x - 2 ≤ vm x ∧ vm x ≤ log x + (log 4+4) := by
  have hn := Nat.floor_pos.mpr hx
  have hp : 1 ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast hn
  have he : vm (⌊x⌋₊:ℝ) = vm x := by simp [vm]
  obtain ⟨hl,hu⟩ := vm_bounds hn
  rw [he] at hl hu
  have h₁ := log_le_log (by linarith : 0 < (⌊x⌋₊:ℝ)) (Nat.floor_le (show 0 ≤ x by linarith))
  have h₂ := log_le_log (by linarith : 0 < x)
    (show x ≤ 2 * (⌊x⌋₊:ℝ) by linarith [Nat.lt_floor_add_one x])
  rw [log_mul (by norm_num) (by linarith)] at h₂
  constructor <;> linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]


def a (n : ℕ) := Λ n / (n:ℝ)^2
lemma a_nonneg (n : ℕ) : 0 ≤ a n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)

lemma a_summable : Summable a := by
  have h : Summable (LSeries.term (fun n => (Λ n:ℂ)) 2) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  apply h.norm.congr
  intro n
  by_cases hn : n = 0
  · simp [hn,LSeries.term,a]
  simp only [LSeries.term,if_neg hn,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,a]
  norm_cast

def layer (x : ℝ) (k : ℕ) :=
  ∑ p ∈ Ioc 0 ⌊x^((1:ℝ)/k)⌋₊ with p.Prime, Λ (p^k) / ((p^k:ℕ):ℝ)

lemma layer_bound (x : ℝ) (k : ℕ) :
    layer x (k+2) ≤ (∑' n, a n) * (1/2:ℝ)^k := by
  let s := (Ioc 0 ⌊x^((1:ℝ)/(↑(k+2:ℕ):ℝ))⌋₊).filter Nat.Prime
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (a_summable.sum_le_tsum s (fun i _ => a_nonneg i)) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  have h : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),Nat.cast_pow,pow_add,
    mul_comm ((p:ℝ)^k),← div_div, a]
  rw [div_eq_mul_one_div _ ((p:ℝ)^k),← one_div_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) h) _)
    (a_nonneg _)


lemma ps_le_vm (x : ℝ) : ps x ≤ vm x := by
  unfold vm ps
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime _)
    (fun i _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)))
  apply le_of_eq
  apply sum_congr rfl
  intro i h
  rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp h).2]

lemma vm_le_ps {x : ℝ} (hx : 1 ≤ x) :
    vm x ≤ ps x + 4 * (∑' n, a n) * 2 := by
  have hsum : vm x = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, layer x k := by
    unfold vm layer
    rw [← Chebyshev.sum_PrimePow_eq_sum_sum (fun n => Λ n / (n:ℝ)) (by linarith : 0 ≤ x)]
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi he
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      (show ¬IsPrimePow i from fun h => he (mem_filter.mpr ⟨hi,h⟩)),zero_div]
  have h1 : layer x 1 = ps x := by
    simp only [layer,ps,Nat.cast_one,div_one,rpow_one,pow_one]
    apply sum_congr rfl
    intro i h
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp h).2]
  have hpos (k : ℕ) : 0 ≤ layer x k :=
    sum_nonneg fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  let s := (Icc 1 ⌊log x / log 2⌋₊).erase 1
  have he : Icc 1 ⌊log x / log 2⌋₊ ⊆ insert 1 s := by
    intro i hi
    by_cases h : i = 1
    · simp [h]
    exact mem_insert_of_mem (mem_erase.mpr ⟨h,hi⟩)
  have hg : HasSum (fun k : ℕ => (1/2:ℝ)^k) 2 := by
    convert hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) < 1 by norm_num) using 1
    norm_num
  rw [hsum]
  refine le_trans (sum_le_sum_of_subset_of_nonneg he (fun i _ _ => hpos i)) ?_
  rw [sum_insert (show 1 ∉ s by simp [s]),h1]
  apply add_le_add_right
  have hA : 0 ≤ ∑' n, a n := tsum_nonneg a_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hg.summable.sum_le_tsum s (fun i _ => by positivity) |>.trans_eq hg.tsum_eq)
      (by positivity : 0 ≤ 4 * ∑' n, a n))
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hk' : 2 ≤ k := by simp [s] at hk; omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk'
  exact (layer_bound x j).trans (le_of_eq (by rw [pow_add]; ring))

theorem first_mertens :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, 1 ≤ x → |ps x - log x| ≤ A := by
  have hA : 0 ≤ ∑' n, a n := tsum_nonneg a_nonneg
  have h4 := log_pos (show (1:ℝ) < 4 by norm_num)
  refine ⟨log 4 + 6 + 8*(∑' n, a n),by positivity,fun x hx => ?_⟩
  obtain ⟨hl,hu⟩ := vm_real hx
  rw [abs_le]
  constructor <;> linarith [ps_le_vm x, vm_le_ps hx]




def primes (T b : ℝ) := (Ioc 0 ⌊T^b⌋₊).filter Nat.Prime
def loc (T : ℝ) (p : ℕ) := log p / log T
def wt (T : ℝ) (p : ℕ) := log p / p / log T

def stairs (T b x : ℝ) :=
  ∑ p ∈ primes T b, (Set.Ici (loc T p)).indicator (fun _ => wt T p) x

lemma loc_le {T x : ℝ} (ht : 1 < T) {p : ℕ} (hp : p.Prime) :
    loc T p ≤ x ↔ p ≤ ⌊T^x⌋₊ := by
  have hT : 0 < T := by linarith
  rw [loc,div_le_iff₀ (log_pos ht),Nat.le_floor_iff (by positivity),
    le_rpow_iff_log_le (by exact_mod_cast hp.pos) hT]

lemma stairs_eq {T b x : ℝ} (ht : 1 < T) (hx : x ≤ b) :
    stairs T b x = ps (T^x) / log T := by
  have he : ((primes T b).filter (fun p => x ∈ Set.Ici (loc T p))) = primes T x := by
    ext p
    simp only [primes,mem_filter,mem_Ioc,Set.mem_Ici]
    constructor
    · rintro ⟨⟨⟨h₁,_⟩,hp⟩,h⟩
      exact ⟨⟨h₁,(loc_le ht hp).mp h⟩,hp⟩
    · rintro ⟨⟨h₁,h⟩,hp⟩
      have hl := (loc_le ht hp).mpr h
      exact ⟨⟨⟨h₁,(loc_le ht hp).mp (hl.trans hx)⟩,hp⟩,hl⟩
  unfold stairs ps
  simp only [Set.indicator,← sum_filter,he]
  rw [sum_div]
  rfl

lemma stairs_error {A : ℝ} (h : ∀ y : ℝ, 1 ≤ y → |ps y - log y| ≤ A)
    {T b x : ℝ} (ht : 1 < T) (hx : x ∈ Set.Ioc 0 b) :
    |stairs T b x - x| ≤ A / log T := by
  have he := h (T^x) (one_le_rpow ht.le hx.1.le)
  rw [log_rpow (by linarith : 0 < T)] at he
  rw [stairs_eq ht hx.2,div_sub' (log_pos ht).ne',mul_comm (log T),abs_div,abs_of_pos (log_pos ht)]
  exact div_le_div_of_nonneg_right he (log_pos ht).le

lemma stairs_limit {b : ℝ} (g : ℝ → ℂ) (hc : Continuous g) :
    Tendsto (fun T => ∫ x in Set.Ioc 0 b, (stairs T b x:ℂ) * g x)
      atTop (𝓝 (∫ x in Set.Ioc 0 b, (x:ℂ) * g x)) := by
  obtain ⟨A,ha,h⟩ := first_mertens
  have hl : Tendsto (fun T : ℝ => A / log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => (|b|+1) * ‖g x‖) _ _ ((hc.norm.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).const_mul _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have ht : Tendsto (fun T => stairs T b x) atTop (𝓝 x) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
      filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
      rw [Real.norm_eq_abs]
      exact stairs_error h ht hx
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const _
  · filter_upwards with T
    have hs : Measurable (stairs T b) := by unfold stairs; fun_prop (disch := exact measurableSet_Ici)
    exact (Complex.continuous_ofReal.measurable.comp hs).aestronglyMeasurable.mul
      hc.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (1:ℝ),hl.eventually (gt_mem_nhds zero_lt_one)] with T ht he
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have he' := abs_le.mp ((stairs_error h ht hx).trans he.le)
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,le_abs_self b,abs_nonneg b]


def smoothSum (F : ℝ → ℂ) (b T : ℝ) :=
  ∑ p ∈ primes T b, (wt T p:ℂ) * F (loc T p)

lemma abel {F : ℝ → ℂ} (hc : ContDiff ℝ 1 F) {b T : ℝ} (ht : 1 < T) :
    (∫ x in Set.Ioc 0 b, (stairs T b x:ℂ) * deriv F x) =
    (stairs T b b:ℂ) * F b - smoothSum F b T := by
  have hd := hc.continuous_deriv le_rfl
  have hp (p : ℕ) (h : p ∈ primes T b) : 0 < loc T p ∧ loc T p ≤ b := by
    obtain ⟨hh,hh'⟩ := mem_filter.mp h
    exact ⟨div_pos (log_pos (by exact_mod_cast hh'.one_lt)) (log_pos ht),
      (loc_le ht hh').mpr (mem_Ioc.mp hh).2⟩
  let f := fun p : ℕ => (Set.Ici (loc T p)).indicator
    (fun x => (wt T p:ℂ) * deriv F x)
  have hi (p : ℕ) (_ : p ∈ primes T b) : IntegrableOn (f p) (Set.Ioc 0 b) := by
    apply Integrable.indicator _ measurableSet_Ici
    exact ((hd.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _)
  have he : ∀ x, (stairs T b x:ℂ) * deriv F x = ∑ p ∈ primes T b, f p x := by
    intro x
    rw [stairs, Complex.ofReal_sum, sum_mul]
    apply sum_congr rfl
    intro p _
    by_cases h : x ∈ Set.Ici (loc T p) <;> simp [f,h]
  have hi' (p : ℕ) (h : p ∈ primes T b) :
      (∫ x in Set.Ioc 0 b, f p x) = (wt T p:ℂ) * (F b - F (loc T p)) := by
    obtain ⟨h₁,h₂⟩ := hp p h
    have hs : Set.Ioc 0 b ∩ Set.Ici (loc T p) = Set.Icc (loc T p) b := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ici,Set.mem_Icc]
      grind
    unfold f
    rw [setIntegral_indicator measurableSet_Ici,hs,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h₂,
      ← intervalIntegral.integral_deriv_eq_sub (fun x _ => hc.differentiable one_ne_zero x)
        (hd.intervalIntegrable _ _)]
    exact intervalIntegral.integral_const_mul _ _
  simp_rw [he]
  rw [integral_finset_sum _ hi,stairs,Complex.ofReal_sum,sum_mul,smoothSum,← sum_sub_distrib]
  apply sum_congr rfl
  intro p h
  rw [hi' p h,Set.indicator_of_mem (show b ∈ Set.Ici (loc T p) from (hp p h).2),mul_sub]


theorem weighted {F : ℝ → ℂ} (hc : ContDiff ℝ 1 F) {b : ℝ} (hb : 0 < b) :
    Tendsto (smoothSum F b) atTop (𝓝 (∫ x in (0:ℝ)..b, F x)) := by
  obtain ⟨A,_,h⟩ := first_mertens
  have hl : Tendsto (fun T : ℝ => A / log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have ht : Tendsto (fun T => stairs T b b) atTop (𝓝 b) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    rw [Real.norm_eq_abs]
    exact stairs_error h ht ⟨hb,le_rfl⟩
  have hd := hc.continuous_deriv le_rfl
  have hlim := ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const
    (F b)).sub (stairs_limit (b := b) (deriv F) hd)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := b) (u := fun x : ℝ => (x:ℂ)) (u' := fun _ => (1:ℂ))
    (v := F) (v' := deriv F)
    (fun x _ => Complex.ofRealCLM.hasDerivAt) (fun x _ =>
      (hc.differentiable one_ne_zero x).hasDerivAt)
    (intervalIntegrable_const) (hd.intervalIntegrable _ _)
  simp only [Complex.ofReal_zero,zero_mul,sub_zero,one_mul] at he
  rw [← intervalIntegral.integral_of_le hb.le] at hlim
  erw [he,sub_sub_cancel] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  change (stairs T b b:ℂ) * F b - _ = _
  rw [abel hc hT,sub_sub_cancel]

lemma even_half {F : ℝ → ℂ} (hc : Continuous F) (he : Function.Even F) {b : ℝ} (hb : 0 < b)
    (hf : tsupport F ⊆ Set.Icc (-b) b) :
    (∫ x in (0:ℝ)..b, F x) = (∫ x, F x) / 2 := by
  have hs : (∫ x in Set.Icc (-b) b, F x) = ∫ x, F x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact by_contra fun h => hx (hf (subset_closure (show x ∈ Function.support F from h)))
  have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := b) F
  simp only [neg_zero,he _] at hneg
  rw [← hs,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-b) 0)
      (hc.intervalIntegrable 0 b),← hneg]
  ring

#print axioms first_mertens
#print axioms weighted
end Maass.Mertens
