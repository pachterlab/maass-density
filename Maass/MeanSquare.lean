import Mathlib

/-!
# A mean square estimate for finite Dirichlet polynomials

An elementary estimate for the off-diagonal uses only a bound on n |a n|.
In particular no separation assumption on the logarithms is needed.
-/

noncomputable section
set_option autoImplicit false
open Real Filter Topology Finset MeasureTheory
open scoped ComplexConjugate
namespace Maass.Dirichlet

def wave (u t : ℝ) := Complex.exp (↑t * (↑u * Complex.I))

@[simp] lemma wave_norm (u t : ℝ) : ‖wave u t‖ = 1 := by
  rw [wave,← mul_assoc,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

lemma wave_add (u v t : ℝ) : wave (u+v) t = wave u t * wave v t := by
  simp [wave,add_mul,mul_add,Complex.exp_add]

lemma wave_neg (u t : ℝ) : wave (-u) t = conj (wave u t) := by
  simp [wave,← Complex.exp_conj]

lemma wave_sub (u v t : ℝ) : wave (u-v) t = wave u t * conj (wave v t) := by
  rw [sub_eq_add_neg,wave_add,wave_neg]

lemma wave_deriv (u t : ℝ) :
    HasDerivAt (wave u) (wave u t * (↑u * Complex.I)) t := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  simpa [wave] using (h.mul_const (↑u * Complex.I)).cexp

lemma wave_cont (u : ℝ) : Continuous (wave u) :=
  continuous_iff_continuousAt.mpr fun t => (wave_deriv u t).continuousAt

variable {R u : ℝ}

lemma wave_bound (hR : 0 ≤ R) (hu : u ≠ 0) :
    ‖∫ t in Set.Ioc (-R) R, wave u t‖ ≤ 2/|u| := by
  have he : (u:ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero
  have hd (t : ℝ) : HasDerivAt (fun t => wave u t / (↑u * Complex.I)) (wave u t) t := by
    simpa [he] using (wave_deriv u t).div_const (↑u * Complex.I)
  rw [← intervalIntegral.integral_of_le (neg_le_self hR),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((wave_cont u).intervalIntegrable _ _),← sub_div,norm_div,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by simp; norm_num)) (abs_nonneg _)

def series (S : Finset ℕ) (a : ℕ → ℂ) (k t : ℝ) :=
  ∑ n ∈ S, a n * wave (k * log n) t

lemma series_cont (S : Finset ℕ) (a : ℕ → ℂ) (k : ℝ) :
    Continuous (series S a k) := by
  unfold series
  exact continuous_finset_sum _ fun _ _ => continuous_const.mul (wave_cont _)

variable {N n m : ℕ} {k B : ℝ} {a : ℕ → ℂ} {S : Finset ℕ}

def corr (R k : ℝ) (a : ℕ → ℂ) (n m : ℕ) :=
  a n * conj (a m) * ∫ t in Set.Ioc (-R) R, wave (k*log n - k*log m) t

lemma expansion (S : Finset ℕ) (a : ℕ → ℂ) (k R : ℝ) :
    ↑(∫ t in Set.Ioc (-R) R, ‖series S a k t‖^2) =
      ∑ n ∈ S, ∑ m ∈ S, corr R k a n m := by
  let f := fun (n m : ℕ) (t : ℝ) =>
    a n * conj (a m) * wave (k*log n - k*log m) t
  have hf (n m : ℕ) : IntegrableOn (f n m) (Set.Ioc (-R) R) :=
    (continuous_const.mul (wave_cont _)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have he (t : ℝ) : (↑(‖series S a k t‖^2) : ℂ) = ∑ n ∈ S, ∑ m ∈ S, f n m t := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,series,map_sum,sum_mul_sum]
    exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by
      rw [map_mul]; dsimp [f]; rw [wave_sub]; ring
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finset_sum _ (fun n _ => integrable_finset_sum _ fun m _ => hf n m)]
  apply sum_congr rfl
  intro n _
  rw [integral_finset_sum _ (fun m _ => hf n m)]
  apply sum_congr rfl
  intro m _
  exact integral_const_mul _ _

lemma diag (hR : 0 ≤ R) (k : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    ‖corr R k a n n‖ = 2*R*‖a n‖^2 := by
  unfold corr
  rw [← intervalIntegral.integral_of_le (neg_le_self hR)]
  simp [wave,intervalIntegral.integral_const,norm_smul]
  rw [abs_of_nonneg (by positivity)]
  ring

lemma swap (R k : ℝ) (a : ℕ → ℂ) (n m : ℕ) :
    ‖corr R k a n m‖ = ‖corr R k a m n‖ := by
  have he : corr R k a n m = conj (corr R k a m n) := by
    simp only [corr,map_mul,starRingEnd_self_apply]
    erw [← integral_conj]
    simp only [← wave_neg,neg_sub]
    rw [mul_comm (conj (a m))]
    rfl
  rw [he]; simp

lemma pair_estimate (hR : 0 ≤ R) (hk : 1 ≤ |k|) (hm : 1 ≤ m) (hmn : m < n)
    (ha : ‖a m‖ ≤ B/m) (hb : ‖a n‖ ≤ B/n) :
    ‖corr R k a m n‖ ≤ 2*B^2 * (m:ℝ)⁻¹ * ((n-m:ℕ):ℝ)⁻¹ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (m:ℝ) < n := by exact_mod_cast hmn
  have hn := hm'.trans hn'
  have hl := log_lt_log hm' hn'
  have he : (n-m:ℝ)/n ≤ |k*log m - k*log n| := by
    rw [← mul_sub,abs_mul,abs_of_neg (sub_neg.mpr hl),neg_sub]
    refine le_trans ?_ (le_mul_of_one_le_left (sub_nonneg.mpr hl.le) hk)
    have h := log_le_sub_one_of_pos (div_pos hm' hn)
    rw [log_div hm'.ne' hn.ne'] at h
    rw [sub_div,div_self hn.ne']
    linarith
  have ht := div_pos (sub_pos.mpr hn') hn
  have hB : 0 ≤ B := by simpa using (le_div_iff₀ hm').mp ((norm_nonneg _).trans ha)
  unfold corr
  rw [norm_mul,norm_mul,RCLike.norm_conj,Nat.cast_sub hmn.le]
  refine (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) (by positivity))
    ((wave_bound hR (abs_pos.mp (ht.trans_le he))).trans
      (div_le_div_of_nonneg_left (by norm_num) ht he)) (norm_nonneg _) (by positivity)).trans_eq ?_
  have hx := sub_pos.mpr hn'
  field_simp

def upper (R k : ℝ) (a : ℕ → ℂ) (m n : ℕ) :=
  if m < n then ‖corr R k a m n‖ else 0

lemma upper_bound (hR : 0 ≤ R) (hk : 1 ≤ |k|) (hs : S ⊆ Icc 1 N)
    (ha : ∀ n ∈ S, ‖a n‖ ≤ B/n) :
    ∑ m ∈ S, ∑ n ∈ S, upper R k a m n ≤ 2*B^2 * (1+log N)^2 := by
  have hh : ∑ n ∈ Icc 1 N, (n:ℝ)⁻¹ ≤ 1 + log N := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log N
  have h (m : ℕ) : ∑ n ∈ S with m < n, ((n-m:ℕ):ℝ)⁻¹ ≤ 1+log N := by
    let D := S.filter (m < ·)
    have hinj : Set.InjOn (fun n : ℕ => n-m) D := by
      intro n hn l hl he
      have := (mem_filter.mp hn).2
      have := (mem_filter.mp hl).2
      dsimp at he
      omega
    have hsub : D.image (fun n => n-m) ⊆ Icc 1 N := by
      intro p hp
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
      obtain ⟨hn,hmn⟩ := mem_filter.mp hn
      have := (mem_Icc.mp (hs hn)).2
      exact mem_Icc.mpr (by omega)
    have he := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n:ℝ)⁻¹) hsub
      (by intros; positivity)
    rw [sum_image hinj] at he
    exact he.trans hh
  have h' := (sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n:ℝ)⁻¹)
    hs (by intros; positivity)).trans hh
  have hp : 0 ≤ 1+log N := le_trans (by positivity) h'
  rw [sq (1+log N),← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2*B^2)) hp)
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro m hm
  unfold upper
  rw [← sum_filter]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h m) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  exact pair_estimate hR hk (mem_Icc.mp (hs hm)).1 (mem_filter.mp hn).2
    (ha m hm) (ha n (mem_filter.mp hn).1)

theorem mean_square (hR : 0 ≤ R) (hk : 1 ≤ |k|) (hs : S ⊆ Icc 1 N)
    (ha : ∀ n ∈ S, ‖a n‖ ≤ B/n) :
    (∫ t in Set.Ioc (-R) R, ‖series S a k t‖^2) ≤
      2*R * (∑ n ∈ S, ‖a n‖^2) + 4*B^2 * (1+log N)^2 := by
  have he (m n : ℕ) : ‖corr R k a m n‖ =
      (if n = m then 2*R*‖a m‖^2 else 0) + upper R k a m n + upper R k a n m := by
    rcases lt_trichotomy m n with h|h|h
    · simp [upper,h,h.ne',h.not_gt]
    · simp [h,upper,diag hR]
    · simp [upper,h,h.ne,h.not_gt,swap R k a m n]
  have hh := upper_bound hR hk hs ha
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,expansion]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun m _ => norm_sum_le S (corr R k a m))).trans ?_)
  simp_rw [he,sum_add_distrib,sum_ite_eq']
  rw [show (∑ m ∈ S, if m ∈ S then 2*R*‖a m‖^2 else 0) =
      2*R*(∑ m ∈ S, ‖a m‖^2) by rw [mul_sum]; exact sum_congr rfl fun m hm => if_pos hm,
    sum_comm (f := fun m n => upper R k a n m)]
  linarith

#print axioms mean_square

end Maass.Dirichlet
