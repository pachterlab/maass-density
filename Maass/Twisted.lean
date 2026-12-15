import Maass.Mobius

/-!
# Short and long frequencies

Estimate the prime polynomial on a finite interval, including its pairing
with the reciprocal zeta weight. The estimates only use the coefficient
bounds and hold for arbitrary subsets of the indicated integers.
-/

noncomputable section
set_option autoImplicit false
open Real Filter Topology Finset MeasureTheory
open scoped ComplexConjugate
namespace Maass.Dirichlet
variable {N : ℕ} {S : Finset ℕ} {a : ℕ → ℂ} {A B Q k : ℝ}

def box (N : ℕ) := Set.Ioc (-reach N) (reach N)

lemma in_box {t : ℝ} (ht : t ∈ box N) : |t| ≤ reach N := abs_le.mpr ⟨ht.1.le,ht.2⟩

lemma on_box {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) :
    IntegrableOn f (box N) := hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

lemma box_const (hn : 1 ≤ N) (a : ℝ) : (∫ _ in box N, a) = 2*reach N*a := by
  rw [box,← intervalIntegral.integral_of_le (neg_le_self (reach_pos hn).le),
    intervalIntegral.integral_const,smul_eq_mul]
  ring

structure Small (S : Finset ℕ) (a : ℕ → ℂ) (N : ℕ) (A Q : ℝ) : Prop where
  subset : S ⊆ Icc 1 (N^4)
  scale : (N:ℝ) ≤ Q^2
  total : ∀ p ∈ S, ‖a p‖ ≤ A*Q/p
  square : ∀ p ∈ S, ‖a p‖^2 ≤ A^2/p

lemma size4 (_hn : 1 ≤ N) : 1+log ↑(N^4) ≤ 4*size N := by
  rw [Nat.cast_pow,log_pow]
  push_cast
  unfold size
  linarith

lemma harmonic (hn : 1 ≤ N) (hs : S ⊆ Icc 1 (N^4)) :
    ∑ n ∈ S, (n:ℝ)⁻¹ ≤ 4*size N := by
  have h := harmonic_le_one_add_log (N^4)
  rw [harmonic_eq_sum_Icc] at h
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  exact (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans (h.trans (size4 hn))

lemma Small.sum_bound (h : Small S a N A Q) (hn : 1 ≤ N) (ha : 0 ≤ A) (hq : 0 ≤ Q) :
    ∑ n ∈ S, ‖a n‖ ≤ A*Q*(4*size N) := by
  refine (sum_le_sum h.total).trans ?_
  simp_rw [div_eq_mul_inv,← mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic hn h.subset) (by positivity)

lemma Small.mean (h : Small S a N A Q) (hn : 1 ≤ N) (hk : 1 ≤ |k|) :
    (∫ t in box N, ‖series S a k t‖^2) ≤ 72*A^2*Q^2*(size N)^3 := by
  have hs := size_ge hn
  have hh : ∑ n ∈ S, ‖a n‖^2 ≤ A^2*(4*size N) := by
    refine (sum_le_sum h.square).trans ?_
    simp_rw [div_eq_mul_inv,← mul_sum]
    exact mul_le_mul_of_nonneg_left (harmonic hn h.subset) (by positivity)
  have he : 0 ≤ 1+log ↑(N^4:ℕ) := by
    have : (1:ℝ) ≤ ↑(N^4:ℕ) := by exact_mod_cast one_le_pow₀ hn
    linarith [log_nonneg this]
  refine (mean_square (reach_pos hn).le hk h.subset h.total).trans ?_
  unfold reach
  calc
    _ ≤ 2*(Q^2*(size N)^2) * (A^2*(4*size N)) +
        4*(A*Q)^2*(4*size N)^2 := by have := h.scale; gcongr; exact size4 hn
    _ ≤ 2*(Q^2*(size N)^2) * (A^2*(4*size N)) +
        4*(A*Q)^2*(4*size N)^2*size N := by
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hs)
    _ = _ := by ring

/-- A scaled form of Young's inequality for the two mean squares. -/
lemma pairing {f : ℝ → ℂ} {g : ℝ → ℝ} {P C D : ℝ}
    (hn : 1 ≤ N) (hk : 1 ≤ |k|) (h : Small S a N A Q) (hq : 0 < Q) (hp : 0 < P)
    (hc : 0 ≤ C) (hg : Continuous g)
    (hG : (∫ t in box N, (g t)^2) ≤ D*P^2*(size N)^3)
    (hf : ∀ t ∈ box N, ‖f t‖ ≤ C*g t) :
    ‖∫ t in box N, f t * series S a k t‖ ≤ C * (D+72*A^2) * P*Q*(size N)^3 := by
  have hi := on_box (N := N) (hg.pow 2)
  have hj := on_box (N := N) ((series_cont S a k).norm.pow 2)
  let u := fun t => (Q/P)*(g t)^2
  let v := fun t => (P/Q)*‖series S a k t‖^2
  have hu : IntegrableOn u (box N) := hi.const_mul _
  have hv : IntegrableOn v (box N) := hj.const_mul _
  have hb (t : ℝ) (ht : t ∈ box N) :
      ‖f t * series S a k t‖ ≤ C * (u t + v t) := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (hf t ht) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    unfold u v
    field_simp
    nlinarith [sq_nonneg (Q*g t - P*‖series S a k t‖),sq_nonneg (Q*g t + P*‖series S a k t‖)]
  refine (norm_integral_le_of_norm_le ((hu.add hv).const_mul C)
    (ae_restrict_of_forall_mem measurableSet_Ioc hb)).trans ?_
  erw [integral_const_mul,integral_add hu hv]
  unfold u v
  erw [integral_const_mul,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hG
    (by positivity : 0 ≤ Q/P)) (mul_le_mul_of_nonneg_left (h.mean hn hk)
    (by positivity : 0 ≤ P/Q))) hc).trans_eq ?_
  field_simp

#print axioms pairing

structure Smooth (w : ℝ → ℂ) (N : ℕ) (B : ℝ) : Prop where
  cont : Continuous w
  bound : ∀ t, ‖w t‖ ≤ B
  slope : ∃ g : ℝ → ℂ, Continuous g ∧ (∀ t, HasDerivAt w (g t) t) ∧ ∀ t, ‖g t‖ ≤ B/N

variable {w : ℝ → ℂ}

lemma Smooth.osc (hw : Smooth w N B) (hn : 1 ≤ N) (hb : 0 ≤ B)
    {u : ℝ} (hu : log 4 ≤ |u|) :
    ‖∫ t in box N, w t * wave u t‖ ≤ (4*B/log 4) * (size N)^2 := by
  have hl := log_pos (by norm_num : (1:ℝ) < 4)
  have hx := hl.trans_le hu
  have he : (u:ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (abs_pos.mp hx)) Complex.I_ne_zero
  let v := fun t => wave u t / (↑u * Complex.I)
  have hv : Continuous v := (wave_cont _).div_const _
  have hd (t : ℝ) : HasDerivAt v (wave u t) t := by
    simpa [v,he] using (wave_deriv u t).div_const (↑u * Complex.I)
  have hnorm (t : ℝ) : ‖v t‖ ≤ 1/log 4 := by
    simp only [v,norm_div,wave_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_I,mul_one]
    exact one_div_le_one_div_of_le hl hu
  obtain ⟨g,hg,hg',hbound⟩ := hw.slope
  have h1 (t : ℝ) : ‖w t * v t‖ ≤ B*(1/log 4) := by
    rw [norm_mul]
    exact mul_le_mul (hw.bound t) (hnorm t) (norm_nonneg _) hb
  have h2 : ‖∫ t in box N, g t * v t‖ ≤ 2*reach N*(B/N*(1/log 4)) := by
    rw [← box_const hn]
    apply norm_integral_le_of_norm_le (on_box continuous_const)
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul (hbound t) (hnorm t) (norm_nonneg _) (by positivity)
  have hs := size_ge hn
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  erw [box,← intervalIntegral.integral_of_le (neg_le_self (reach_pos hn).le),
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hw.cont.continuousOn hv.continuousOn (fun t _ => hg' t) (fun t _ => hd t)
      (hg.intervalIntegrable _ _) ((wave_cont u).intervalIntegrable _ _),
    intervalIntegral.integral_of_le (neg_le_self (reach_pos hn).le)]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (h1 _) (h1 _))) h2).trans ?_)
  unfold reach
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hs (n := 2)) hb]

lemma integrate_series {f : ℝ → ℂ} {u D : ℝ} (hc : Continuous f)
    (h : ∀ n ∈ S, ‖∫ t in box N, f t * wave (u + k*log n) t‖ ≤ D) :
    ‖∫ t in box N, (f t * series S a k t) * wave u t‖ ≤ (∑ n ∈ S, ‖a n‖) * D := by
  have he (t : ℝ) : (f t * series S a k t) * wave u t =
      ∑ n ∈ S, a n * (f t * wave (u+k*log n) t) := by
    rw [series,mul_sum,sum_mul]
    exact sum_congr rfl fun n _ => by rw [wave_add]; ring
  simp_rw [he]
  erw [integral_finset_sum S (fun n _ => on_box (N := N)
    (f := fun t => a n * (f t * wave (u + k*log n) t)) (continuous_const.mul (hc.mul (wave_cont (u + k*log n))))),sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun n hn => ?_))
  erw [integral_const_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (h n hn) (norm_nonneg _)

lemma harmonic_mu (N : ℕ) :
    (∑ n ∈ Icc 1 N, ‖mu n / (n:ℂ)‖) ≤ size N := by
  have h := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  refine le_trans ?_ h
  apply sum_le_sum
  intro n _
  rw [norm_div,Complex.norm_natCast,← one_div]
  exact div_le_div_of_nonneg_right (mu_bound _) (by positivity)

def approx (w : ℝ → ℂ) (N : ℕ) (t : ℝ) := w t * ↑(‖moll N t‖^2)

lemma approx_cont (hw : Continuous w) (N : ℕ) : Continuous (approx w N) :=
  hw.mul (Complex.continuous_ofReal.comp ((series_cont _ _ _).norm.pow 2))

lemma approx_eq (w : ℝ → ℂ) (N : ℕ) (t : ℝ) :
    approx w N t = w t * moll N t *
      series (Icc 1 N) (fun n => conj (mu n / (n:ℂ))) 2 t := by
  have he : conj (moll N t) =
      series (Icc 1 N) (fun n => conj (mu n / (n:ℂ))) 2 t := by
    rw [moll,series,map_sum,series]
    exact sum_congr rfl fun n _ => by rw [map_mul,← wave_neg,neg_mul,neg_neg]
  rw [approx,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← he,mul_assoc]

lemma frequency_gap {m n p : ℕ} (hm : m ∈ Icc 1 N) (hn : n ∈ Icc 1 N)
    (hp : 4*N^2 < p) (hk : 1 ≤ |k|) :
    log 4 ≤ |k*log p + 2*log n + -2*log m| := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hm).1.trans (mem_Icc.mp hm).2
  have h₁ (i : ℕ) (hi : i ∈ Icc 1 N) : 0 ≤ log i ∧ log i ≤ log N := by
    have h : (1:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    exact ⟨log_nonneg h,log_le_log (by positivity) (by exact_mod_cast (mem_Icc.mp hi).2)⟩
  have h₂ := log_le_log (show 0 < 4*(N:ℝ)^2 by positivity)
    (show 4*(N:ℝ)^2 ≤ p by exact_mod_cast hp.le)
  rw [log_mul (by norm_num) (by positivity),log_pow] at h₂
  push_cast at h₂
  have h₃ : 0 ≤ log p := log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have h₄ := le_mul_of_one_le_left h₃ hk
  rw [← abs_of_nonneg h₃,← abs_mul] at h₄
  rw [abs_of_nonneg h₃] at h₄
  rcases le_abs.mp h₄ with h|h
  · exact le_trans (by linarith [(h₁ _ hn).1,(h₁ _ hm).2]) (le_abs_self _)
  · exact le_trans (by linarith [(h₁ _ hm).1,(h₁ _ hn).2]) (neg_le_abs _)

lemma high_single (hn : 1 ≤ N) (hk : 1 ≤ |k|) (hw : Smooth w N B) (hb : 0 ≤ B)
    {p : ℕ} (hp : 4*N^2 < p) :
    ‖∫ t in box N, approx w N t * wave (k*log p) t‖ ≤ (4*B/log 4)*(size N)^4 := by
  have hl := log_pos (by norm_num : (1:ℝ) < 4)
  have hs := size_ge hn
  have h₁ (n : ℕ) (hn' : n ∈ Icc 1 N) :
      ‖∫ t in box N, (w t * moll N t) * wave (k*log p+2*log n) t‖ ≤
        size N * ((4*B/log 4)*(size N)^2) := by
    refine (integrate_series (a := fun m => mu m / m) (k := -2) (S := Icc 1 N) hw.cont
      (fun m hm => hw.osc hn hb (frequency_gap hm hn' hp hk))).trans ?_
    exact mul_le_mul_of_nonneg_right (harmonic_mu N) (by positivity)
  simp_rw [approx_eq]
  have hc : Continuous (fun t => w t * moll N t) := hw.cont.mul (series_cont _ _ _)
  refine (integrate_series (a := fun n => conj (mu n / (n:ℂ))) (k := 2)
    (u := k*log p) hc h₁).trans ?_
  simp only [RCLike.norm_conj]
  refine (mul_le_mul_of_nonneg_right (harmonic_mu N) (by positivity :
    0 ≤ size N * ((4*B/log 4)*(size N)^2))).trans_eq ?_
  ring

lemma high_mean (hn : 1 ≤ N) (hk : 1 ≤ |k|) (hw : Smooth w N B) (hb : 0 ≤ B)
    (h : Small S a N A Q) (ha : 0 ≤ A) (hq : 0 ≤ Q)
    (hp : ∀ p ∈ S, 4*N^2 < p) :
    ‖∫ t in box N, approx w N t * series S a k t‖ ≤ (16*A*B/log 4)*Q*(size N)^5 := by
  have hl := log_pos (by norm_num : (1:ℝ) < 4)
  have hs := size_ge hn
  have he := integrate_series (a := a) (k := k) (u := 0) (S := S) (N := N)
    (D := 4*B/log 4 * (size N)^4) (approx_cont hw.cont N)
    (fun n hn' => by rw [zero_add]; exact high_single hn hk hw hb (hp n hn'))
  have hz (t : ℝ) : wave 0 t = 1 := by simp [wave]
  simp only [hz,mul_one] at he
  exact he.trans ((mul_le_mul_of_nonneg_right (h.sum_bound hn ha hq) (by positivity :
    0 ≤ 4*B/log 4 * (size N)^4)).trans_eq (by ring))

lemma low_mean (hn : 1 ≤ N) (hk : 1 ≤ |k|) (hw : Smooth w N B) (hb : 0 ≤ B)
    (h : Small S a N A (2*N)) :
    ‖∫ t in box N, approx w N t * series S a k t‖ ≤
      2*B*(2+72*A^2)*((N:ℝ)^(3/2:ℝ))*(size N)^5 := by
  have hs := size_ge hn
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have hg : (∫ _ in box N, (1:ℝ)^2) ≤ 2*(√N)^2*(size N)^3 := by
    rw [box_const hn,sq_sqrt (by positivity),one_pow,mul_one,reach,← mul_assoc]
    gcongr
    norm_num
  have hf (t : ℝ) (_ : t ∈ box N) : ‖approx w N t‖ ≤ (B*size N^2)*1 := by
    simp only [approx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖moll N t‖),
      mul_one]
    exact mul_le_mul (hw.bound _) (pow_le_pow_left₀ (norm_nonneg _) (moll_bound N t) 2)
      (sq_nonneg _) hb
  refine (pairing hn hk h (by positivity) (by positivity : 0 < √N)
    (by positivity : 0 ≤ B*size N^2) continuous_const hg hf).trans_eq ?_
  rw [show (3/2:ℝ) = 1/2+1 by norm_num,rpow_add hp,rpow_one,← sqrt_eq_rpow]
  ring

variable {d ε : ℝ}

lemma small_of_sqrt (_hn : 1 ≤ N) (ha : 0 ≤ A) (hq : 0 ≤ Q)
    (hQ : (N:ℝ) ≤ Q^2) (hs : S ⊆ Icc 1 (N^4))
    (h : ∀ n ∈ S, ‖a n‖ ≤ A/√n) (hx : ∀ n ∈ S, (n:ℝ) ≤ Q^2) :
    Small S a N A Q := by
  refine ⟨hs,hQ,?_,?_⟩
  · intro n hmem
    have hp : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp (hs hmem)).1
    have hh := sqrt_le_iff.mpr ⟨hq,hx n hmem⟩
    refine (h n hmem).trans ?_
    rw [div_le_div_iff₀ (by positivity) hp]
    calc
      _ = A*√n*√n := by rw [mul_assoc,mul_self_sqrt hp.le]
      _ ≤ _ := by gcongr
  · intro n hmem
    refine (pow_le_pow_left₀ (norm_nonneg _) (h n hmem) 2).trans_eq ?_
    rw [div_pow,sq_sqrt (by positivity)]

def mainC (A B : ℝ) := 2*B*(2+72*A^2) + 16*A*B/log 4

lemma approx_mean (hn : 1 ≤ N) (hk : 1 ≤ |k|) (hw : Smooth w N B) (hb : 0 ≤ B)
    (ha : 0 ≤ A) (hd : 3/2 ≤ d) (hs : S ⊆ Icc 1 (N^4))
    (h : ∀ n ∈ S, ‖a n‖ ≤ A/√n) (hx : ∀ n ∈ S, (n:ℝ) ≤ ((N:ℝ)^d)^2) :
    ‖∫ t in box N, approx w N t * series S a k t‖ ≤ mainC A B*(N:ℝ)^d*size N^5 := by
  let L := S.filter (· ≤ 4*N^2)
  let H := S.filter (fun n => ¬ n ≤ 4*N^2)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hs' := size_ge hn
  have hl : Small L a N A (2*N) := by
    refine small_of_sqrt hn ha (by positivity) (by nlinarith)
      (Subset.trans (filter_subset _ _) hs) (fun n hn => h n (mem_filter.mp hn).1) ?_
    intro n hmem
    rw [mul_pow]
    norm_num
    exact_mod_cast (mem_filter.mp hmem).2
  have hh : Small H a N A ((N:ℝ)^d) := by
    have he := self_le_rpow_of_one_le hN (show 1 ≤ d by linarith)
    refine small_of_sqrt hn ha (by positivity) (by nlinarith)
      (Subset.trans (filter_subset _ _) hs) (fun n hn => h n (mem_filter.mp hn).1)
      (fun n hn => hx n (mem_filter.mp hn).1)
  have he (t : ℝ) : series S a k t = series L a k t + series H a k t :=
    (sum_filter_add_sum_filter_not S (fun n => n ≤ 4*N^2) _).symm
  have hi (D : Finset ℕ) := on_box (N := N) (f := fun t => approx w N t * series D a k t)
    ((approx_cont hw.cont N).mul (series_cont _ _ _))
  simp_rw [he,mul_add]
  rw [integral_add (hi L) (hi H)]
  refine (norm_add_le _ _).trans ((add_le_add (low_mean hn hk hw hb hl)
    (high_mean hn hk hw hb hh ha (by positivity) (fun _ hp =>
      lt_of_not_ge (mem_filter.mp hp).2))).trans ?_)
  unfold mainC
  rw [add_mul,add_mul]
  exact add_le_add (by gcongr) le_rfl

#print axioms high_mean
#print axioms approx_mean

/-- A bound uniform over the coefficient arrays and the slowly varying
weights. No zero count or explicit formula enters this estimate. -/
theorem twisted_mean (ha : 0 < A) (hb : 0 < B) (hd : 3/2 ≤ d) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ S : Finset ℕ, S ⊆ Icc 1 (N^4) →
      ∀ a : ℕ → ℂ, (∀ n ∈ S, ‖a n‖ ≤ A/√n) → (∀ n ∈ S, (n:ℝ) ≤ ((N:ℝ)^d)^2) →
      ∀ k : ℝ, 1 ≤ |k| → ∀ w : ℝ → ℂ, Smooth w N B → (∀ t, ‖w t‖ ≤ B*|t|/N) →
      ∀ W : ℝ → ℂ, (∀ t, W t = w t * ↑(‖inv t‖^2)) →
        IntegrableOn (fun t => W t * series S a k t) (box N) →
        ‖∫ t in box N, W t * series S a k t‖ ≤ C*(N:ℝ)^(d+ε)*size N^24 := by
  obtain ⟨D,hD,hg⟩ := gap_mean hε
  obtain ⟨E,hE,he⟩ := approx_bound hb
  have hl := log_pos (by norm_num : (1:ℝ) < 4)
  have hc : 0 < mainC A B := by unfold mainC; positivity
  refine ⟨E*(D+72*A^2)+mainC A B,by positivity,?_⟩
  intro N hn S hs a h hx k hk w hw hw' W hW hi
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hN
  have hl' := size_ge hn
  have hQ := self_le_rpow_of_one_le hN (show 1 ≤ d by linarith)
  have hS := small_of_sqrt hn ha.le (by positivity) (by nlinarith) hs h hx
  have hG : (∫ t in box N, (gap N t)^2) ≤ D*((N:ℝ)^ε)^2*(size N)^3 :=
    (hg N hn).trans (by gcongr; norm_num)
  have hf (t : ℝ) (ht : t ∈ box N) :
      ‖W t - approx w N t‖ ≤ E*size N^21 * gap N t := by
    have h₁ := he N hn t (in_box ht) ‖w t‖ (by simpa using hw.bound t) (by simpa using hw' t)
    rw [hW,approx,← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real]
    simpa only [norm_mul,Real.norm_of_nonneg (norm_nonneg _)] using h₁
  have h₁ := pairing hn hk hS (by positivity) (by positivity : 0 < (N:ℝ)^ε)
    (by positivity : 0 ≤ E*size N^21) (gap_cont N) hG hf
  have h₂ := approx_mean hn hk hw hb.le ha.le hd hs h hx
  have hj := on_box (N := N) (f := fun t => approx w N t * series S a k t)
    ((approx_cont hw.cont N).mul (series_cont _ _ _))
  simp_rw [sub_mul] at h₁
  rw [integral_sub hi hj] at h₁
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [add_mul,add_mul,rpow_add hp]
  refine add_le_add (by exact le_of_eq (by ring)) ?_
  have hle := one_le_rpow hN hε.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hle) hc.le)
    (pow_le_pow_right₀ hl' (by decide)) (by positivity) (by positivity)

#print axioms twisted_mean
end Maass.Dirichlet
