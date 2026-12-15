import Maass.CompletedStrip

/-!
# Removing the zeros in a disk

The entire quotient extends explicitly at every removed zero. The product
records the analytic multiplicities used in the contour integral.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology Metric
namespace Maass.Kuz
namespace Growth

variable {L : ℂ → ℂ} {a : ℂ}

lemma finite_disk (h : Differentiable ℂ L) (ha : L a ≠ 0) :
    ∃ s : Finset ℂ, ∀ z, z ∈ s ↔ z ∈ closedBall a 10 ∧ L z = 0 := by
  classical
  let B := closedBall a 10
  have hc : IsCompact B := isCompact_closedBall ..
  have ha' : a ∈ B := mem_closedBall_self (by norm_num)
  have hf : AnalyticOnNhd ℂ L B := fun z _ => h.analyticAt z
  have hs : (B ∩ L ⁻¹' {0}).Finite := by
    refine IsCompact.finite ?_ ?_
    · exact hc.of_isClosed_subset
        (hf.continuousOn.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton)
        inter_subset_left
    · rw [inter_comm]
      exact isDiscrete_of_codiscreteWithin
        (hf.preimage_zero_mem_codiscreteWithin ha ha'
          ⟨⟨a,ha'⟩,(convex_closedBall a 10).isPreconnected⟩)
  exact ⟨hs.toFinset,fun z => hs.mem_toFinset⟩

lemma finite_order (h : Differentiable ℂ L) (ha : L a ≠ 0) (z : ℂ) :
    analyticOrderAt L z ≠ ⊤ := by
  intro ht
  have hf : AnalyticOnNhd ℂ L univ := fun w _ => h.analyticAt w
  have he := hf.eqOn_of_preconnected_of_eventuallyEq
    (g:=fun _ => (0:ℂ)) analyticOnNhd_const isPreconnected_univ (mem_univ z)
    (analyticOrderAt_eq_top.mp ht)
  exact ha (he (mem_univ a))

def factors (L : ℂ → ℂ) (s : Finset ℂ) (z : ℂ) :=
  ∏ w ∈ s, (z-w)^analyticOrderNatAt L w

lemma factors_ne (s : Finset ℂ) {z : ℂ} (hz : z ∉ s) : factors L s z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hw =>
    pow_ne_zero _ (sub_ne_zero.mpr fun e => hz (e.symm ▸ hw))

lemma factors_diff (L : ℂ → ℂ) (s : Finset ℂ) : Differentiable ℂ (factors L s) := by
  unfold factors
  fun_prop




lemma remove_factors (h : Differentiable ℂ L) (ha : L a ≠ 0) (s : Finset ℂ) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ L = (fun z => factors L s z * Q z) ∧
      ∀ z ∈ s, Q z ≠ 0 := by
  classical
  choose H hd hn he using
    fun z => (h.analyticAt z).analyticOrderAt_ne_top.mp (finite_order h ha z)
  let Q := fun z => if z ∈ s then H z z / factors L (s.erase z) z else L z / factors L s z
  have decomp (z : ℂ) (hz : z ∈ s) (w : ℂ) :
      factors L s w = (w-z)^analyticOrderNatAt L z * factors L (s.erase z) w :=
    (Finset.mul_prod_erase s (fun r => (w-r)^analyticOrderNatAt L r) hz).symm
  have avoid (z : ℂ) (t : Finset ℂ) (hz : z ∉ t) : ∀ᶠ w in 𝓝 z, w ∉ t :=
    (t.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)
  refine ⟨Q,?_,?_,?_⟩
  · intro z
    by_cases hz : z ∈ s
    · refine ((hd z).differentiableAt.div (factors_diff L (s.erase z) z)
        (factors_ne _ (Finset.notMem_erase z s))).congr_of_eventuallyEq ?_
      filter_upwards [avoid z (s.erase z) (Finset.notMem_erase z s), he z] with w hw hw'
      by_cases e : w = z
      · subst w; simp [Q,hz]
      have hw0 : w ∉ s := fun hw1 => hw (Finset.mem_erase.mpr ⟨e,hw1⟩)
      simp only [Q,if_neg hw0,hw',smul_eq_mul,decomp z hz,Pi.div_apply]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr e))
    · refine ((h z).div (factors_diff L s z) (factors_ne s hz)).congr_of_eventuallyEq ?_
      filter_upwards [avoid z s hz] with w hw
      simp [Q,hw]
  · funext z
    by_cases hz : z ∈ s
    · rw [show Q z = _ from if_pos hz, decomp z hz, mul_assoc, mul_div_cancel₀ _
        (factors_ne _ (Finset.notMem_erase z s))]
      exact (he z).self_of_nhds
    · rw [show Q z = _ from if_neg hz, mul_div_cancel₀ _ (factors_ne s hz)]
  · intro z hz
    rw [show Q z = _ from if_pos hz]
    exact div_ne_zero (hn z) (factors_ne _ (Finset.notMem_erase z s))



lemma log_factors (s : Finset ℂ) {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q)
    (hf : L = fun z => factors L s z * Q z) {z : ℂ} (hz : z ∉ s) (hq : Q z ≠ 0) :
    logDeriv L z = (∑ w ∈ s, (analyticOrderNatAt L w : ℂ) / (z-w)) + logDeriv Q z := by
  have h1 : logDeriv L z = logDeriv (factors L s) z + logDeriv Q z := by
    exact (congrArg (fun f => logDeriv f z) hf).trans
      (logDeriv_mul z (factors_ne s hz) hq (factors_diff L s z) (hQ z))
  rw [h1,add_left_inj]
  unfold factors
  rw [logDeriv_prod (x:=z) (s:=s) (f:=fun w u => (u-w)^analyticOrderNatAt L w)
    (fun w hw => pow_ne_zero _ (sub_ne_zero.mpr fun e => hz (e.symm ▸ hw)))
    (fun _ _ => by fun_prop)]
  apply Finset.sum_congr rfl
  intro w _
  rw [show (fun u : ℂ => (u-w)^analyticOrderNatAt L w) =
    (fun x : ℂ => x^analyticOrderNatAt L w) ∘ (fun u => u-w) from rfl,
    logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
  simp

def count (L : ℂ → ℂ) (s : Finset ℂ) : ℕ := ∑ w ∈ s, analyticOrderNatAt L w

lemma factors_bounds (L : ℂ → ℂ) (s : Finset ℂ) (hs : ∀ w ∈ s, w ∈ closedBall a 10) :
    ‖factors L s a‖ ≤ 10 ^ count L s ∧
    ∀ z ∈ sphere a 30, 20 ^ count L s ≤ ‖factors L s z‖ := by
  constructor
  · rw [factors,norm_prod,count,← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun w hw => ?_
    rw [norm_pow, ← dist_eq_norm,dist_comm]
    exact pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp (hs w hw)) _
  · intro z hz
    rw [factors,norm_prod,count,← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (by intros; positivity) fun w hw => ?_
    rw [norm_pow, ← dist_eq_norm]
    apply pow_le_pow_left₀ (by norm_num)
    linarith [mem_sphere.mp hz,mem_closedBall.mp (hs w hw),dist_triangle z w a]

#print axioms remove_factors
#print axioms log_factors



/-- The same maximum modulus argument gives a local zero count and a bound
on the zero-free factor in terms of its own central value. -/
lemma local_bound (h : Differentiable ℂ L) (ha : L a ≠ 0) {V : ℝ}
    (hu : ∀ z ∈ closedBall a 30, ‖L z‖ ≤ ‖L a‖ * exp V)
    {s : Finset ℂ} (hs : ∀ z, z ∈ s ↔ z ∈ closedBall a 10 ∧ L z = 0) :
    (count L s : ℝ) * log 2 ≤ V ∧
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ L = (fun z => factors L s z * Q z) ∧
      (∀ z ∈ closedBall a 10, Q z ≠ 0) ∧
      ∀ z ∈ closedBall a 30, ‖Q z‖ ≤ ‖Q a‖ * exp V := by
  obtain ⟨Q,hd,hf,hn⟩ := remove_factors h ha s
  have hn' (z : ℂ) (hz : z ∈ closedBall a 10) : Q z ≠ 0 := by
    intro he
    have e : L z = 0 := by simpa only [he,mul_zero] using congrFun hf z
    exact hn z ((hs z).mpr ⟨hz,e⟩) he
  obtain ⟨hb,hb'⟩ := factors_bounds L s (a:=a) fun z hz => ((hs z).mp hz).1
  have he (z : ℂ) : ‖L z‖ = ‖factors L s z‖ * ‖Q z‖ :=
    (congrArg norm (congrFun hf z)).trans (norm_mul ..)
  have hq (z : ℂ) (hz : z ∈ closedBall a 30) :
      2 ^ count L s * ‖Q z‖ ≤ ‖Q a‖ * exp V := by
    have hfront (w : ℂ) (hw : w ∈ frontier (ball a 30)) :
        ‖Q w‖ ≤ ‖L a‖ * exp V / 20^count L s := by
      rw [frontier_ball a (by norm_num : (30:ℝ) ≠ 0)] at hw
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right (hb' w hw) (norm_nonneg _)).trans
        ((he w).symm.le.trans (hu w (sphere_subset_closedBall hw)))
    have hh := Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x:=a) (r:=30)) hd.diffContOnCl hfront
      (show z ∈ closure (ball a 30) by rwa [closure_ball _ (by norm_num)])
    rw [le_div_iff₀ (by positivity), mul_comm, he a] at hh
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 10 ^ count L s)
    rw [← mul_assoc,← mul_pow,show (10:ℝ)*2=20 by norm_num,← mul_assoc]
    exact hh.trans (by gcongr)
  have hc := hq a (mem_closedBall_self (by norm_num))
  rw [mul_comm ‖Q a‖] at hc
  have hne := norm_pos_iff.mpr (hn' a (mem_closedBall_self (by norm_num)))
  have h2 := le_of_mul_le_mul_right hc hne
  refine ⟨?_,Q,hd,hf,hn',fun z hz => ?_⟩
  · rwa [← Real.exp_le_exp,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  · exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans (hq z hz)

#print axioms local_bound

end Growth

end Maass.Kuz
