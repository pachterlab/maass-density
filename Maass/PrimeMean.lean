import Maass.StripEstimate
import Maass.Twisted

/-!
# The continuous prime term without zeta zero estimates

The weight has a bounded derivative and a zero at the origin. This permits
the finite Möbius approximation and the split at 4N² with N = ⌈T⌉.
-/

noncomputable section
set_option autoImplicit false
open Real Filter Topology Finset MeasureTheory Metric
open scoped ContDiff
namespace Maass.Density

variable {h : ℂ → ℂ} {m : ℕ} {w : ℝ → ℝ} {T b : ℝ} {F : ℝ → ℂ}

lemma window_bounds (hw : WindowBound w) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, |w v| ≤ C ∧ |w v| ≤ C*|v| := by
  obtain ⟨A,ha,h⟩ := hw
  refine ⟨A,ha,fun v => ?_⟩
  have he : 1+v^2 ≤ (1+v^2)^4 := le_self_pow₀ (by nlinarith) (by decide)
  constructor
  · refine (h v).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) ha.le
  · by_cases hv : |v| ≤ 1
    · refine (h v).trans ((div_le_self (by positivity) (by nlinarith)).trans ?_)
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs v,abs_nonneg v]) ha.le
    · refine (h v).trans (le_trans ?_ (le_mul_of_one_le_right ha.le (le_of_not_ge hv)))
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) ha.le

open ShortStrip in
lemma derivative_bound (hw : PaleyWiener h m) (hm : 1 ≤ m) :
    ContDiff ℝ ∞ (window h) ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, |deriv (window h) x| ≤ C := by
  obtain ⟨f,hf,he⟩ := hw.data.vanishes hm
  have hc : ContDiff ℝ ∞ (window h) := by rw [funext he]; exact (contDiff_id.pow _).mul hf
  have hd := hc.differentiable (by simp)
  obtain ⟨A,ha,hA⟩ := B_decay hw
  obtain ⟨C,hc',hC⟩ := window_bounds (hw.data.admissible hm).decay
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.continuous_deriv (by simp)).continuousOn
  have he' := edge_pos
  refine ⟨hc,max D (A/edge+C),lt_of_lt_of_le (by positivity) (le_max_right _ _),fun x => ?_⟩
  rcases le_total |x| 1 with hx|hx
  · exact (hD x (abs_le.mp hx)).trans (le_max_left _ _)
  have hh (z : ℂ) (hz : z ∈ closedBall (point x 0) edge) : |z.im| ≤ edge := by
    simpa using (disk_coords hz).2
  have hb := disk_estimate edge_pos 1 (fun z hz => B_diff hw (hh z hz))
    (fun z hz => (le_mul_of_one_le_right (norm_nonneg _)
      (le_add_of_nonneg_right (sq_nonneg z.re))).trans (hA z (hh z hz)))
  simp [point] at hb
  have h₁ := (B_diff hw (z := x) (by simp [he'.le])).hasDerivAt.comp_ofReal
  have h₂ := ((hasDerivAt_id' x).mul (hd x).hasDerivAt).ofReal_comp
  simp only [B_real hw] at h₁
  have heq := h₁.unique h₂
  rw [heq,Complex.norm_real,Real.norm_eq_abs,one_mul] at hb
  refine le_trans ?_ (le_max_right _ _)
  have h₃ : |x*deriv (window h) x| ≤ A/edge+C := by
    simpa using (abs_sub (window h x+x*deriv (window h) x) (window h x)).trans
      (add_le_add hb (hC x).1)
  rw [abs_mul] at h₃
  exact (le_mul_of_one_le_left (abs_nonneg _) hx).trans h₃

open Maass.Dirichlet

def smoothWeight (w : ℝ → ℝ) (T t : ℝ) : ℂ := ↑(w (t/T)/π)

lemma smooth_scaled (hw : PaleyWiener h m) (hm : 1 ≤ m) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 1 ≤ T →
      Smooth (smoothWeight (window h) T) ⌈T⌉₊ B ∧
        ∀ t, ‖smoothWeight (window h) T t‖ ≤ B*|t|/⌈T⌉₊ := by
  obtain ⟨hc,C,hc',hC⟩ := derivative_bound hw hm
  obtain ⟨D,hd,hD⟩ := window_bounds (hw.data.admissible hm).decay
  let B := 2*(C+D)/π
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B,hb,fun T ht => ?_⟩
  have hp := zero_lt_one.trans_le ht
  have hn := Nat.le_ceil T
  have hn' : (⌈T⌉₊:ℝ) ≤ 2*T := by linarith [Nat.ceil_lt_add_one hp.le]
  have hbound (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ C+D) : x/T/π ≤ B/⌈T⌉₊ := by
    have hN := hp.trans_le hn
    unfold B
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hn' hx]
  have he (t : ℝ) : ‖smoothWeight (window h) T t‖ = |window h (t/T)|/π := by
    simp [smoothWeight,abs_of_pos pi_pos]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · unfold smoothWeight
    fun_prop
  · intro t
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith [(hD (t/T)).1]) pi_pos.le
  · let g := fun t : ℝ => (↑(deriv (window h) (t/T) / T / π) : ℂ)
    have hg := hc.continuous_deriv (by simp)
    refine ⟨g,by unfold g; fun_prop,?_,?_⟩
    · intro t
      have h₁ := (hc.differentiable (by simp) (t/T)).hasDerivAt.comp t
        ((hasDerivAt_id' t).div_const T)
      simpa only [g,smoothWeight,Function.comp_def,mul_one_div] using (h₁.div_const π).ofReal_comp
    · intro t
      simp only [g,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hp,abs_of_pos pi_pos]
      exact hbound _ (by positivity) (by linarith [hC (t/T)])
  · intro t
    rw [he]
    refine (div_le_div_of_nonneg_right (hD (t/T)).2 pi_pos.le).trans ?_
    rw [abs_div,abs_of_pos hp]
    exact (le_of_eq (by ring : D*(|t|/T)/π = D/T/π*|t|)).trans
      ((mul_le_mul_of_nonneg_right (hbound D hd.le (by linarith)) (abs_nonneg t)).trans_eq
        (by ring))

lemma zeta_scaled (w : ℝ → ℝ) (T t : ℝ) :
    zetaWeight w T t = smoothWeight w T t * ↑(‖Dirichlet.inv t‖^2) := by
  rw [zetaWeight,smoothWeight,Dirichlet.inv,Dirichlet.line,norm_inv,inv_pow,
    ← Complex.ofReal_mul,div_mul_eq_div_div,div_eq_mul_inv]

lemma series_integrable {W : ℝ → ℂ} (hi : Integrable W)
    (S : Finset ℕ) (a : ℕ → ℂ) (k : ℝ) :
    Integrable (fun t => W t * series S a k t) := by
  apply hi.mul_bdd (series_cont S a k).aestronglyMeasurable (c := ∑ n ∈ S, ‖a n‖)
  filter_upwards with t
  unfold series
  exact (norm_sum_le _ _).trans (by simp)

lemma prime_series (F : ℝ → ℂ) (b T t : ℝ) :
    primePoly F b T t =
      series (primes T (2*b)) (fun p => wt F T p 1) 1 t +
      series (primes T (2*b)) (fun p => wt F T p 1) (-1) t := by
  rw [primePoly,series,series,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hp' := (prime_range hp).2.2
  rw [pow_one,tau,if_neg hp'.ne_one,if_pos hp',zero_add,← mul_add]
  congr 1
  rw [Complex.ofReal_mul,Complex.ofReal_cos,Complex.cos,wave,wave]
  push_cast
  ring_nf

variable {N : ℕ} {d : ℝ}

lemma finite_prime_data {A : ℝ} (hA : ∀ x, ‖F x‖ ≤ A) (ht : 1 < T)
    (hN : T ≤ N) (hb : 0 < b) (h2 : b < 2) (hbd : b ≤ d) :
    primes T (2*b) ⊆ Icc 1 (N^4) ∧
    (∀ n ∈ primes T (2*b), ‖wt F T n 1‖ ≤ (2*b/2*A)/√n) ∧
    (∀ n ∈ primes T (2*b), (n:ℝ) ≤ ((N:ℝ)^d)^2) := by
  have hp := zero_lt_one.trans ht
  refine ⟨fun n hn => mem_Icc.mpr ⟨(prime_range hn).1,?_⟩,fun n hn => ?_,fun n hn => ?_⟩
  · have he : (n:ℝ) ≤ (N:ℝ)^4 := by
      refine (prime_range hn).2.1.trans ?_
      rw [← rpow_natCast]
      exact (rpow_le_rpow_of_exponent_le ht.le (by push_cast; linarith :
        2*b ≤ ((4:ℕ):ℝ))).trans (rpow_le_rpow hp.le hN (by positivity))
    exact_mod_cast he
  · refine (wt_bound 1 hA ht hn).trans_eq ?_
    rw [pow_one,rpow_neg (by positivity),← sqrt_eq_rpow,div_eq_mul_inv _ (√n)]
  · refine (prime_range hn).2.1.trans ?_
    rw [← rpow_mul_natCast (by positivity)]
    exact (rpow_le_rpow_of_exponent_le ht.le (by push_cast; linarith :
      2*b ≤ d*((2:ℕ):ℝ))).trans (rpow_le_rpow hp.le hN (by push_cast; nlinarith))

lemma interval_prime_bound (hw : PaleyWiener h m) (hm : 1 ≤ m)
    (hf : BoundedTest F) (hb : 0 < b) (h2 : b < 2) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 2 ∧ ∀ T : ℝ, 1 < T →
      Integrable (zetaWeight (window h) T) →
      ‖∫ t in box ⌈T⌉₊, zetaWeight (window h) T t * primePoly F b T t‖ ≤
        C * ((⌈T⌉₊:ℝ) ^ r) * (Maass.Dirichlet.size ⌈T⌉₊)^24 := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb',hB⟩ := smooth_scaled hw hm
  let d := max (3/2) b
  let ε := (2-d)/2
  have hd : 3/2 ≤ d := le_max_left _ _
  have hbr : b ≤ d := le_max_right _ _
  have hd' : d < 2 := max_lt (by norm_num) h2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨C,hc,hC⟩ := twisted_mean (by positivity : 0 < 2*b/2*(A+1)) hb' hd he
  refine ⟨2*C,d+ε,by positivity,by linarith,by unfold ε; linarith,?_⟩
  intro T ht hi
  let S := primes T (2*b)
  let a := fun p => wt F T p 1
  have hn := Nat.le_ceil T
  have hN : 1 ≤ ⌈T⌉₊ := by exact_mod_cast (ht.le.trans hn)
  obtain ⟨hs,hw',hx⟩ := finite_prime_data (F := F) (A := A+1)
    (fun x => by linarith [hA x]) ht hn hb h2 hbr
  obtain ⟨hsm,hz⟩ := hB T ht.le
  have hu (k : ℝ) (hk : 1 ≤ |k|) := hC _ hN S hs a hw' hx k hk _ hsm hz _
    (zeta_scaled (window h) T) (series_integrable hi S a k).integrableOn
  simp_rw [prime_series,mul_add]
  rw [integral_add (series_integrable hi S a 1).integrableOn
    (series_integrable hi S a (-1)).integrableOn]
  exact (norm_add_le _ _).trans ((add_le_add (hu 1 (by norm_num))
    (hu (-1) (by norm_num))).trans_eq (by ring))

lemma tail_box (ht : 1 < T) {t : ℝ} (h : t ∉ box ⌈T⌉₊) : T*log T^2 < |t| := by
  have hp := zero_lt_one.trans ht
  have hn := Nat.le_ceil T
  have hl := log_le_log hp hn
  have he : T*log T^2 < reach ⌈T⌉₊ := by
    unfold reach Dirichlet.size
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (by linarith : log T < 1+log ⌈T⌉₊) (log_pos ht).le (by decide)) hp)
      (mul_le_mul_of_nonneg_right hn (by positivity))
  refine he.trans_le (le_of_not_gt (fun hh => h ?_))
  exact ⟨(abs_lt.mp hh).1,(abs_lt.mp hh).2.le⟩

lemma prime_tail {W : ℝ → ℂ} {A : ℝ} (ha : 0 ≤ A) (hA : ∀ x, ‖F x‖ ≤ A)
    (hb : 0 < b) (h2 : b < 2) (ht : 1 < T)
    (hw : ∀ t, T * log T ^ 2 < |t| → ‖W t‖ ≤ bump t / T^4) :
    ‖∫ t in (box ⌈T⌉₊)ᶜ, W t * primePoly F b T t‖ ≤ π*(2*b/2*A*3) := by
  have hi := bump_integrable.mul_const (2*b/2*A*3)
  have hp := zero_lt_one.trans ht
  refine le_trans ?_ (le_of_eq (show (∫ t : ℝ, bump t * (2*b/2*A*3)) =
    π*(2*b/2*A*3) by rw [integral_mul_const,bump_integral]))
  refine le_trans ?_ (setIntegral_le_integral (s := (box ⌈T⌉₊)ᶜ) hi
    (ae_of_all _ (fun t => by simp only [Pi.zero_apply,bump]; positivity)))
  apply norm_integral_le_of_norm_le hi.integrableOn
  apply ae_restrict_of_forall_mem (measurableSet_Ioc.compl)
  intro t ht'
  rw [norm_mul]
  exact (mul_le_mul (hw t (tail_box ht ht')) (poly_bound ha hA ht hb h2 t)
    (norm_nonneg _) (by unfold bump; positivity)).trans_eq (by field_simp)

lemma ceiling_growth {r : ℝ} (hr : 0 < r) (hr' : r < 2) :
    BelowMass (fun T : ℝ => ((⌈T⌉₊:ℝ) ^ r) * (Dirichlet.size ⌈T⌉₊)^24) := by
  apply ((power_log hr' 24).scale ((2:ℝ)^r * 3^24)).mono
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T ht hl
  have hp := zero_lt_one.trans ht
  have hn := Nat.le_ceil T
  have hn' : (⌈T⌉₊:ℝ) ≤ 2*T := by linarith [Nat.ceil_lt_add_one hp.le]
  have hlog : Dirichlet.size ⌈T⌉₊ ≤ 3*log T := by
    have h := log_le_log (hp.trans_le hn) hn'
    rw [log_mul (by norm_num) hp.ne'] at h
    unfold Dirichlet.size
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs := size_ge (N := ⌈T⌉₊) (by exact_mod_cast ht.le.trans hn)
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (2*T)^r * (3*log T)^24 := by gcongr
    _ = _ := by rw [mul_rpow (by norm_num) hp.le,mul_pow]; ring

/-- The continuous term for the primes is o(T²) without zero-density or
explicit-formula hypotheses on the Riemann zeta function. -/
theorem prime_eisenstein (hw : PaleyWiener h m) (hm : 1 ≤ m)
    (hf : BoundedTest F) (hb : 0 < b) (h2 : b < 2) :
    BelowMass (fun T => ‖block F (eisenstein (zetaWeight (window h))) 1 (2*b) T‖) := by
  obtain ⟨C,r,_,hr,hr',hC⟩ := interval_prime_bound hw hm hf hb h2
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨D,_,hD⟩ := weight_control (hw.data.admissible hm).continuous (hw.data.fast hm)
  apply (((ceiling_growth hr hr').scale C).add
    ((power (by norm_num : (0:ℝ) < 2)).scale (π*(2*b/2*A*3)))).mono
  filter_upwards [hD,eventually_gt_atTop (1:ℝ)] with T hW ht
  have hi := (weight_integral (zero_lt_one.trans ht) hW.1 hW.2.1).1
  have hip : Integrable (fun t => zetaWeight (window h) T t * primePoly F b T t) := by
    simp_rw [prime_series,mul_add]
    exact (series_integrable hi _ _ _).add (series_integrable hi _ _ _)
  refine ⟨norm_nonneg _,?_⟩
  rw [e_block_eq hi,← integral_add_compl (s := box ⌈T⌉₊) measurableSet_Ioc hip,
    rpow_zero,mul_one,← mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add (hC T ht hi) (prime_tail ha hA hb h2 ht hW.2.2))

#print axioms interval_prime_bound
#print axioms prime_eisenstein

theorem direct_blocks {s : Spectrum} {M : ℕ}
    {K : ℕ → ℕ → ℂ} {D : ℝ → ℝ → ℂ} {F : ℝ → ℂ} {b : ℝ}
    (hw : PaleyWiener h M) (hm : 1 ≤ M) (hb : 0 < b) (hs : b < radius M) (hf : BoundedTest F)
    (hk : KloostermanBound K) (hd : KernelBound D M) (ht : TraceFormula s (window h) K D) :
    BelowMass (fun T => ‖block F (trace s (window h)) 1 (2*b) T + block F (trace s (window h)) 2 b T‖) := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  obtain ⟨h2,h1,h2'⟩ := support_arithmetic hm' hb hs
  have hp := block_trace ht (.inl rfl)
    (prime_blocks hk hd hm' hf (show 0 < 2*b by positivity) (by push_cast; exact h1))
    (prime_eisenstein hw hm hf hb h2)
  have hq := block_trace ht (.inr rfl)
    (prime_blocks hk hd hm' hf hb (by push_cast; exact h2'))
    (square_continuous hf hb h2 (by
      obtain ⟨A,hA,he⟩ := e_bound (weight_control (hw.data.admissible hm).continuous (hw.data.fast hm))
      exact ⟨A,hA,he.mono fun T h p _ => h (p^2)⟩))
  exact (hp.add hq).mono (Eventually.of_forall fun _ => ⟨norm_nonneg _,norm_add_le _ _⟩)

#print axioms direct_blocks

end Maass.Density
