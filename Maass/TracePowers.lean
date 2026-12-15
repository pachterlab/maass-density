import Maass.PrimeMean

/-!
# Averaging all prime powers directly

Use Kuznetsov at p^j and p^(j-2), j ≥ 3, to avoid any uniform
power saving for the individual Satake parameters.
-/

noncomputable section
set_option autoImplicit false
open Real Filter Topology Finset
open scoped ContDiff
namespace Maass.Density

def exponents (b T : ℝ) := range ⌊2*b*log T/log 2⌋₊

def higher (F : ℝ → ℂ) (b T : ℝ) (g : ℕ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ exponents b T, ∑ p ∈ primes T b, wt F T p (k+3) * g p k

def diffAt (g : ℕ → ℂ) (p k : ℕ) : ℂ := g (p^(k+3)) - g (p^(k+1))

/-- The continuous coefficient for the difference is 2 cos(t log(p^j)).
For j ≥ 3 the auxiliary tau at p^j is 1 + 2 cos(t log(p^j)). -/
def powerE (w : ℝ → ℝ) (T : ℝ) (p k : ℕ) :=
  eisenstein (zetaWeight w) T (p^(k+3)) - eisenstein (zetaWeight w) T 1

/-- Kuznetsov for the difference of the two Hecke traces. -/
def PowerTrace (s : Spectrum) (w : ℝ → ℝ) :=
  ∀ᶠ T : ℝ in atTop, ∀ p : ℕ, p.Prime → ∀ k : ℕ,
    diffAt (trace s w T) p k = diffAt (offDiag kl (osc (transform w)) T) p k -
      powerE w T p k

variable {s : Spectrum} {F : ℝ → ℂ} {w : ℝ → ℝ} {b T m : ℝ}

lemma sum_higher (hs : ∀ n, Summable (fun u => coeff s w T u * eig s u n))
    (F : ℝ → ℂ) (b : ℝ) :
    HasSum (fun u => coeff s w T u * higher F b T (diffAt (eig s u)))
      (higher F b T (diffAt (trace s w T))) := by
  have h := hasSum_sum (s := exponents b T) (fun k _ =>
    hasSum_sum (s := primes T b) (fun p _ =>
      (((hs (p^(k+3))).hasSum).sub (hs (p^(k+1))).hasSum).mul_left (wt F T p (k+3))))
  simpa only [higher,diffAt,trace,coeff,eig,mul_sum,mul_sub,mul_left_comm] using h

lemma card_exponents (hb : 0 < b) (ht : 1 < T) :
    ((exponents b T).card:ℝ) ≤ (2*b/log 2) * log T := by
  have hl := log_pos ht
  have h2 := log_pos (show (1:ℝ)<2 by norm_num)
  rw [exponents,card_range,div_mul_eq_mul_div]
  exact Nat.floor_le (by positivity)

lemma support_power {p j : ℕ} (ht : 1 < T) (hp : 1 ≤ p)
    (hf : tsupport F ⊆ Set.Icc (-b) b) (hw : wt F T p j ≠ 0) :
    (p:ℝ)^j ≤ T^(2*b) := by
  have he : F (freq T p j) ≠ 0 := by intro he; exact hw (by simp [wt,he])
  have hfreq := (hf (subset_closure (show freq T p j ∈ Function.support F from he))).2
  have hl := log_pos ht
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have ht' := zero_lt_one.trans ht
  rw [freq,div_le_iff₀ (by positivity)] at hfreq
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_rpow ht']
  linarith

lemma higher_off (hm : 1 ≤ m) (hb : 0 < b) (hr : b < 2 - 2/(2*m+1))
    (hf : tsupport F ⊆ Set.Icc (-b) b) (hc : BoundedTest F)
    (hd : KernelBound (osc (transform w)) m) :
    BelowMass (fun T => ‖higher F b T (diffAt (offDiag kl (osc (transform w)) T))‖) := by
  obtain ⟨C,hC,hg⟩ := offDiag_bound kl_bound hd hm
  obtain ⟨A,hA,hF⟩ := hc
  have he : 1-2*m + b + 2*b*((m-1)/2) < 2 := by
    linarith [(support_arithmetic hm hb hr).2.2]
  let D := 2*b/log 2
  have hd' : 0 < D := by unfold D; have := log_pos (show (1:ℝ)<2 by norm_num); positivity
  apply ((power_log he 1).scale (D*(b/2)*A*(2*C))).mono
  filter_upwards [hg,eventually_gt_atTop (1:ℝ)] with T hT ht
  have ht0 := zero_lt_one.trans ht
  have hl := log_pos ht
  refine ⟨norm_nonneg _,?_⟩
  let U := b/2*A*(2*C) * T^(1-2*m) * T^(2*b*((m-1)/2))
  have hu : 0 ≤ U := by unfold U; positivity
  have hbd (k p : ℕ) (hp : p ∈ primes T b) :
      ‖wt F T p (k+3) * diffAt (offDiag kl (osc (transform w)) T) p k‖ ≤ U := by
    obtain ⟨hp1,_,_⟩ := prime_range hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp1
    by_cases hw : wt F T p (k+3) = 0
    · simpa [hw] using hu
    have hh : ((p:ℝ)^(k+3))^((m-1)/2) ≤ T^(2*b*((m-1)/2)) := by
      rw [rpow_mul ht0.le (2*b)]
      exact rpow_le_rpow (by positivity) (support_power ht hp1 hf hw) (by linarith)
    have hdiff : ‖diffAt (offDiag kl (osc (transform w)) T) p k‖ ≤
        2*C*T^(1-2*m)*((p:ℝ)^(k+3))^(m/2) := by
      refine (norm_sub_le _ _).trans ((add_le_add (hT (p^(k+3)) (one_le_pow₀ hp1)).2
        (hT (p^(k+1)) (one_le_pow₀ hp1)).2).trans ?_)
      rw [Nat.cast_pow,Nat.cast_pow, mul_assoc 2 C, mul_assoc 2, two_mul (C * _ * _)]
      apply add_le_add le_rfl
      have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp1
      have h2 : 0 ≤ m/2 := by linarith
      gcongr
      omega
    rw [norm_mul]
    apply le_trans (mul_le_mul (wt_bound _ hF ht hp) hdiff (norm_nonneg _) (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ b/2*A*(2*C) * T^(1-2*m)))
    rw [show (m-1)/2 = -(1/2:ℝ) + m/2 by ring, rpow_add (by positivity : 0 < (p:ℝ)^(k+3))]
    exact le_of_eq (by ring)
  unfold higher
  apply le_trans (norm_sum_le _ _)
  apply le_trans (b := ∑ _k ∈ exponents b T, T^b * U)
  · apply sum_le_sum
    intro k _
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (hbd k)).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_primes ht0) hu
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (card_exponents hb ht) (by positivity))
  unfold U D
  rw [rpow_add ht0 (1-2*m+b),rpow_add ht0 (1-2*m)]
  exact le_of_eq (by ring)

#print axioms higher_off

lemma higher_continuous (hb : 0 < b) (hr : b < 2)
    (hf : BoundedTest F) (hw : WeightControl (zetaWeight w)) :
    BelowMass (fun T => ‖higher F b T (powerE w T)‖) := by
  obtain ⟨A,hA,hE⟩ := e_bound hw
  obtain ⟨C,hC,hF⟩ := hf
  let R := √(∑' n : ℕ, 1/(n:ℝ)^2)
  apply ((power_log (show 1 + b/2 < 2 by linarith) 21).scale
    ((2*b/log 2)*(b/2)*C*(2*A)*R)).mono
  filter_upwards [hE,eventually_gt_atTop (1:ℝ)] with T he ht
  have ht0 := zero_lt_one.trans ht
  have hl := log_pos ht
  refine ⟨norm_nonneg _,?_⟩
  let U := b/2*C*(2*A)*T*log T^20
  have hu : 0 ≤ U := by unfold U; positivity
  have hbd (k : ℕ) :
      ‖∑ p ∈ primes T b, wt F T p (k+3) * powerE w T p k‖ ≤ U * (T^(b/2)*R) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ p ∈ primes T b, U * (p:ℝ)⁻¹) ?_ ?_
    · apply sum_le_sum
      intro p hp
      have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (prime_range hp).1
      have hdiff : ‖powerE w T p k‖ ≤ 2*A*T*log T^20 := by
        refine (norm_sub_le _ _).trans ((add_le_add (he _) (he 1)).trans_eq ?_)
        ring
      have hr' : ((p:ℝ)^(k+3))^(-(1/2:ℝ)) ≤ (p:ℝ)⁻¹ := by
        refine le_trans (b := ((p:ℝ)^2)^(-(1/2:ℝ))) ?_ ?_
        · exact rpow_le_rpow_of_nonpos (pow_pos (zero_lt_one.trans_le hp1) 2)
            (pow_le_pow_right₀ hp1 (by omega)) (by norm_num)
        rw [rpow_neg (sq_nonneg _),← sqrt_eq_rpow,sqrt_sq (Nat.cast_nonneg _)]
      rw [norm_mul]
      refine (mul_le_mul ((wt_bound _ hF ht hp).trans
        (mul_le_mul_of_nonneg_left hr' (by positivity))) hdiff (norm_nonneg _)
        (by positivity)).trans_eq ?_
      unfold U
      ring
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (reciprocal_sum ht0) hu
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun k _ => hbd k)).trans ?_)
  rw [nsmul_eq_mul,rpow_add ht0,rpow_one]
  have hR : 0 ≤ R := sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_right (card_exponents hb ht) (by positivity)).trans_eq ?_
  unfold U
  ring

theorem higher_limit (hm : 1 ≤ m) (hb : 0 < b) (hr : b < 2 - 2/(2*m+1))
    (hf : tsupport F ⊆ Set.Icc (-b) b) (hc : BoundedTest F)
    (hd : KernelBound (osc (transform w)) m) (hw : WeightControl (zetaWeight w))
    (h : PowerTrace s w) :
    BelowMass (fun T => ‖higher F b T (diffAt (trace s w T))‖) := by
  apply ((higher_off hm hb hr hf hc hd).add
    (higher_continuous hb (support_arithmetic hm hb hr).1 hc hw)).mono
  filter_upwards [h] with T ht
  refine ⟨norm_nonneg _,?_⟩
  have he : higher F b T (diffAt (trace s w T)) =
      higher F b T (diffAt (offDiag kl (osc (transform w)) T)) -
      higher F b T (powerE w T) := by
    unfold higher
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    rw [ht p (prime_range hp).2.2 k,mul_sub]
  rw [he]
  exact norm_sub_le _ _

#print axioms higher_limit

/-- The logarithmic derivative coefficients at p^j are λ(p^j) - λ(p^(j-2))
for j ≥ 2. The j = 2 correction uses λ(1) = 1. -/
def heckeEuler (s : Spectrum) (F : ℝ → ℂ) (b T : ℝ) (u : ℕ) :=
  block F (fun _ => eig s u) 1 (2*b) T +
  (block F (fun _ => eig s u) 2 b T - block F (fun _ _ => 1) 2 b T) +
  higher F b T (diffAt (eig s u))

def HeckeFormula (s : Spectrum) (F : ℝ → ℂ) (b : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ u,
    ∃ E : ℂ, ‖E‖ ≤ C/log T ∧
    HasSum (fun j => test F (((2*log T:ℝ):ℂ) * (s.rho u j - 1/2) / (2*π*Complex.I)))
      (F 0 * ↑(log (1+(s.t u)^2) / (2*log T)) - 2 * heckeEuler s F b T u + E)

def archError (s : Spectrum) (F : ℝ → ℂ) (b T : ℝ) (u : ℕ) :=
  statistic s F T u - model s F b T u + 2*higher F b T (diffAt (eig s u))

lemma arch_bound (he : HeckeFormula s F b) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ u,
      ‖archError s F b T u‖ ≤ B * (1 + |conductorError T (s.t u)|) / log T := by
  obtain ⟨C,hc,h⟩ := he
  refine ⟨C+‖F 0‖,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T hT ht
  intro u
  have hl := log_pos ht
  obtain ⟨E,hE,hs⟩ := hT u
  have h1 : log (1+(s.t u)^2) / (2*log T) = 1 + conductorError T (s.t u)/(2*log T) := by
    unfold conductorError
    field_simp
    ring
  have hid : archError s F b T u = E + F 0 * ↑(conductorError T (s.t u)/(2*log T)) := by
    rw [archError,statistic,hs.tsum_eq,h1,Complex.ofReal_add,Complex.ofReal_one,
      heckeEuler,model,correction]
    ring
  rw [hid]
  refine (norm_add_le _ _).trans ((add_le_add_left hE _).trans ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*log T)]
  field_simp
  nlinarith [norm_nonneg (F 0),mul_nonneg hc.le (abs_nonneg (conductorError T (s.t u))),
    mul_nonneg (norm_nonneg (F 0)) (abs_nonneg (conductorError T (s.t u)))]

def residual (s : Spectrum) (w : ℝ → ℝ) (F : ℝ → ℂ) (b T : ℝ) (u : ℕ) :=
  coeff s w T u * archError s F b T u

lemma residual_limit (hw : WindowBound w) (hW : WeylUpper s) (he : HeckeFormula s F b) :
    (∀ᶠ T : ℝ in atTop, Summable (residual s w F b T)) ∧
    BelowMass (fun T => ‖∑' u, residual s w F b T u‖) := by
  obtain ⟨A,ha,hw'⟩ := hw
  obtain ⟨C,hc,hW'⟩ := hW
  obtain ⟨B,hb,he'⟩ := arch_bound he
  have h : ∀ᶠ T : ℝ in atTop, Summable (residual s w F b T) ∧
      ‖∑' u, residual s w F b T u‖ / T^2 ≤ (3*A*B*C) / log T := by
    filter_upwards [hW',he',eventually_gt_atTop (1:ℝ)] with T ht hf hT
    have hl := log_pos hT
    have hp : 0 < T := by linarith
    have hd : ∀ u, ‖residual s w F b T u‖ ≤ (3*A*B/log T) * envelope s T u := by
      intro u
      rw [residual,norm_mul,coeff,Complex.norm_real,Real.norm_eq_abs,abs_mul]
      refine (mul_le_mul_of_nonneg_left (hf u) (by positivity)).trans ?_
      calc
        _ = |harmonic s u| * (B/log T) *
            (|w (s.t u/T)| * (1+|conductorError T (s.t u)|)) := by ring
        _ ≤ |harmonic s u| * (B/log T) * (3*A * bump (s.t u/T)^2) := by
          exact mul_le_mul_of_nonneg_left (log_weight ha.le hw' hT.le _) (by positivity)
        _ = _ := by unfold envelope; ring
    have hs := ht.1.mul_left (3*A*B/log T)
    have hr := Summable.of_norm_bounded hs hd
    refine ⟨hr,?_⟩
    have hg := norm_tsum_le_tsum_norm hr.norm |>.trans (hr.norm.tsum_le_tsum hd hs)
    rw [tsum_mul_left] at hg
    rw [div_le_iff₀ (by positivity)]
    exact (hg.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))).trans_eq (by ring)
  refine ⟨h.mono fun _ ht => ht.1,?_⟩
  exact squeeze_zero' (Eventually.of_forall fun _ => by positivity)
    (h.mono fun _ ht => ht.2) (tendsto_const_nhds.div_atTop tendsto_log_atTop)

lemma powers_numerator (hs : SpectralSummability s w) (hw : WindowBound w)
    (hW : WeylUpper s) (he : HeckeFormula s F b) (hp : PrimeAsymptotic F b)
    (hm : MassLaw s w)
    (hc : BelowMass (fun T => ‖block F (trace s w) 1 (2*b) T + block F (trace s w) 2 b T‖))
    (hh : BelowMass (fun T => ‖higher F b T (diffAt (trace s w T))‖)) :
    Tendsto (fun T : ℝ => numerator s w F T / (T:ℂ)^2)
      atTop (𝓝 ((massConst w:ℂ) * orthogonal F)) := by
  obtain ⟨hr,he'⟩ := residual_limit hw hW he
  unfold MassLaw at hm
  have h := (((hm.mul (tendsto_const_nhds (x := F 0) |>.add hp)).sub
    ((normalized_limit hc).const_mul 2)).sub ((normalized_limit hh).const_mul 2)).add
      (normalized_limit he')
  simp only [mul_zero,sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards [hs,hr] with T h1 h2
  have h3 := (((sum_model h1 F b).sub
    ((sum_higher h1 F b).mul_left 2)).add h2.hasSum)
  have h4 := h3.congr_fun (g := fun u => coeff s w T u * statistic s F T u) (by
    intro u
    unfold residual archError
    ring)
  change _ = (∑' u, coeff s w T u * statistic s F T u) / _
  rw [h4.tsum_eq]
  ring

#print axioms powers_numerator

/-- An elementary verification of the prime-power coefficients from
the unramified Hecke recurrence, without a bound for either parameter. -/
lemma euler_identity (a b : ℂ) (h : a*b = 1) (l : ℕ → ℂ) (h0 : l 0 = 1)
    (h1 : l 1 = a+b) (hl : ∀ j, l (j+2) = (a+b)*l (j+1)-l j) (j : ℕ) :
    l (j+2) - l j = a^(j+2) + b^(j+2) := by
  have aux (k : ℕ) : l (k+1) - b*l k = a^(k+1) ∧ l (k+1) - a*l k = b^(k+1) := by
    induction k with
    | zero => simp [h0,h1]
    | succ k ih =>
      rw [hl k,pow_succ a (k+1),pow_succ b (k+1),← ih.1,← ih.2]
      constructor <;> linear_combination l k * h
  rw [hl j,pow_succ a (j+1),pow_succ b (j+1),← (aux j).1,← (aux j).2]
  linear_combination 2*l j * h

/-- The final division by the mass works with either the higher Hecke
traces or a uniform per-form estimate on the higher powers. -/
theorem density_of_either_formula {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hd : Discrete s)
    (htr : TraceFormula s (window h) kl (osc (transform (window h))))
    (hf : ∀ b : ℝ, 0 < b → b < radius M → tsupport F ⊆ Set.Icc (-b) b →
      ExplicitFormula s F b ∨ (HeckeFormula s F b ∧ PowerTrace s (window h))) :
    (∀ᶠ T : ℝ in atTop, trace s (window h) T 1 ≠ 0) ∧
    Tendsto (average s (window h) F) atTop (𝓝 (orthogonal F)) := by
  have hM : 1 ≤ M := by omega
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hr' : 0 < radius M := by
    unfold radius
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨b,hb,hb',hF⟩ := support_margin hr' hs
  have h₂ := hf b hb hb' hF
  have ht := bounded_test hc.continuous hF
  have ha := hw.data.admissible hM
  have hev := even_window hw.data.even
  have hz' := weight_control ha.continuous (hw.data.fast hM)
  have hG := transform_moments ha hev (hw.data.vanishes hM) (transform_decay ha hev hw.strip_bounds)
  have hK : KernelBound (osc (transform (window h))) M := oscillatory_bound hM hG
  have hmass := mass_limit ha.integrable hz' hm' kl_bound hK htr
  have hn := Complex.ofReal_ne_zero.mpr ha.positive.ne'
  constructor
  · filter_upwards [hmass.eventually (eventually_ne_nhds hn)] with T ht'
    intro h
    exact ht' (by rw [h,zero_div])
  have hy := weyl_upper hd ha hev hmass
  have hS := trace_summable hd ha.decay hy
  have hB := direct_blocks hw hM hb hb' ht kl_bound hK htr
  have hp := square_correction (hc.of_le (by simp)) he hb hF
  have hnum : Tendsto (fun T : ℝ => numerator s (window h) F T / (T:ℂ)^2)
      atTop (𝓝 ((massConst (window h):ℂ) * orthogonal F)) := by
    rcases h₂ with hu|⟨hu,hpow⟩
    · exact numerator_limit hS ha.decay hy hu hp hmass hB
    · exact powers_numerator hS ha.decay hy hu hp hmass hB
        (higher_limit hm' hb hb' hF ht hK hz' hpow)
  have hlim := hnum.div hmass hn
  rw [mul_div_cancel_left₀ _ hn] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht'
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht'.ne')) _ _

/-- The two-power version for real T. The local parameters are bounded here. -/
theorem two_power_density {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hd : Discrete s)
    (htr : TraceFormula s (window h) kl (osc (transform (window h))))
    (a : LocalFactors s)
    (hf : ∀ b : ℝ, 0 < b → b < radius M → tsupport F ⊆ Set.Icc (-b) b →
      AllPowersFormula a F b) :
    (∀ᶠ T : ℝ in atTop, trace s (window h) T 1 ≠ 0) ∧
    Tendsto (average s (window h) F) atTop (𝓝 (orthogonal F)) := by
  exact density_of_either_formula hm hw hc he hs hd htr fun b hb hr hF =>
    Or.inl (per_form (bounded_test hc.continuous hF) (hf b hb hr hF))

#print axioms two_power_density

/-- A second route to the harmonic theorem using higher Hecke traces.
The limit holds along the full real parameter. No Satake bound is used. -/
theorem real_density {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hd : Discrete s)
    (htr : TraceFormula s (window h) kl (osc (transform (window h))))
    (hpow : PowerTrace s (window h))
    (hf : ∀ b : ℝ, 0 < b → b < radius M → tsupport F ⊆ Set.Icc (-b) b →
      HeckeFormula s F b) :
    (∀ᶠ T : ℝ in atTop, trace s (window h) T 1 ≠ 0) ∧
    Tendsto (average s (window h) F) atTop (𝓝 (orthogonal F)) := by
  exact density_of_either_formula hm hw hc he hs hd htr fun b hb hr hF =>
    Or.inr ⟨hf b hb hr hF,hpow⟩

theorem theorem12_by_trace {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hd : Discrete s)
    (htr : TraceFormula s (window h) kl (osc (transform (window h))))
    (hpow : PowerTrace s (window h))
    (hf : ∀ b : ℝ, 0 < b → b < radius M → tsupport F ⊆ Set.Icc (-b) b →
      HeckeFormula s F b) :
    (∀ᶠ T : ℝ in atTop, trace s (window h) T 1 ≠ 0) ∧
    Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
      atTop (𝓝 (F 0 + test F 0 / 2)) := by
  obtain ⟨hn,hlim⟩ := real_density hm hw hc he hs hd htr hpow hf
  have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  exact ⟨hn,hlim.comp (tendsto_natCast_atTop_atTop.comp ho)⟩

#print axioms euler_identity
#print axioms real_density
#print axioms theorem12_by_trace


/-! ## A single trace identity for the prime powers, including p^0 -/

open MeasureTheory

/-- Real part of the usual divisor sum at a prime power. The imaginary
terms cancel in pairs. -/
def divisorCos (p j : ℕ) (t : ℝ) : ℂ :=
  ↑(∑ k ∈ range (j+1), cos (((2:ℝ)*k-j)*t*log p))

lemma divisor_step (p j : ℕ) (t : ℝ) :
    divisorCos p (j+2) t - divisorCos p j t =
      ↑(2*cos (t*log ((p:ℝ)^(j+2))) : ℝ) := by
  unfold divisorCos
  rw [sum_range_succ,sum_range_succ',log_pow]
  rw [← Complex.ofReal_sub]
  apply congrArg Complex.ofReal
  push_cast
  have he (k : ℕ) : (2*((k:ℝ)+1)-(j+2)) = 2*k-j := by ring1
  simp only [he]
  rw [show (2*(j+2:ℝ)-(j+2))*t*log p = t*((j+2)*log p) by ring,
    show (2*(0:ℝ)-(j+2))*t*log p = -(t*((j+2)*log p)) by ring,cos_neg]
  ring1

lemma divisor_small (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (t : ℝ) : divisorCos p j t = tau (p^j) t := by
  rcases hj with rfl|rfl|rfl
  · simp [divisorCos,tau]
  · simp [divisorCos,tau,hp.ne_one,hp,sum_range_succ,show (2:ℂ)-1 = 1 by norm_num]
    ring1
  · have he : p^2 ≠ 1 := by nlinarith [hp.two_le]
    have h2 : ¬ (p^2).Prime := Nat.Prime.not_prime_pow le_rfl
    have hh := divisor_step p 0 t
    rw [Nat.zero_add] at hh
    rw [tau,if_neg he,if_neg h2,Nat.cast_pow]
    have h0 : divisorCos p 0 t = 1 := by simp [divisorCos]
    rw [h0] at hh
    push_cast at *
    linear_combination hh

lemma divisor_diff (p : ℕ) (hp : p.Prime) (k : ℕ) (t : ℝ) :
    divisorCos p (k+3) t - divisorCos p (k+1) t = tau (p^(k+3)) t - tau 1 t := by
  have h1 : p^(k+3) ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt (by omega))
  have h2 : ¬ (p^(k+3)).Prime := Nat.Prime.not_prime_pow (by omega)
  rw [divisor_step p (k+1),tau,if_neg h1,if_neg h2,Nat.cast_pow,tau,if_pos rfl]
  push_cast
  ring1

def contPower (w : ℝ → ℝ) (T : ℝ) (p j : ℕ) :=
  ∫ t : ℝ, zetaWeight w T t * divisorCos p j t

lemma cont_small (w : ℝ → ℝ) (T : ℝ) (p : ℕ) (hp : p.Prime)
    (j : ℕ) (hj : j = 0 ∨ j = 1 ∨ j = 2) :
    contPower w T p j = eisenstein (zetaWeight w) T (p^j) := by
  simp only [contPower,eisenstein,divisor_small p hp j hj]

lemma cont_diff (hi : Integrable (zetaWeight w T)) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    contPower w T p (k+3) - contPower w T p (k+1) = powerE w T p k := by
  have hm (j : ℕ) : Integrable (fun t => zetaWeight w T t * divisorCos p j t) := by
    apply hi.mul_bdd (c := (j+1:ℕ)) _ (ae_of_all _ ?_)
    · apply Continuous.aestronglyMeasurable
      unfold divisorCos
      fun_prop
    · intro t
      rw [divisorCos,Complex.norm_real]
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_card_nsmul _ _ 1 (fun i _ => ?_)).trans ?_
      · simp [abs_cos_le_one]
      · simp
  unfold contPower powerE eisenstein
  rw [← integral_sub (hm _) (hm _),← integral_sub (tau_integrable hi _) (tau_integrable hi _)]
  exact integral_congr_ae (ae_of_all _ fun t => by dsimp only; rw [← mul_sub,divisor_diff p hp, mul_sub])

/-- Kuznetsov with the harmonic weights and the transformed Bessel kernel
for all prime powers. The index 1 occurs when j = 0. -/
def PrimePowerKuznetsov (s : Spectrum) (w : ℝ → ℝ) :=
  ∀ᶠ T : ℝ in atTop, ∀ p : ℕ, p.Prime → ∀ j : ℕ,
    trace s w T (p^j) = (if j = 0 then (T:ℂ)^2 * diagonal w T else 0) +
      offDiag kl (osc (transform w)) T (p^j) - contPower w T p j

theorem trace_parts (h : PrimePowerKuznetsov s w) (hw : WeightControl (zetaWeight w)) :
    TraceFormula s w kl (osc (transform w)) ∧ PowerTrace s w := by
  obtain ⟨A,_,hA⟩ := hw
  constructor
  · filter_upwards [h] with T ht
    constructor
    · simpa only [cont_small w T 2 Nat.prime_two 0 (.inl rfl),pow_zero,if_pos rfl]
        using ht 2 Nat.prime_two 0
    · intro p hp j hj
      have hj' : j ≠ 0 := by omega
      rw [ht p hp j,cont_small w T p hp j (.inr hj),if_neg hj',zero_add]
  · filter_upwards [h,hA,eventually_gt_atTop (0:ℝ)] with T ht hw' hp'
    intro p hp k
    rw [diffAt,ht p hp _,ht p hp _,if_neg (by omega : k+3 ≠ 0),if_neg (by omega : k+1 ≠ 0),
      diffAt,← cont_diff (weight_integral hp' hw'.1 hw'.2.1).1 p hp k]
    ring1

/-- Harmonic one-level density with the full prime-power Kuznetsov input. -/
theorem harmonic_one_level {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hd : Discrete s)
    (htr : PrimePowerKuznetsov s (window h))
    (hf : ∀ b : ℝ, 0 < b → b < radius M → tsupport F ⊆ Set.Icc (-b) b →
      HeckeFormula s F b) :
    (∀ᶠ T : ℝ in atTop, trace s (window h) T 1 ≠ 0) ∧
    Tendsto (average s (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
    Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
      atTop (𝓝 (F 0 + test F 0 / 2)) := by
  have hm' : 1 ≤ M := by omega
  obtain ⟨ht,hp⟩ := trace_parts htr (weight_control
    (hw.data.admissible hm').continuous (hw.data.fast hm'))
  obtain ⟨hn,hlim⟩ := real_density hm hw hc he hs hd ht hp hf
  exact ⟨hn,hlim,(theorem12_by_trace hm hw hc he hs hd ht hp hf).2⟩

#print axioms divisor_step
#print axioms trace_parts
#print axioms harmonic_one_level

/-- The whole off-diagonal argument is independent of the spectrum, its
L-functions, the zeta function and the trace identity. -/
theorem geometric_estimates {h : ℂ → ℂ} {F : ℝ → ℂ} {M : ℕ} {b : ℝ}
    (hw : PaleyWiener h M) (hm : 1 ≤ M) (hc : Continuous F)
    (hb : 0 < b) (hr : b < radius M) (hf : tsupport F ⊆ Set.Icc (-b) b) :
    let D := osc (transform (window h))
    KernelBound D M ∧
    (∀ᶠ T : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → Summable (klTerm kl D T n)) ∧
    BelowMass (fun T => ‖offDiag kl D T 1‖) ∧
    BelowMass (fun T => ‖block F (offDiag kl D) 1 (2*b) T‖) ∧
    BelowMass (fun T => ‖block F (offDiag kl D) 2 b T‖) ∧
    BelowMass (fun T => ‖higher F b T (diffAt (offDiag kl D T))‖) := by
  have ha := hw.data.admissible hm
  have he := even_window hw.data.even
  have hg := transform_moments ha he (hw.data.vanishes hm)
    (transform_decay ha he hw.strip_bounds)
  have hk : KernelBound (osc (transform (window h))) M := oscillatory_bound hm hg
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  obtain ⟨_,h1,h2⟩ := support_arithmetic hm' hb hr
  obtain ⟨C,hC,hD⟩ := offDiag_bound kl_bound hk hm'
  have ht := bounded_test hc hf
  refine ⟨hk,hD.mono (fun _ h n hn => (h n hn).1),?_,
    prime_blocks kl_bound hk hm' ht (by positivity) (by push_cast; exact h1),
    prime_blocks kl_bound hk hm' ht hb (by push_cast; exact h2),
    higher_off hm' hb hr hf ht hk⟩
  apply ((power (show 1-2*(M:ℝ) < 2 by linarith)).scale C).mono
  filter_upwards [hD] with T hT
  exact ⟨norm_nonneg _,by simpa using (hT 1 le_rfl).2⟩

#print axioms geometric_estimates

/-! ## A limit for the arithmetic side alone

These expressions are explicit sums and integrals. The mass is the
Kuznetsov right hand side at 1. The prime terms use the right hand sides
at p, p², and the differences at p^j and p^(j-2) for j ≥ 3.
No spectrum or list of zeros occurs in the definitions.
-/

def rhsMass (w : ℝ → ℝ) (T : ℝ) : ℂ :=
  (T:ℂ)^2 * diagonal w T + offDiag kl (osc (transform w)) T 1 -
    eisenstein (zetaWeight w) T 1

def rhsSum (w : ℝ → ℝ) (F : ℝ → ℂ) (b T : ℝ) : ℂ :=
  let D := offDiag kl (osc (transform w))
  let E := eisenstein (zetaWeight w)
  block F D 1 (2*b) T - block F E 1 (2*b) T +
    (block F D 2 b T - block F E 2 b T) +
    (higher F b T (diffAt (D T)) - higher F b T (powerE w T))

theorem arithmetic_side {h : ℂ → ℂ} {M : ℕ} {F : ℝ → ℂ} {b : ℝ}
    (hw : PaleyWiener h M) (hm : 1 ≤ M) (hc : ContDiff ℝ 1 F) (he : Function.Even F)
    (hb : 0 < b) (hr : b < radius M) (hf : tsupport F ⊆ Set.Icc (-b) b) :
    let W := window h
    (∀ᶠ T : ℝ in atTop, rhsMass W T ≠ 0) ∧
    Tendsto (fun T : ℝ => rhsMass W T / (T:ℂ)^2) atTop (𝓝 (massConst W:ℂ)) ∧
    Tendsto (fun T => rhsSum W F b T / rhsMass W T) atTop (𝓝 0) ∧
    Tendsto (fun T => F 0 + correction F b T - 2 * (rhsSum W F b T / rhsMass W T))
      atTop (𝓝 (F 0 + test F 0 / 2)) := by
  let W := window h
  have ha := hw.data.admissible hm
  have hz := weight_control ha.continuous (hw.data.fast hm)
  have ht := bounded_test hc.continuous hf
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have h2 := (support_arithmetic hm' hb hr).1
  obtain ⟨_,_,h0,h1,hq,hH⟩ := geometric_estimates hw hm hc.continuous hb hr hf
  obtain ⟨A,hA,hE⟩ := e_bound hz
  have hE0 : BelowMass (fun T => ‖eisenstein (zetaWeight W) T 1‖) := by
    apply ((power_log (show (1:ℝ)<2 by norm_num) 20).scale A).mono
    filter_upwards [hE] with T hT
    exact ⟨norm_nonneg _,by rw [rpow_one,←mul_assoc]; exact hT 1⟩
  have hmass : Tendsto (fun T : ℝ => rhsMass W T / (T:ℂ)^2) atTop (𝓝 (massConst W:ℂ)) := by
    have hl := Complex.continuous_ofReal.continuousAt.tendsto.comp (diagonal_limit ha.integrable)
    have hl' := (hl.add (normalized_limit h0)).sub (normalized_limit hE0)
    rw [add_zero, sub_zero] at hl'
    apply hl'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hp
    have ht0 : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    rw [rhsMass,sub_div,add_div,mul_div_cancel_left₀ _ (pow_ne_zero 2 ht0)]
    rfl
  have hE1 := prime_eisenstein hw hm ht hb h2
  have hE2 := square_continuous (E := eisenstein (zetaWeight W)) ht hb h2
    ⟨A,hA,hE.mono fun T hT p _ => hT (p^2)⟩
  have hEH := higher_continuous hb h2 ht hz
  have hn := Complex.ofReal_ne_zero.mpr ha.positive.ne'
  have hsum : Tendsto (fun T => rhsSum W F b T / rhsMass W T) atTop (𝓝 0) := by
    have hlim := ((((normalized_limit h1).sub (normalized_limit hE1)).add
      ((normalized_limit hq).sub (normalized_limit hE2))).add
        ((normalized_limit hH).sub (normalized_limit hEH))).div hmass hn
    simp only [sub_zero,add_zero,zero_div] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hp
    rw [← div_div_div_cancel_right₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hp.ne'))
      (rhsSum W F b T) (rhsMass W T)]
    simp only [rhsSum,sub_div,add_div,W,Pi.div_apply]
  refine ⟨?_,hmass,hsum,?_⟩
  · filter_upwards [hmass.eventually (eventually_ne_nhds hn)] with T hT
    intro heq
    exact hT (by rw [heq,zero_div])
  · have hp := square_correction hc he hb hf
    simpa only [mul_zero,sub_zero] using
      ((tendsto_const_nhds (x := F 0) |>.add hp).sub (hsum.const_mul 2))

#print axioms arithmetic_side

end Maass.Density
