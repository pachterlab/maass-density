import Maass.PrimePowers
import Maass.Strip
import Maass.Weyl
import Maass.Window

/-!
# Reduction to the inputs for level one

This module collects the outstanding analytic inputs in one theorem.
The Kloosterman estimate, Weyl upper bound, and the signed and absolute
moment estimates are consequences in this formulation.
-/

noncomputable section
set_option autoImplicit false
open Finset Real Filter Topology
open scoped ContDiff
namespace Maass.Density

def zetaPowers (F : ℝ → ℂ) (b T t : ℝ) : ℂ :=
  ∑ p ∈ primes T (2*b), ∑ k ∈ range ⌊2*b*log T/log 2⌋₊,
    wt F T p (k+2) * ↑(2 * cos ((k+2:ℕ) * log p * t) : ℝ)

def zetaRatio := (2:ℝ)^(-(1/2:ℝ))

lemma zeta_local {F : ℝ → ℂ} {A T : ℝ} (ha : 0 ≤ A) (hF : ∀ x, ‖F x‖ ≤ A)
    (ht : 1 < T) {p : ℕ} (hp : p.Prime) (k : ℕ) (t : ℝ) :
    ‖wt F T p (k+2) * ↑(2 * cos ((k+2:ℕ) * log p * t) : ℝ)‖ ≤
      A/log T * (log p/p) * zetaRatio^k := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < (p:ℝ) := by linarith
  have hl := log_nonneg (show (1:ℝ) ≤ p by linarith)
  have hT := log_pos ht
  have hh : ((p:ℝ)^(k+2))^(-(1/2:ℝ)) = (p:ℝ)⁻¹ * ((p:ℝ)^(-(1/2:ℝ)))^k := by
    rw [← rpow_natCast_mul hpos.le,← rpow_mul_natCast hpos.le,← rpow_neg_one,
      ← rpow_add hpos]
    congr 1
    push_cast
    ring
  have hq : (p:ℝ)^(-(1/2:ℝ)) ≤ zetaRatio :=
    rpow_le_rpow_of_nonpos (by norm_num) h2 (by norm_num)
  rw [wt,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ log p / (2*log T)),
    abs_of_nonneg (by positivity : 0 ≤ ((p:ℝ)^(k+2))^(-(1/2:ℝ))),hh,abs_mul,
    abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have hpr := pow_le_pow_left₀ (by positivity : 0 ≤ (p:ℝ)^(-(1/2:ℝ))) hq k
  refine (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left (hF _) (by positivity))
    (mul_le_mul_of_nonneg_left hpr (by positivity)) (by positivity) (by positivity))
    (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) (abs_cos_le_one _))
    (by positivity) (by unfold zetaRatio; positivity)).trans ?_
  exact le_of_eq (by ring)


theorem zeta_powers_bound {F : ℝ → ℂ} {b : ℝ} (hf : BoundedTest F) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ t, ‖zetaPowers F b T t‖ ≤ C := by
  obtain ⟨A,ha,hF⟩ := hf
  obtain ⟨B,hB,h⟩ := Mertens.first_mertens
  have hr : 0 ≤ zetaRatio := by unfold zetaRatio; positivity
  have hq : zetaRatio < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hs := hasSum_geometric_of_lt_one hr hq
  have hp := sub_pos.mpr hq
  refine ⟨A*(1+2*b)*(1-zetaRatio)⁻¹,by positivity,?_⟩
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop B),
    eventually_gt_atTop (1:ℝ)] with T hl ht
  intro t
  have hT := log_pos ht
  have hx : Mertens.ps (T^(2*b)) ≤ (1+2*b)*log T := by
    have hh := (abs_le.mp (h (T^(2*b)) (one_le_rpow ht.le (by positivity)))).2
    rw [log_rpow (by linarith : 0 < T)] at hh
    linarith
  let S := range ⌊2*b*log T/log 2⌋₊
  have hS : (∑ k ∈ S, zetaRatio^k) ≤ (1-zetaRatio)⁻¹ :=
    (hs.summable.sum_le_tsum S (fun i _ => by positivity)).trans_eq hs.tsum_eq
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ primes T (2*b), A/log T * (log p/p) * (1-zetaRatio)⁻¹ := by
      apply sum_le_sum
      intro p h'
      have hp' := (prime_range h').2.2
      have hl' := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp'.pos)
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (fun k _ => zeta_local ha hF ht hp' k t)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      have he : ∑ p ∈ primes T (2*b), log p/p = Mertens.ps (T^(2*b)) := by
        unfold primes Mertens.ps
        have hi : Icc 1 ⌊T^(2*b)⌋₊ = Ioc 0 ⌊T^(2*b)⌋₊ := by ext; simp [Nat.succ_le_iff]
        rw [hi]
      rw [he]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity))
        (by positivity)).trans (le_of_eq (by field_simp))

/-- Shifted explicit formula with the full prime-power polynomial. -/
def ZetaFormula (F : ℝ → ℂ) (z : Zeros) (d γ : ℝ → ℕ → ℝ) (b : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
    ∀ t : ℝ, |t| ≤ T * log T ^ 2 →
      ‖2 * (primePoly F b T t + zetaPowers F b T t) +
        zeroTerms F z d γ T t - pole F T t‖ ≤ A * log T ^ 2

lemma truncated {F : ℝ → ℂ} {z : Zeros} {d γ : ℝ → ℕ → ℝ} {b : ℝ}
    (hd : ∀ T, ∀ i ∈ z.ids T, |d T i| = z.beta T i - 1/2)
    (hf : BoundedTest F) (hb : 0 < b) (h : ZetaFormula F z d γ b) :
    TruncatedFormula F z d γ b := by
  obtain ⟨C,hc,hC⟩ := zeta_powers_bound hf hb
  obtain ⟨A,ha,hA⟩ := h
  refine ⟨A+2*C,by positivity,?_⟩
  filter_upwards [hC,hA,tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T ht hu hl
  refine ⟨hd T,fun t hv => ?_⟩
  let P := primePoly F b T t
  let Q := zetaPowers F b T t
  let Z := zeroTerms F z d γ T t
  let E := pole F T t
  change ‖2*P+Z-E‖ ≤ _
  rw [show 2*P+Z-E = (2*(P+Q)+Z-E)-2*Q by ring]
  refine (norm_sub_le _ _).trans ((add_le_add_left (hu t hv) _).trans ?_)
  rw [norm_mul,Complex.norm_ofNat]
  have hh : ‖Q‖ ≤ C := ht t
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ (log T)^2 by nlinarith) hc]


/-! ## Concrete zeta zeros, counted with multiplicity -/

/-- Twice the completed xi function, with both singularities removed. -/
def xi (z : ℂ) := 1 + z*(z-1)*completedRiemannZeta₀ z

lemma xi_eq {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    xi z = z*(z-1)*completedRiemannZeta z := by
  rw [xi,completedRiemannZeta_eq]
  have hh : 1-z ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp
  ring

lemma xi_reflect (z : ℂ) : xi (1-z) = xi z := by
  rw [xi,xi,completedRiemannZeta₀_one_sub]
  ring

lemma xi_entire : AnalyticOnNhd ℂ xi Set.univ := by
  have hd := differentiable_completedZeta₀
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  unfold xi
  fun_prop

lemma xi_isolated (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, xi w ≠ 0 := by
  by_contra h
  have h' : ∃ᶠ w in 𝓝[≠] z, xi w = 0 := h
  have he := xi_entire.eq_of_frequently_eq (analyticOnNhd_const (v := (0:ℂ))) h'
  simpa [xi] using congrFun he 0

lemma xi_order (z : ℂ) (h : xi z = 0) : 0 < analyticOrderNatAt xi z := by
  have hn : analyticOrderAt xi z ≠ ⊤ := by
    intro ht
    have hh := (analyticOrderAt_eq_top.mp ht).filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))
    obtain ⟨w,hw,hw'⟩ := ((xi_isolated z).and hh).exists
    exact hw hw'
  obtain ⟨g,_,hg,hg'⟩ := (xi_entire z (Set.mem_univ z)).analyticOrderAt_ne_top.mp hn
  apply Nat.pos_of_ne_zero
  intro he
  have he' := hg'.eq_of_nhds
  simp [he,h] at he'
  exact hg he'.symm

def zeroSet (V : ℝ) := {z : ℂ | z.re ∈ Set.Ioo 0 1 ∧ |z.im| ≤ V ∧ xi z = 0}

lemma finite_zeros (V : ℝ) : (zeroSet V).Finite := by
  by_contra h
  have hsub : zeroSet V ⊆ Metric.closedBall 0 (1+V) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos hz.1.1]
    exact add_le_add hz.1.2.le hz.2.1
  obtain ⟨z,_,hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h
    (isCompact_closedBall _ _) hsub
  have hfreq : ∃ᶠ x in 𝓝[≠] z, x ∈ zeroSet V := frequently_mem_iff_neBot.mpr hz
  obtain ⟨x,hx,hx'⟩ := (hfreq.and_eventually (xi_isolated z)).exists
  exact hx' hx.2.2

def copies (V : ℝ) : Finset (Σ _ : ℂ, ℕ) :=
  (finite_zeros V).toFinset.sigma fun z => range (analyticOrderNatAt xi z)

def rhoAt (V : ℝ) (i : ℕ) :=
  if hi : i < (copies V).card then
    (((copies V).equivFin.symm ⟨i,hi⟩).val).1 else 0

lemma rhoAt_mem {V : ℝ} {i : ℕ} (hi : i ∈ range (copies V).card) :
    rhoAt V i ∈ zeroSet V := by
  rw [rhoAt,dif_pos (mem_range.mp hi)]
  exact (finite_zeros V).mem_toFinset.mp
    (mem_sigma.mp (((copies V).equivFin.symm ⟨i,mem_range.mp hi⟩).property)).1

def height (T : ℝ) := T * (2*log T^2)
def disp (T : ℝ) (i : ℕ) := (rhoAt (height T) i).re - 1/2
def ordinate (T : ℝ) (i : ℕ) := (rhoAt (height T) i).im

def zetaZeros : Zeros where
  ids T := range (copies (height T)).card
  beta T i := 1/2 + |disp T i|
  strip := by
    intro T i hi
    obtain ⟨⟨hl,hu⟩,_⟩ := rhoAt_mem hi
    unfold disp
    rw [Set.mem_Icc]
    exact ⟨le_add_of_nonneg_right (abs_nonneg _),by
      rw [← le_sub_iff_add_le',abs_le]; constructor <;> linarith⟩


/-- Reflected count, both signs of the ordinate, with analytic multiplicity. -/
def reflectedCount (V σ : ℝ) :=
  ((range (copies V).card).filter fun i =>
    σ ≤ 1/2 + |(rhoAt V i).re - 1/2|).card

/-- Ingham's exponent at ordinary height, with a constant for each threshold. -/
def ZetaDensity : Prop :=
  ∀ σ ∈ Set.Icc (1/2:ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ V : ℝ in atTop,
    (reflectedCount V σ : ℝ) ≤ C * V^(3*(1-σ)/(2-σ)) * log V ^ 5

lemma height_limit : Tendsto height atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0:ℝ)] with T hl ht
  exact le_mul_of_one_le_right ht.le (by nlinarith : 1 ≤ 2*log T^2)

theorem ingham_of_density (h : ZetaDensity) : Ingham zetaZeros := by
  intro σ hσ
  obtain ⟨C,hc,h⟩ := h σ hσ
  let e := 3*(1-σ)/(2-σ)
  have he : e ≤ 1 := (div_le_one (by linarith [hσ.2] : 0 < 2-σ)).mpr (by linarith [hσ.1])
  refine ⟨C*2*4^5,by positivity,?_⟩
  filter_upwards [height_limit.eventually h, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (2:ℝ)] with T ht hl hp
  have hp' : 0 < T := by linarith
  have hl' : 0 < log T := by linarith
  have hu : 1 ≤ 2*log T^2 := by nlinarith
  have hh : 1 ≤ height T := one_le_mul_of_one_le_of_one_le (by linarith) hu
  have hu' : height T ≤ T^4 := by
    have hlo : log T ≤ T := by linarith [log_le_sub_one_of_pos hp']
    unfold height
    calc
      _ ≤ T*(T*T^2) := by gcongr
      _ = _ := by ring
  have hh' := log_le_log (zero_lt_one.trans_le hh) hu'
  rw [log_pow] at hh'
  have he' : (height T)^e ≤ T^e * (2*log T^2) := by
    rw [height,mul_rpow hp'.le (by positivity)]
    exact mul_le_mul_of_nonneg_left ((rpow_le_rpow_of_exponent_le hu he).trans_eq
      (rpow_one _)) (by positivity)
  change (reflectedCount (height T) σ:ℝ) ≤ _
  refine ht.trans ?_
  calc
    _ ≤ C*(T^e*(2*log T^2))*(4*log T)^5 := by
      have hL := log_nonneg hh
      norm_num at hh'
      gcongr
    _ = C*2*4^5 * T^e * (log T)^7 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by norm_num)) (by positivity)

#print axioms xi_order
#print axioms zetaZeros
#print axioms ingham_of_density


lemma displacement_eq (T : ℝ) (i : ℕ) (_ : i ∈ zetaZeros.ids T) :
    |disp T i| = zetaZeros.beta T i - 1/2 := by
  change _ = 1/2 + |disp T i| - 1/2
  ring

lemma multiplicity {V : ℝ} {z : ℂ} (hz : z ∈ zeroSet V) :
    ((range (copies V).card).filter fun i => rhoAt V i = z).card =
      analyticOrderNatAt xi z := by
  let f := fun k : ℕ => (⟨z,k⟩ : Σ _ : ℂ, ℕ)
  have hm : ∀ k ∈ range (analyticOrderNatAt xi z), f k ∈ copies V := by
    intro k hk
    exact mem_sigma.mpr ⟨(finite_zeros V).mem_toFinset.mpr hz,hk⟩
  symm
  conv_lhs => rw [← card_range (analyticOrderNatAt xi z)]
  apply card_bij (fun k hk => ((copies V).equivFin ⟨f k,hm k hk⟩).val)
  · intro k hk
    refine mem_filter.mpr ⟨mem_range.mpr (Fin.isLt _),?_⟩
    rw [rhoAt,dif_pos (Fin.isLt _),Fin.eta,Equiv.symm_apply_apply]
  · intro i hi j hj he
    have h := (copies V).equivFin.injective (Fin.ext he)
    exact congrArg (fun a : ↥(copies V) => a.val.2) h
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    let u := (copies V).equivFin.symm ⟨i,mem_range.mp h₁⟩
    have he : u.val.1 = z := by rwa [rhoAt,dif_pos (mem_range.mp h₁)] at h₂
    have hk : u.val.2 ∈ range (analyticOrderNatAt xi z) := by
      rw [← he]
      exact (mem_sigma.mp u.property).2
    refine ⟨u.val.2,hk,?_⟩
    have hu : (⟨f u.val.2,hm _ hk⟩ : ↥(copies V)) = u := by
      apply Subtype.ext
      change (⟨z,u.val.2⟩ : Σ _ : ℂ, ℕ) = u.val
      rw [← he]
    rw [hu]
    exact congrArg Fin.val ((copies V).equivFin.apply_symm_apply _)

#print axioms multiplicity
#print axioms truncated

/-! ## Outstanding inputs and assembly -/

variable {s : Spectrum} {h : ℂ → ℂ} {F : ℝ → ℂ} {M : ℕ}

/-- Hypotheses still required for the application to the actual level-one
family. The spectrum and the two Euler parameters are supplied together.
No bound for the Kloosterman sums or weighted Weyl law is assumed. -/
structure LevelOneInputs (s : Spectrum) (h : ℂ → ℂ) (F : ℝ → ℂ) (M : ℕ)
    (a : LocalFactors s) : Prop where
  spectrum : Discrete s
  weight : WeightData h M
  strip : StripBounds (window h) M
  trace_identity : TraceFormula s (window h) kl (osc (transform (window h)))
  reciprocal : ReciprocalLog
  density : ZetaDensity
  formulas : ∀ b : ℝ, 0 < b → b < radius M → tsupport F ⊆ Set.Icc (-b) b →
    ZetaFormula F zetaZeros disp ordinate b ∧ AllPowersFormula a F b

lemma analytic_data {a : LocalFactors s} (hm : 4 ≤ M) (hc : Continuous F)
    (hL : LevelOneInputs s h F M a) :
    AnalyticData s h F M zetaZeros disp ordinate := by
  have hM : 1 ≤ M := by omega
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hw := hL.weight.admissible hM
  have he := even_window hL.weight.even
  have hz := weight_control hw.continuous (hL.weight.fast hM) hL.reciprocal
  have hG := transform_moments hw he (hL.weight.vanishes hM)
    (transform_decay hw he hL.strip)
  have hk : KernelBound (osc (transform (window h))) M := oscillatory_bound hM hG
  have hl : MassLaw s (window h) :=
    mass_limit hw.integrable hz hm' kl_bound hk hL.trace_identity
  have hy := weyl_upper hL.spectrum hw he hl
  refine {
    admissible := hw
    weyl := hy
    summable := trace_summable hL.spectrum hw.decay hy
    trace_identity := hL.trace_identity
    fourier := hG
    reciprocal := hz
    ingham := ingham_of_density hL.density
    formulas := ?_
  }
  intro b hb hr hf
  obtain ⟨h₁,h₂⟩ := hL.formulas b hb hr hf
  have ht := bounded_test hc hf
  exact ⟨truncated displacement_eq ht hb h₁,per_form ht h₂⟩

/-- Harmonic version of Alpoge–Miller Theorem 1.2 under LevelOneInputs.
All nontrivial zeros in the zeta term are taken from the completed xi
function. Neither family of zeros is required to lie on the critical line. -/
theorem level_one {a : LocalFactors s} (hm : 4 ≤ M)
    (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hL : LevelOneInputs s h F M a) :
    (∀ᶠ T : ℝ in atTop, trace s (window h) T 1 ≠ 0) ∧
    Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
      atTop (𝓝 (F 0 + test F 0 / 2)) := by
  have hA := analytic_data hm hc.continuous hL
  exact ⟨denominator_nonzero hm hA, harmonic_density hm hc he hs hA⟩

#print axioms analytic_data
#print axioms level_one

end Maass.Density
