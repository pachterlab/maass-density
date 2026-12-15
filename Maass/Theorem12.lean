import Maass.Density
import Maass.Kernel
import Maass.Kloosterman
import Maass.Mertens

/-! # Application to the harmonic formulation of Alpoge–Miller, Theorem 1.2 -/

noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter Topology Finset
open scoped ContDiff
namespace Maass.Density

theorem square_correction {F : ℝ → ℂ} (hc : ContDiff ℝ 1 F) (he : Function.Even F)
    {b : ℝ} (hb : 0 < b) (hf : tsupport F ⊆ Set.Icc (-b) b) :
    PrimeAsymptotic F b := by
  have h := Mertens.weighted hc hb
  rw [Mertens.even_half hc.continuous he hb hf] at h
  unfold PrimeAsymptotic test
  simp only [mul_zero,Complex.exp_zero,mul_one]
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  have hset : Mertens.primes T b = primes T b := by
    ext p
    simp only [primes,Mertens.primes,mem_filter,mem_Ioc,mem_Icc]
    rfl
  rw [Mertens.smoothSum,hset,correction,block,mul_sum]
  apply sum_congr rfl
  intro p hp
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (prime_range hp).2.2.pos
  have h0 : ((p:ℝ)^2)^(-(1/2:ℝ)) = (p:ℝ)⁻¹ := by
    rw [← rpow_natCast_mul hp'.le]
    norm_num [rpow_neg_one]
  have hfreq : freq T p 2 = Mertens.loc T p := by
    unfold freq Mertens.loc
    push_cast
    ring
  rw [wt,hfreq,h0,Mertens.wt]
  push_cast
  ring

/-- S(1,n;c)/c using the standard additive character on the residues mod c. -/
abbrev kl := Maass.Kloosterman.normalized

theorem kl_bound : KloostermanBound kl := by
  obtain ⟨A,hA,h⟩ := Maass.Kloosterman.bound
  exact ⟨A,hA,fun m c _ hc => h m c hc⟩

/-- Real Fourier transform of the even weight with the prefactor from
the trace formula included, so that osc (transform w) is the entire kernel. -/
def transform (w : ℝ → ℝ) (T v : ℝ) : ℝ :=
  (2 / π^2) * ∫ t : ℝ, (t * w (t/T) * tanh (π*t)) * cos (2*t*v)


/-- The window properties used outside the transform estimates. -/
structure Admissible (w : ℝ → ℝ) : Prop where
  continuous : Continuous w
  nonneg : ∀ v, 0 ≤ w v
  nonzero : ∃ v, w v ≠ 0
  decay : WindowBound w

lemma Admissible.integrable {w : ℝ → ℝ} (hw : Admissible w) :
    Integrable (fun v => v * w v) := by
  obtain ⟨A,ha,h⟩ := hw.decay
  apply (bump_integrable.const_mul A).mono'
    (continuous_id.mul hw.continuous).aestronglyMeasurable
  filter_upwards with v
  change ‖v * w v‖ ≤ A * bump v
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul_of_nonneg_left (h v) (abs_nonneg _)).trans ?_
  have h1 : |v| ≤ 1+v^2 := by nlinarith [sq_abs v,sq_nonneg (|v|-1)]
  have h2 : |v| * v^2 ≤ (1+v^2)^3 := by
    calc
      _ ≤ (1+v^2)*(1+v^2) := by gcongr; linarith
      _ = (1+v^2)^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by nlinarith) (by norm_num)
  unfold bump
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h2 ha.le]

lemma Admissible.positive {w : ℝ → ℝ} (hw : Admissible w) : 0 < massConst w := by
  obtain ⟨x,hx⟩ := hw.nonzero
  have h0 : x ≠ 0 := by
    intro h
    obtain ⟨A,_,he⟩ := hw.decay
    exact hx (by simpa [h] using he x)
  have hi : Integrable (fun v => |v| * w v) := by
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw.nonneg _)] using hw.integrable.norm
  apply div_pos _ (by positivity)
  exact integral_pos_of_integrable_nonneg_nonzero
    (continuous_id.abs.mul hw.continuous) hi (fun v => mul_nonneg (abs_nonneg _) (hw.nonneg _))
    (mul_ne_zero (abs_ne_zero.mpr h0) hx)




/-! ## Decay of the shifted test away from the real axis -/

def laplace (F : ℝ → ℂ) (z : ℂ) := ∫ v : ℝ, F v * Complex.exp (v*z)

lemma laplace_parts {F : ℝ → ℂ} (hc : ContDiff ℝ ∞ F) (hf : HasCompactSupport F) (z : ℂ) :
    laplace F z * z = -laplace (deriv F) z := by
  let g := fun v : ℝ => Complex.exp (v*z)
  have hg : Continuous g := by unfold g; fun_prop
  have hd (v : ℝ) : HasDerivAt g (g v * z) v := by
    have h : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 v := Complex.ofRealCLM.hasDerivAt
    simpa only [one_mul] using (h.mul_const z).cexp
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := F) (u' := deriv F) (v := g) (v' := fun v => g v * z)
    (fun x _ => ((contDiff_infty_iff_deriv.mp hc).1 x).hasDerivAt)
    (fun x _ => hd x)
    ((hc.continuous.mul (hg.mul continuous_const)).integrable_of_hasCompactSupport hf.mul_right)
    ((((contDiff_infty_iff_deriv.mp hc).2.continuous).mul hg).integrable_of_hasCompactSupport
      hf.deriv.mul_right)
    ((hc.continuous.mul hg).integrable_of_hasCompactSupport hf.mul_right)
  simp_rw [← mul_assoc,integral_mul_const] at h
  exact h

def lOne (F : ℝ → ℂ) := ∫ v, ‖F v‖

lemma laplace_bound {F : ℝ → ℂ} {b : ℝ} (hc : Continuous F)
    (hf : tsupport F ⊆ Set.Icc (-b) b) (z : ℂ) :
    ‖laplace F z‖ ≤ lOne F * exp (b * |z.re|) := by
  have hs : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc (Set.Subset.trans subset_closure hf)
  unfold lOne
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hc.integrable_of_hasCompactSupport hs).norm.mul_const _)
  filter_upwards with v
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  by_cases hv : F v = 0
  · simp [hv]
  have h := abs_le.mpr (hf (subset_closure (show v ∈ Function.support F from hv)))
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact exp_le_exp.mpr ((le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)))

lemma laplace_decay {F : ℝ → ℂ} {b : ℝ} (hc : ContDiff ℝ ∞ F)
    (hf : tsupport F ⊆ Set.Icc (-b) b) (z : ℂ) :
    ‖laplace F z‖ * (1 + ‖z‖^2) ≤
      (lOne F + lOne (deriv (deriv F))) * exp (b * |z.re|) := by
  have hs : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc (Set.Subset.trans subset_closure hf)
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  have he : laplace F z * z * z = laplace (deriv (deriv F)) z := by
    rw [laplace_parts hc hs,neg_mul,laplace_parts hd hs.deriv,neg_neg]
  rw [mul_add,mul_one,sq,← mul_assoc,← norm_mul,← norm_mul,he,add_mul]
  exact add_le_add (laplace_bound hc.continuous hf z) (laplace_bound hdd.continuous
    (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hf)) z)


def shift (F : ℝ → ℂ) (T d a : ℝ) :=
  laplace F (↑(2*log T:ℝ) * (d + Complex.I*a))

def shiftSize (F : ℝ → ℂ) := lOne F + lOne (deriv (deriv F))

lemma shiftSize_nonneg (F : ℝ → ℂ) : 0 ≤ shiftSize F :=
  add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

lemma shift_decay {F : ℝ → ℂ} {b T : ℝ} (hc : ContDiff ℝ ∞ F)
    (hf : tsupport F ⊆ Set.Icc (-b) b) (ht : 1 < log T) (hp : 0 < T) (d a : ℝ) :
    ‖shift F T d a‖ ≤ shiftSize F * T^(2*b*|d|) * bump a := by
  let u := (↑(2*log T:ℝ):ℂ) * (d + Complex.I*a)
  have hre : u.re = 2*log T*d := by simp [u,Complex.mul_re]
  have him : u.im = 2*log T*a := by simp [u,Complex.mul_im]
  have ha : |a| ≤ ‖u‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm u)
    rw [him,abs_mul,abs_of_pos (by linarith : 0 < 2*log T)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  have hu := laplace_decay hc hf u
  rw [hre,abs_mul,abs_of_pos (by linarith : 0 < 2*log T),
    show b * (2*log T*|d|) = log T * (2*b*|d|) by ring,← rpow_def_of_pos hp] at hu
  rw [bump,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_trans _ hu
  change ‖laplace F u‖ * _ ≤ _
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs a,abs_nonneg a]) (norm_nonneg _)

/-- Signed distance from the line for the real part and both translates
of the ordinate for the imaginary part. -/
def pair (F : ℝ → ℂ) (T t d y : ℝ) := shift F T d (y-t) + shift F T d (y+t)

def pole (F : ℝ → ℂ) (T t : ℝ) := pair F T t (1/2) 0 + pair F T t (-(1/2)) 0

def zeroTerms (F : ℝ → ℂ) (z : Zeros) (d γ : ℝ → ℕ → ℝ) (T t : ℝ) :=
  ∑ i ∈ z.ids T, pair F T t (d T i) (γ T i)

/-- Truncated shifted explicit formula. The error allows the gamma term,
higher prime powers and zeros past the height cutoff. The sign of each
zero's displacement is retained in the evaluations. -/
def TruncatedFormula (F : ℝ → ℂ) (z : Zeros) (d γ : ℝ → ℕ → ℝ) (b : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
    (∀ i ∈ z.ids T, |d T i| = z.beta T i - 1/2) ∧
    ∀ t : ℝ, |t| ≤ T * log T ^ 2 →
      ‖2 * primePoly F b T t + zeroTerms F z d γ T t - pole F T t‖ ≤ A * log T ^ 2

lemma pair_bound {F : ℝ → ℂ} {b T : ℝ} (hc : ContDiff ℝ ∞ F)
    (hf : tsupport F ⊆ Set.Icc (-b) b) (ht : 1 < log T) (hp : 0 < T) (t d y : ℝ) :
    ‖pair F T t d y‖ ≤ shiftSize F * T^(2*b*|d|) * (bump (t-y) + bump (t+y)) := by
  have he : bump (y-t) = bump (t-y) := by unfold bump; rw [sub_sq_comm]
  have hu := (norm_add_le _ _).trans (add_le_add (shift_decay hc hf ht hp d (y-t))
    (shift_decay hc hf ht hp d (y+t)))
  rw [he,add_comm y t,← mul_add] at hu
  simpa only [pair,add_comm y t] using hu


theorem shifted_formula_bound {F : ℝ → ℂ} {b : ℝ} {z : Zeros} {d γ : ℝ → ℕ → ℝ}
    (hc : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hg : TruncatedFormula F z d γ b) : ShiftedFormulaBound z γ b F := by
  obtain ⟨A,ha,h⟩ := hg
  have hc0 := shiftSize_nonneg F
  refine ⟨A + 4*shiftSize F,by positivity,?_⟩
  filter_upwards [h,tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop (0:ℝ)] with T hT ht hp
  intro t hu
  have hzero : ‖zeroTerms F z d γ T t‖ ≤ shiftSize F * profile z γ b T t := by
    unfold zeroTerms profile
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    have hi' := pair_bound hc hf ht hp t (d T i) (γ T i)
    rw [hT.1 i hi,mul_assoc] at hi'
    exact hi'
  have hpole : ‖pole F T t‖ ≤ 4*shiftSize F*(T^b * bump t) := by
    have h1 := pair_bound hc hf ht hp t (1/2) 0
    have h2 := pair_bound hc hf ht hp t (-(1/2)) 0
    have h3 := (norm_add_le _ _).trans (add_le_add h1 h2)
    rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2),show 2*b*(1/2) = b by ring,
      sub_zero,add_zero] at h3
    exact h3.trans (le_of_eq (by ring))
  let S := primePoly F b T t
  let Z := zeroTerms F z d γ T t
  let P := pole F T t
  have he : 2 * ‖S‖ ≤ A * log T ^ 2 + 4*shiftSize F*(T^b * bump t) +
      shiftSize F * profile z γ b T t := by
    calc
      _ = ‖(2*S+Z-P)+P-Z‖ := by rw [sub_add_cancel,add_sub_cancel_right,norm_mul]; simp
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (hT.2 t hu) hpole)) hzero)
  change ‖S‖ ≤ _
  have hZ := profile_nonneg z γ b T t hp
  have ht' : 0 ≤ T^b * bump t := mul_nonneg (by positivity) (bump_pos _).le
  linarith only [he,norm_nonneg S,mul_nonneg ha.le hZ,mul_nonneg hc0 hZ,
    mul_nonneg ha.le ht',mul_nonneg hc0 (sq_nonneg (log T))]


/-! ## Support and final reduction -/

def radius (M : ℕ) : ℝ := 2 - 2 / (2*(M:ℝ)+1)

lemma support_margin {F : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hs : tsupport F ⊆ Set.Ioo (-r) r) :
    ∃ b : ℝ, 0 < b ∧ b < r ∧ tsupport F ⊆ Set.Icc (-b) b := by
  have hc : IsCompact (tsupport F) := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) (hs.trans Set.Ioo_subset_Icc_self)
  rcases (tsupport F).eq_empty_or_nonempty with h|h
  · exact ⟨r/2,by linarith,by linarith,by simp [h]⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn h (continuous_abs.continuousOn)
  have hxr := abs_lt.mpr (hs hx)
  refine ⟨(|x|+r)/2,by positivity,by linarith, fun y hy => abs_le.mp ?_⟩
  exact (hm hy).trans (by linarith)

/-- Remaining analytic hypotheses. The two explicit formulas are required
for any strictly smaller closed interval covering the Fourier support. -/
structure AnalyticData (s : Spectrum) (h : ℂ → ℂ) (F : ℝ → ℂ) (M : ℕ)
    (z : Zeros) (d γ : ℝ → ℕ → ℝ) : Prop where
  admissible : Admissible (window h)
  weyl : WeylUpper s
  summable : SpectralSummability s (window h)
  trace_identity : TraceFormula s (window h) kl (osc (transform (window h)))
  fourier : Moments (transform (window h)) M
  reciprocal : WeightControl (zetaWeight (window h))
  ingham : Ingham z
  formulas : ∀ b : ℝ, 0 < b → b < radius M → tsupport F ⊆ Set.Icc (-b) b →
    TruncatedFormula F z d γ b ∧ ExplicitFormula s F b

variable {s : Spectrum} {h : ℂ → ℂ} {F : ℝ → ℂ} {M : ℕ} {z : Zeros}
    {d γ : ℝ → ℕ → ℝ}

theorem denominator_nonzero (hm : 4 ≤ M) (a : AnalyticData s h F M z d γ) :
    ∀ᶠ T : ℝ in atTop, trace s (window h) T 1 ≠ 0 := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hd : KernelBound (osc (transform (window h))) M :=
    oscillatory_bound (by omega) a.fourier
  have he := mass_limit a.admissible.integrable a.reciprocal hm' kl_bound hd a.trace_identity
  have hn := Complex.ofReal_ne_zero.mpr a.admissible.positive.ne'
  filter_upwards [he.eventually (eventually_ne_nhds hn)] with T ht
  intro ht'
  exact ht (by rw [ht',zero_div])

/-- The harmonic one-level density as T tends to infinity through odd
integers, conditional on AnalyticData. No critical-line hypothesis. -/
theorem harmonic_density (hm : 4 ≤ M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (a : AnalyticData s h F M z d γ) :
    Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
      atTop (𝓝 (F 0 + test F 0 / 2)) := by
  have hr : 0 < radius M := by
    have hm' : (4:ℝ) ≤ M := by exact_mod_cast hm
    unfold radius
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨b,hb,hr',hf⟩ := support_margin hr hs
  obtain ⟨hz,hu⟩ := a.formulas b hb hr' hf
  apply theorem12_reduction (K := kl) (D := osc (transform (window h)))
    (z := z) (γ := γ) hm hb hr' hc hf
  exact {
    window_bound := a.admissible.decay
    integrable := a.admissible.integrable
    positive := a.admissible.positive
    weyl := a.weyl
    summable := a.summable
    kuznetsov := a.trace_identity
    kloosterman := kl_bound
    kernel := oscillatory_bound (by omega) a.fourier
    reciprocal := a.reciprocal
    shifted := shifted_formula_bound hc hf hz
    ingham := a.ingham
    explicit_formula := hu
    primes := square_correction (hc.of_le (by simp)) he hb hf
  }

#print axioms square_correction
#print axioms shifted_formula_bound
#print axioms denominator_nonzero
#print axioms harmonic_density

end Maass.Density
