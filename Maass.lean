import Maass.Bessel

/-!
# Counterexamples for arXiv 1301.5702v2

The statements concerning the same weight are assembled at the end.
The companion file Maass/Bessel.lean treats Lemma 3.7 independently.
No claim about the truth of the density theorem is needed.
-/

/-!
## The test weight and the Fourier support conditions

A compactly supported smooth bump provides an actual test weight. Paley–Wiener
is expressed on the Fourier side, by exhibiting a compactly supported smooth
Schwartz preimage. We also check the support of the forward transform.
-/
noncomputable section
open Real Filter Topology MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff Convolution Pointwise ComplexConjugate
namespace Maass

def Band (r : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ b : 𝓢(ℝ, ℂ), Function.support b ⊆ Set.Icc (-r) r ∧ ∀ x, 𝓕 b x = f x

lemma Band.mul {r s : ℝ} {f g : ℝ → ℂ} (hf : Band r f) (hg : Band s g) :
    Band (r+s) (fun x => f x * g x) := by
  obtain ⟨b,hb,hfb⟩ := hf
  obtain ⟨d,hd,hgd⟩ := hg
  let B := ContinuousLinearMap.mul ℂ ℂ
  refine ⟨SchwartzMap.convolution B b d, ?_, ?_⟩
  · intro x hx
    rw [Function.mem_support, SchwartzMap.convolution_apply] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := MeasureTheory.support_convolution_subset B
      (f := ⇑b) (g := ⇑d) (μ := volume) (show x ∈ Function.support (⇑b ⋆[B] ⇑d) from hx)
    obtain ⟨a,a'⟩ := hb hu
    obtain ⟨c,c'⟩ := hd hv
    constructor <;> linarith
  · intro x
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply, hfb, hgd]
    rfl

lemma Band.times_x {r : ℝ} {f : ℝ → ℂ} (hf : Band r f) :
    Band r (fun x => (x:ℂ) * f x) := by
  obtain ⟨b,hb,hfb⟩ := hf
  let D := SchwartzMap.derivCLM ℂ ℂ b
  let z : ℂ := 2 * π * Complex.I
  have hz : z ≠ 0 := by
    unfold z
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨z⁻¹ • D, ?_, ?_⟩
  · intro x hx
    apply closure_minimal hb isClosed_Icc
    apply support_deriv_subset (f := ⇑b)
    contrapose! hx
    simp only [Function.mem_support, ne_eq, not_not] at *
    simp [D, SchwartzMap.derivCLM_apply, hx]
  · intro x
    rw [fourier_smul, SchwartzMap.smul_apply, SchwartzMap.fourier_coe]
    change z⁻¹ • (𝓕 (deriv ⇑b) x) = _
    rw [Real.fourier_deriv b.integrable b.differentiable D.integrable, ← SchwartzMap.fourier_coe]
    simp only [hfb, smul_eq_mul]
    change z⁻¹ * (z * x * f x) = _
    field_simp

lemma Band.times_pow {r : ℝ} {f : ℝ → ℂ} (hf : Band r f) (m : ℕ) :
    Band r (fun x => (x:ℂ)^m * f x) := by
  induction m with
  | zero => simpa using hf
  | succ m ih => simpa only [pow_succ', mul_assoc] using ih.times_x

lemma Band.spectrum {r : ℝ} {f : ℝ → ℂ} (hf : Band r f) :
    ContDiff ℝ ∞ (𝓕 f) ∧ tsupport (𝓕 f) ⊆ Set.Icc (-r) r := by
  obtain ⟨b,hb,hfb⟩ := hf
  have he : 𝓕 f = fun x => b (-x) := by
    funext x
    rw [← neg_neg x, ← Real.fourierInv_eq_fourier_neg, ← funext hfb,
      ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq, neg_neg]
  rw [he]
  refine ⟨(b.smooth ⊤).comp contDiff_id.neg, closure_minimal ?_ isClosed_Icc⟩
  intro x hx
  have h := hb (show -x ∈ Function.support b from hx)
  constructor <;> linarith [h.1,h.2]

def bump : ContDiffBump (0:ℝ) := ⟨1/64,1/32,by norm_num,by norm_num⟩
def base (x : ℝ) : ℂ := ↑(bump.normed volume x)

def spec : 𝓢(ℝ, ℂ) :=
  ((bump.hasCompactSupport_normed (μ := volume)).comp_left
    (show Complex.ofReal (0:ℝ) = 0 by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (bump.contDiff_normed (μ := volume)))

lemma base_even (x : ℝ) : base (-x) = base x := by
  simp [base, ContDiffBump.normed_neg]

lemma spec_support : Function.support spec ⊆ Set.Icc (-(1/32)) (1/32) := by
  intro x hx
  change base x ≠ 0 at hx
  have hh : x ∈ Function.support (bump.normed volume) := Complex.ofReal_ne_zero.mp hx
  rw [bump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  change |x| < 1/32 at hh
  exact abs_le.mp hh.le

lemma base_ft_even (x : ℝ) : 𝓕 base (-x) = 𝓕 base x := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_neg_eq_self]
  simp [base_even]

lemma base_real (x : ℝ) : ↑(𝓕 base x).re = 𝓕 base x := by
  rw [← Complex.conj_eq_iff_re]
  nth_rw 2 [← base_ft_even x]
  rw [Real.fourier_eq', Real.fourier_eq']
  erw [← integral_conj (𝕜 := ℂ) (μ := (volume : Measure ℝ))]
  simp [smul_eq_mul, ← Complex.exp_conj, base, map_ofNat]
  rfl

def kernel (x : ℝ) : ℝ := (𝓕 base x).re

lemma kernel_zero : kernel 0 = 1 := by
  simp [kernel, Real.fourier_eq', base, integral_complex_ofReal, bump.integral_normed]

lemma kernel_smooth : ContDiff ℝ ∞ kernel := by
  exact Complex.reCLM.contDiff.comp ((𝓕 spec).smooth ⊤)

lemma kernel_band : Band (1/32) (fun x => (kernel x:ℂ)) := by
  refine ⟨spec, spec_support, fun x => ?_⟩
  rw [SchwartzMap.fourier_coe]
  exact (base_real x).symm

def rootWeight (x : ℝ) : ℝ := x^4 * kernel x ^ 2
def weight (x : ℝ) : ℝ := x^8 * kernel x ^ 4

lemma root_band : Band (1/16) (fun x => (rootWeight x:ℂ)) := by
  convert (kernel_band.mul kernel_band).times_pow 4 using 1
  · norm_num
  · ext x
    simp [rootWeight, sq]

lemma weight_eq (x : ℝ) : weight x = rootWeight x ^ 2 := by
  unfold weight rootWeight
  ring

lemma weight_band : Band (1/8) (fun x => (weight x:ℂ)) := by
  convert root_band.mul root_band using 1
  · norm_num
  · ext x
    simp [weight_eq, sq]


/-- Express a zero of order exactly eight by a smooth local unit factor.
The support statement uses the closure of the nonzero set. -/
def TestWeight (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ h ∧ Function.Even h ∧
  (∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ 0 < f 0 ∧ ∀ x, h x = x^8 * f x) ∧
  (∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Function.Even v ∧ (∀ x, 0 ≤ v x) ∧
    Band (1/16) (fun x => (v x : ℂ)) ∧ ∀ x, h x = v x ^ 2) ∧
  ContDiff ℝ ∞ (𝓕 (fun x => (h x : ℂ))) ∧
  tsupport (𝓕 (fun x => (h x : ℂ))) ⊆ Set.Ioo (-(1/4)) (1/4)

lemma weight_ok : TestWeight weight := by
  have hs := kernel_smooth
  have he : Function.Even kernel := fun x => by simp [kernel, base_ft_even]
  refine ⟨(contDiff_id.pow 8).mul (hs.pow 4), ?_,
    ⟨fun x => kernel x ^ 4, hs.pow 4, by simp [kernel_zero], fun _ => rfl⟩,
    ⟨rootWeight, (contDiff_id.pow 4).mul (hs.pow 2), ?_, ?_, root_band, weight_eq⟩,
    weight_band.spectrum.1, weight_band.spectrum.2.trans ?_⟩
  · intro x
    simp [weight, he x]
    left; ring
  · intro x
    simp [rootWeight, he x]
    left; ring
  · intro x
    unfold rootWeight
    positivity
  · intro x hx
    constructor <;> linarith [hx.1,hx.2]

lemma kernel_one_pos : 0 < kernel 1 := by
  let b := bump.normed volume
  have hi : Integrable (fun x : ℝ =>
      Complex.exp (↑(-2 * π * inner ℝ x (1:ℝ)) * Complex.I) • base x) := by
    apply (bump.integrable_normed (μ := volume)).mono'
    · unfold base
      have hco := bump.continuous_normed (μ := volume)
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    filter_upwards with x
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp [base, abs_of_nonneg (bump.nonneg_normed (μ := volume) x)]
  unfold kernel
  rw [Real.fourier_eq']
  change 0 < RCLike.re (∫ x : ℝ, Complex.exp (↑(-2 * π * inner ℝ x (1:ℝ)) * Complex.I) • base x)
  erw [← integral_re hi]
  have hb : Integrable b := bump.integrable_normed
  apply lt_of_lt_of_le (b := ∫ x : ℝ, (1/2:ℝ) * b x)
  · rw [integral_const_mul, show ∫ x, b x = 1 from bump.integral_normed]
    norm_num
  apply integral_mono (hb.const_mul _) hi.re
  intro x
  simp only [RCLike.re_to_complex, smul_eq_mul, base, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re,
    show inner ℝ x (1:ℝ) = x by change 1*x = x; ring]
  by_cases h : b x = 0
  · simp [← show b x = bump.normed volume x from rfl,h]
  have hx : x ∈ Function.support (bump.normed volume) := h
  rw [bump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  change |x| < 1/32 at hx
  apply mul_le_mul_of_nonneg_right _ (bump.nonneg_normed (μ := volume) x)
  rw [← cos_pi_div_three, ← cos_abs (-2 * π * x)]
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
  rw [abs_mul,abs_mul,abs_of_pos pi_pos,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [pi_pos]

lemma weight_one : 0 < weight 1 := by
  have := kernel_one_pos
  unfold weight
  positivity


def samples (h : ℝ → ℝ) (k : ℕ) := ((k+1:ℕ):ℝ)^2 * h (k+1:ℕ)

lemma weight_summable : Summable fun k => |samples weight k| := by
  obtain ⟨b,_,hb⟩ := weight_band
  obtain ⟨C,hC,h⟩ := (𝓕 b).decay 4 0
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply Summable.of_nonneg_of_le (fun k => abs_nonneg _) _ (hs.mul_left C)
  intro k
  have he := h ((k+1:ℕ):ℝ)
  rw [norm_iteratedFDeriv_zero,hb, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _)] at he
  rw [samples,abs_mul,abs_of_nonneg (sq_nonneg _)]
  field_simp
  linarith


lemma Band.sub {r : ℝ} {f g : ℝ → ℂ} (hf : Band r f) (hg : Band r g) :
    Band r (fun x => f x - g x) := by
  obtain ⟨b,hb,hfb⟩ := hf
  obtain ⟨d,hd,hgd⟩ := hg
  refine ⟨b-d,?_,?_⟩
  · intro x hx
    by_contra he
    have hb' : b x = 0 := by by_contra h; exact he (hb h)
    have hd' : d x = 0 := by by_contra h; exact he (hd h)
    exact hx (by simp [hb',hd'])
  · intro x
    change fourierCLM ℂ 𝓢(ℝ,ℂ) (b - d) x = _
    rw [map_sub,SchwartzMap.sub_apply]
    exact congrArg₂ (· - ·) (hfb x) (hgd x)

/-- The pole assertion after (1.17) needs a nonvanishing qualification. -/
lemma cancellable : ∃ h, TestWeight h ∧ h 1 = 0 := by
  let r := fun x : ℝ => (x^2-1)^2 * rootWeight x
  let h := fun x : ℝ => r x ^ 2
  have hr : Band (1/16) (fun x => (r x:ℂ)) := by
    have a := (root_band.times_pow 2).sub root_band
    convert (a.times_pow 2).sub a using 1
    funext x
    simp only [r,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  have hh : Band (1/8) (fun x => (h x:ℂ)) := by
    convert hr.mul hr using 1
    · norm_num
    · funext x; simp [h,sq]
  have he : Function.Even r := by
    intro x
    simp only [r,rootWeight,kernel,base_ft_even]
    ring
  have hs := kernel_smooth
  have hd : ContDiff ℝ ∞ r := by unfold r rootWeight; fun_prop
  refine ⟨h,⟨hd.pow 2,fun x => by simp [h,he x],?_,⟨r,hd,he,?_,hr,fun x => rfl⟩,
    hh.spectrum.1,hh.spectrum.2.trans ?_⟩,by simp [h,r]⟩
  · refine ⟨fun x => (x^2-1)^4 * kernel x ^ 4,by fun_prop,by norm_num [kernel_zero],?_⟩
    intro x
    unfold h r rootWeight
    ring
  · intro x
    unfold r rootWeight
    positivity
  · intro x hx
    constructor <;> linarith [hx.1,hx.2]

end Maass

end

/-!
## Lemma 3.6, parts (2), (3) and (4)

The three derivative sums of (3.19). We keep the exponential and all signed
indices. A block of n positive indices suffices when T = 12n+1.
-/
noncomputable section
open scoped ContDiff
open Real Filter Topology Finset
namespace Maass

def q (h : ℝ → ℝ) (x : ℝ) := x^2 * (if x > 0 then 1 else if x < 0 then -1 else 0) * h x

/-- Peel off a power without dividing by x. -/
private lemma jet (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hp : 0 < f 0)
    (j m : ℕ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ 0 < u 0 ∧
      ∀ x, iteratedDeriv j (fun t => t^(m+j) * f t) x = x^m * u x := by
  induction j generalizing m with
  | zero => exact ⟨f, hf, hp, by simp⟩
  | succ j ih =>
    obtain ⟨u,hu,h0,he⟩ := ih (m+1)
    refine ⟨fun x => (m+1 : ℝ) * u x + x * deriv u x, ?_, ?_, ?_⟩
    · exact (contDiff_const.mul hu).add (contDiff_id.mul (ContDiff.deriv' (n := ∞) (by simpa using hu : ContDiff ℝ (∞ + 1) u)))
    · simp only [zero_mul, add_zero]
      positivity
    · intro x
      rw [iteratedDeriv_succ, show m + (j+1) = m+1+j by omega, funext he]
      have hd := ((hasDerivAt_pow (m+1) x).mul ((hu.differentiable (by simp) x).hasDerivAt))
      rw [show deriv (fun x => x^(m+1) * u x) x = _ from hd.deriv]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

lemma lower_jet (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hp : 0 < f 0)
    (j m : ℕ) (hm : m + j = 10) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ →
      c * x^m ≤ iteratedDeriv j (q (fun t => t^8 * f t)) x := by
  obtain ⟨u,hu,h0,he⟩ := jet f hf hp j m
  have hnear : ∀ᶠ x in 𝓝 (0:ℝ), u 0 / 2 < u x :=
    hu.continuous.continuousAt.eventually (lt_mem_nhds (by linarith : u 0 / 2 < u 0))
  obtain ⟨δ,hd,hd'⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨u 0 / 2, δ, by positivity, hd, ?_⟩
  intro x hx hδ
  have hg : q (fun t => t^8 * f t) =ᶠ[𝓝 x] (fun t => t^(m+j) * f t) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    simp [q, ht, hm]
    ring
  rw [hg.iteratedDeriv_eq j, he, mul_comm (u 0 / 2)]
  exact mul_le_mul_of_nonneg_left (hd' (by simpa [Real.dist_eq,abs_of_pos hx] using hδ)).le
    (by positivity)


def grid (T : ℕ) := Icc (-((T / 2 : ℕ) : ℤ)) ((T / 2 : ℕ) : ℤ)
def block (n : ℕ) := Ioc (2 * (n : ℤ)) (3 * (n : ℤ))
def angle (T : ℕ) (a : ℤ) : ℝ := π * a / T

lemma block_card (n : ℕ) : (block n).card = n := by
  simp [block, Int.card_Ioc]
  omega

lemma block_sub (n : ℕ) : block n ⊆ grid (12*n+1) := by
  intro a ha
  simp [block,grid] at *
  omega

lemma grid_angle {n : ℕ} {a : ℤ} (ha : a ∈ grid (12*n+1)) :
    -(π/2) < angle (12*n+1) a ∧ angle (12*n+1) a < π/2 := by
  simp [grid] at ha
  have h1 : -(6 * (n:ℝ)) ≤ (a:ℝ) := by exact_mod_cast (by omega : -(6*(n:ℤ)) ≤ a)
  have h2 : (a:ℝ) ≤ 6 * n := by exact_mod_cast (by omega : a ≤ 6*(n:ℤ))
  unfold angle
  push_cast
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith [Real.pi_pos]

lemma block_angle {n : ℕ} {a : ℤ} (ha : a ∈ block n) :
    1/2 ≤ sin (angle (12*n+1) a) ∧ 1/2 ≤ cos (angle (12*n+1) a) := by
  have hg := grid_angle (block_sub n ha)
  simp [block] at ha
  have h1 : 2 * (n:ℝ) + 1 ≤ (a:ℝ) := by exact_mod_cast (by omega : 2*(n:ℤ)+1 ≤ a)
  have h2 : (a:ℝ) ≤ 3 * n := by exact_mod_cast (by omega : a ≤ 3*(n:ℤ))
  have hb : π/6 ≤ angle (12*n+1) a ∧ angle (12*n+1) a ≤ π/3 := by
    unfold angle
    push_cast
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> nlinarith [Real.pi_pos, mul_nonneg pi_pos.le (Nat.cast_nonneg (α:=ℝ) n)]
  constructor
  · rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hg.2.le hb.1
  · rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [hb.1,pi_pos]) (by linarith [pi_pos]) hb.2


def oscillation (Y u : ℝ) : ℂ := Complex.exp ((↑(2*π*Y*sin u) : ℂ) * Complex.I)
def amp (j : ℕ) (u : ℝ) : ℝ :=
  if j = 2 then sin u else if j = 3 then cos u else sin u ^ 2
def direction (j : ℕ) : ℂ →L[ℝ] ℝ := if j = 2 then Complex.imCLM else Complex.reCLM
def proj (j : ℕ) (u : ℝ) := direction j (oscillation (1/6) u) * amp j u

lemma proj_eq (j : ℕ) (u : ℝ) :
    proj j u = (if j = 2 then sin (π/3*sin u) else cos (π/3*sin u)) * amp j u := by
  unfold proj direction oscillation
  rw [show (2:ℝ)*π*(1/6) = π/3 by ring]
  split <;> simp only [Complex.imCLM_apply, Complex.reCLM_apply, Complex.exp_re, Complex.exp_im,
    Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re, neg_zero, exp_zero, one_mul]

lemma phase_cos (u : ℝ) : 1/2 ≤ cos (π/3 * sin u) := by
  rw [← cos_pi_div_three, ← cos_abs (π/3 * sin u)]
  refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ?_
  rw [abs_mul, abs_of_pos (show 0 < π/3 by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

lemma proj_nonneg (j : ℕ) (u : ℝ) (hc : 0 < cos u) : 0 ≤ proj j u := by
  rw [proj_eq]
  unfold amp
  split
  · rcases le_total 0 (sin u) with h|h
    · exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [sin_le_one u, pi_pos])) h
    · exact mul_nonneg_of_nonpos_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
        (by nlinarith [neg_one_le_sin u, pi_pos])) h
  · have h := phase_cos u
    split <;> nlinarith [mul_nonneg (show 0 ≤ cos (π/3*sin u) by linarith) (sq_nonneg (sin u))]

lemma proj_lower (j : ℕ) (u : ℝ) (hs : 1/2 ≤ sin u) (hc : 1/2 ≤ cos u) :
    1/8 ≤ proj j u := by
  rw [proj_eq]
  have hp : 1/2 ≤ sin (π/3*sin u) := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by nlinarith [sin_le_one u,pi_pos]) (by nlinarith [pi_pos])
  have h := phase_cos u
  unfold amp
  split
  · nlinarith
  · split
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ sin u ^ 2 - 1/4 by nlinarith)]


def factor (j : ℕ) (Y : ℝ) := if j = 4 then Y^2 else Y
def arg (Y u T : ℝ) := π * Y * cos u / T

/-- Real scalar multiplication puts the prefactor inside the sum. -/
def term (h : ℝ → ℝ) (j T : ℕ) (Y u : ℝ) : ℂ :=
  (factor j Y / (T:ℝ)^(j-1) * amp j u * iteratedDeriv j (q h) (arg Y u T)) •
    oscillation Y u

def A (h : ℝ → ℝ) (j T : ℕ) (Y : ℝ) : ℂ :=
  ∑ a ∈ grid T, term h j T Y (angle T a)

def Estimate (h : ℝ → ℝ) (j k d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ T : ℕ, N ≤ T → 1 < T → Odd T →
    ∀ Y : ℝ, 0 < Y → Y ≤ (T:ℝ)/(2*π) → ‖A h j T Y‖ ≤ C * Y^k / (T:ℝ)^d

lemma project_term (h : ℝ → ℝ) (j T : ℕ) (u : ℝ) :
    direction j (term h j T (1/6) u) = factor j (1/6) / (T:ℝ)^(j-1) * proj j u *
      iteratedDeriv j (q h) (arg (1/6) u T) := by
  rw [term, map_smul, smul_eq_mul, proj]
  ring

lemma project_le (z : ℂ) (j : ℕ) : direction j z ≤ ‖z‖ := by
  unfold direction
  split
  · exact (le_abs_self z.im).trans (Complex.abs_im_le_norm _)
  · exact (le_abs_self z.re).trans (Complex.abs_re_le_norm _)

lemma fp (j : ℕ) : 0 < factor j (1/6) := by unfold factor; split <;> norm_num

lemma project_bound (h : ℝ → ℝ) (j m n : ℕ) (hm : j-1+m = 9)
    (c δ : ℝ) (hc : 0 < c) (ht : π/6 < δ * ((12*n+1:ℕ):ℝ))
    (hd : ∀ x : ℝ, 0 < x → x < δ → c * x^m ≤ iteratedDeriv j (q h) x) :
    (n:ℝ) * (factor j (1/6) * (1/8) * c * (π/12)^m) ≤
      ‖A h j (12*n+1) (1/6)‖ * ((12*n+1:ℕ):ℝ)^9 := by
  let T := 12*n+1
  have hT : (0:ℝ) < T := by unfold T; positivity
  have ha (a : ℤ) (ha : a ∈ grid T) :
      c * (arg (1/6) (angle T a) T)^m ≤ iteratedDeriv j (q h) (arg (1/6) (angle T a) T) ∧
      0 < arg (1/6) (angle T a) T := by
    have hc' := cos_pos_of_mem_Ioo (grid_angle ha)
    have hpos : 0 < arg (1/6) (angle T a) T := by unfold arg; positivity
    refine ⟨hd _ hpos ?_, hpos⟩
    unfold arg
    rw [div_lt_iff₀ hT]
    change π/6 < δ * (T:ℝ) at ht
    nlinarith [cos_le_one (angle T a), pi_pos]
  apply le_trans _ (mul_le_mul_of_nonneg_right (project_le _ j) (by positivity))
  rw [A, map_sum, sum_mul]
  let z : ℤ → ℝ := fun a => direction j (term h j T (1/6) (angle T a)) * (T:ℝ)^9
  apply le_trans (b := ∑ a ∈ block n, z a)
  · nth_rw 1 [← block_card n]
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro a ham
    obtain ⟨hder, hx⟩ := ha a (block_sub n ham)
    obtain ⟨hs,hc'⟩ := block_angle ham
    have ha' : π/12 / T ≤ arg (1/6) (angle T a) T := by
      apply div_le_div_of_nonneg_right _ hT.le
      change 1/2 ≤ cos (angle T a) at hc'
      nlinarith [pi_pos]
    have hpow := pow_le_pow_left₀ (by positivity) ha' m
    have hproj := proj_lower j (angle T a) hs hc'
    have hf := fp j
    unfold z
    rw [project_term]
    calc
      _ = factor j (1/6) / (T:ℝ)^(j-1) * (1/8) * (c * (π/12/T)^m) * (T:ℝ)^9 := by
        rw [← hm, pow_add, div_pow (π/12)]
        field_simp
      _ ≤ _ := by
        have hproj' : 0 ≤ proj j (angle T a) := by linarith
        have hlo := (mul_le_mul_of_nonneg_left hpow hc.le).trans hder
        gcongr
  · apply sum_le_sum_of_subset_of_nonneg (block_sub n)
    intro a ham _
    obtain ⟨hder,hx⟩ := ha a ham
    have hd' := le_trans (by positivity : (0:ℝ) ≤ c * _^m) hder
    have hf := fp j
    have hp := proj_nonneg j _ (cos_pos_of_mem_Ioo (grid_angle ham))
    unfold z
    rw [project_term]
    positivity


theorem refute (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hp : 0 < f 0)
    (j m k d : ℕ) (hj : 2 ≤ j) (hm : m+j = 10) (hd : 9 ≤ d) :
    ¬ Estimate (fun t => t^8 * f t) j k d := by
  rintro ⟨C,hC,N,hN⟩
  obtain ⟨c,δ,hc,hδ,hder⟩ := lower_jet f hf hp j m hm
  let K := factor j (1/6) * (1/8) * c * (π/12)^m
  have hK : 0 < K := by have := fp j; unfold K; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max (N:ℝ) π) (max (π/6/δ) (C*(1/6)^k/K)))
  simp only [max_lt_iff] at hn
  have hnN : N < n := by exact_mod_cast hn.1.1
  let T := 12*n+1
  have hT : n < T := by unfold T; omega
  have ht : (n:ℝ) < T := by exact_mod_cast hT
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have htδ : π/6 < δ * (T:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp (hn.2.1.trans ht)
  have hlo := project_bound _ j m n (by omega) c δ hc htδ hder
  have hu := hN T (by omega) (by omega) ⟨6*n, by unfold T; omega⟩ (1/6) (by norm_num)
    ((le_div_iff₀ (by positivity)).mpr (by linarith [hn.1.2,pi_pos]))
  have hmul := (le_div_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one ht') d)).mp hu
  exact (not_lt.mpr (hlo.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht' hd)
    (norm_nonneg _)).trans hmul))) ((div_lt_iff₀ hK).mp hn.2.2)

theorem three_failures (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hp : 0 < f 0) :
    let h := fun t => t^8 * f t
    ¬ Estimate h 2 5 9 ∧ ¬ Estimate h 3 5 10 ∧ ¬ Estimate h 4 6 11 := by
  exact ⟨refute f hf hp 2 8 5 9 (by decide) rfl le_rfl,
    refute f hf hp 3 7 5 10 (by decide) rfl (by decide),
    refute f hf hp 4 6 6 11 (by decide) rfl (by decide)⟩

end Maass

end

/-!
## Proposition 3.3, local residue at −ikT
 The residue multiplier in (3.3), computed as a punctured limit.
The numerator factor F can contain both J and the analytic weight.
No contour shift is assumed. -/
noncomputable section
open Filter Topology Real Complex
namespace Maass

def pole (T k : ℕ) : ℂ := -(k * T * I : ℂ)
def den (T : ℕ) (z : ℂ) : ℂ := Complex.cosh (π*z) * Complex.sinh (π*z/T)

lemma trig_at (n : ℕ) :
    Complex.cosh (-(n * π * I : ℂ)) = (-1)^n ∧
    Complex.sinh (-(n * π * I : ℂ)) = 0 := by
  rw [Complex.cosh_neg,Complex.cosh_mul_I,Complex.sinh_neg,Complex.sinh_mul_I,
    Complex.sin_nat_mul_pi,zero_mul,neg_zero]
  refine ⟨?_,rfl⟩
  exact_mod_cast Real.cos_nat_mul_pi n

lemma den_deriv {T : ℕ} (hT : Odd T) (k : ℕ) :
    den T (pole T k) = 0 ∧ HasDerivAt (den T) ((π:ℂ)/T) (pole T k) := by
  have ht : (T:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by obtain ⟨u,hu⟩ := hT; omega)
  have h1 : (π:ℂ)*pole T k = -((↑(k*T:ℕ):ℂ)*π*I) := by
    unfold pole; push_cast; ring
  have h2 : (π:ℂ)*pole T k/T = -(k*π*I:ℂ) := by
    unfold pole; field_simp
  constructor
  · rw [den,h2,(trig_at k).2,mul_zero]
  have h := (hasDerivAt_id' (pole T k)).const_mul (π:ℂ)
  have d := ((Complex.hasDerivAt_cosh _).comp (pole T k) h).mul
    ((Complex.hasDerivAt_sinh _).comp (pole T k) (h.div_const (T:ℂ)))
  simp only [Function.comp_apply,h2] at d
  simp only [h1,(trig_at k).2,(trig_at k).1,(trig_at (k*T)).1,mul_zero,zero_add,mul_one,
    pow_mul', hT.neg_one_pow] at d
  convert d using 1
  rw [← mul_assoc,← mul_pow]
  simp

def integrand (T : ℕ) (F : ℂ → ℂ) (z : ℂ) := z^2 * F z / T / den T z

theorem clockwise {T : ℕ} (hT : Odd T) (k : ℕ) (F : ℂ → ℂ)
    (hF : ContinuousAt F (pole T k)) :
    Tendsto (fun z => (-2*π*I)*(z - pole T k)*integrand T F z) (𝓝[≠] (pole T k))
      (𝓝 (2*I*T^2*k^2*F (pole T k))) := by
  obtain ⟨h0,hd⟩ := den_deriv hT k
  have ht : (T:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by obtain ⟨u,hu⟩ := hT; omega)
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hnum : ContinuousAt (fun z => (-2*π*I)*(z^2 * F z/T)) (pole T k) := by fun_prop
  have hl := (hnum.tendsto.mono_left nhdsWithin_le_nhds).div hd.tendsto_slope (div_ne_zero hπ ht)
  have he : (-2*π*I)*(pole T k ^ 2 * F (pole T k)/T) / ((π:ℂ)/T) =
      2*I*T^2*k^2*F (pole T k) := by
    generalize F (pole T k) = y
    unfold pole
    rw [neg_sq,mul_pow,I_sq]
    field_simp
  rw [← he]
  apply hl.congr'
  filter_upwards with z
  simp only [Pi.div_apply, slope_def_field, h0, sub_zero, integrand, div_eq_mul_inv, mul_inv_rev,
    inv_inv]
  ring

def multiplier (T k : ℕ) : ℂ := 2*I*T^2*k^2

/-- No absolute c₂ has the printed dependence even at the first pole. -/
lemma multiplier_false :
    ¬ ∃ c : ℂ, ∀ T : ℕ, 1 < T → Odd T → multiplier T 1 = c*T*(-1)^1*1^2 := by
  rintro ⟨c,h⟩
  have h3 := congrArg Complex.im (h 3 (by decide) (by decide))
  have h5 := congrArg Complex.im (h 5 (by decide) (by decide))
  norm_num [multiplier,Complex.mul_im,Complex.mul_re] at h3 h5
  linarith

end Maass

end

/-!
## Proposition 3.3, a Laplace transform of the error sum
 A Laplace test for the purported exponentially small remainder in (3.3).
For even integer order we use the cosine integral definition. -/
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace Maass

namespace Laplace

def w (a θ : ℝ) := a / (a^2 + sin θ ^ 2)
def mode (n : ℕ) (θ : ℝ) := cos (2 * n * θ)
def K (a : ℝ) (n : ℕ) :=
  ∫ θ in Ioc (0:ℝ) π, w a θ * mode n θ
def J (n : ℕ) (x : ℝ) :=
  (∫ θ in Ioc (0:ℝ) π, mode n θ * cos (x * sin θ)) / π

lemma inner {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ x in Ioi (0:ℝ), exp (-a*x) * cos (x*u)) = a / (a^2 + u^2) := by
  let z := -(a:ℂ) + u * Complex.I
  have hz : z.re < 0 := by simp [z,ha]
  have h := integral_re (integrableOn_exp_mul_complex_Ioi hz 0)
  erw [integral_exp_mul_complex_Ioi hz] at h
  simpa [RCLike.re_to_complex, Complex.exp_re, z, Complex.div_re, Complex.normSq_apply,
    sq, mul_comm u, mul_comm a] using h

lemma int_w {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun θ => w a θ * mode n θ) (Ioc 0 π) := by
  apply Continuous.integrableOn_Ioc
  unfold w mode
  fun_prop (disch := intro x; positivity)

lemma transform {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ x in Ioi (0:ℝ), exp (-a*x) * J n x) = K a n / π := by
  let F (x θ : ℝ) := exp (-a*x) * (mode n θ * cos (x * sin θ))
  have h1 : Integrable (fun x => exp (-a*x)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith) _
  have h2 : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioc (0:ℝ) π)) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 π))) := by
    apply (h1.mul_prod h2).mono'
    · unfold F mode
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    filter_upwards with p
    simp only [Function.uncurry, F, Real.norm_eq_abs,
      abs_mul, abs_of_pos (exp_pos _), mode]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _)
  simp only [J, ← mul_div_assoc, integral_div, ← integral_const_mul]
  change (∫ x in Ioi (0:ℝ), ∫ θ in Ioc (0:ℝ) π, F x θ) / π = _
  rw [integral_integral_swap hF]
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  unfold F
  simp_rw [mul_left_comm (exp _) (mode n θ), integral_const_mul, inner ha, w, mul_comm (mode n θ)]

lemma moment (n : ℕ) : (∫ θ in Ioc (0:ℝ) π, mode (n+1) θ) = 0 := by
  rw [← intervalIntegral.integral_of_le pi_pos.le]
  unfold mode
  rw [intervalIntegral.integral_comp_mul_left Real.cos (by positivity), integral_cos,
    mul_zero, sin_zero, show 2*((n+1:ℕ):ℝ) = ((2*(n+1):ℕ):ℝ) by push_cast; rfl, sin_nat_mul_pi]
  simp

lemma recK {a : ℝ} (ha : 0 < a) (n : ℕ) :
    K a (n+2) + K a n = (4*a^2 + 2) * K a (n+1) := by
  unfold K
  have hm : IntegrableOn (mode (n+1)) (Ioc 0 π) := by
    apply Continuous.integrableOn_Ioc
    unfold mode
    fun_prop
  rw [← integral_add (int_w ha _) (int_w ha _)]
  nth_rw 1 [← sub_zero ((4*a^2+2)*_)]
  have hz : (0:ℝ) = 4*a * ∫ θ in Ioc (0:ℝ) π, mode (n+1) θ := by rw [moment,mul_zero]
  conv_rhs => rhs; rw [hz]
  rw [ ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((int_w ha _).const_mul _) (hm.const_mul _)]
  apply integral_congr_ae
  filter_upwards with θ
  have he : mode (n+2) θ + mode n θ = 2 * mode (n+1) θ * (1 - 2*sin θ ^ 2) := by
    unfold mode
    rw [cos_add_cos]
    push_cast
    rw [show (2*((n:ℝ)+2)*θ+2*n*θ)/2 = 2*(n+1:ℝ)*θ by ring,
      show (2*((n:ℝ)+2)*θ-2*n*θ)/2 = 2*θ by ring, cos_two_mul,
      show 2*cos θ^2 - 1 = 1 - 2*sin θ^2 by linarith [sin_sq_add_cos_sq θ]]
  rw [← mul_add, he]
  unfold w
  have hd : 0 < a^2 + sin θ ^ 2 := by positivity
  field_simp
  ring


lemma boundedK {a : ℝ} (ha : 0 < a) (n : ℕ) : |K a n| ≤ K a 0 := by
  apply le_trans abs_integral_le_integral_abs
  apply integral_mono (int_w ha n).abs (int_w ha 0)
  intro θ
  have hw : 0 ≤ w a θ := by unfold w; positivity
  simp only [mode, Nat.cast_zero,mul_zero,zero_mul,cos_zero,mul_one,abs_mul,abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw (abs_cos_le_one _)

lemma lowerK {a : ℝ} (ha : 0 < a) : a / (a^2+1) ≤ K a 0 / π := by
  rw [le_div_iff₀ pi_pos,mul_comm]
  have h : π * (a/(a^2+1)) = ∫ _ in Ioc (0:ℝ) π, a/(a^2+1) := by
    simp [Measure.real,Real.volume_Ioc,pi_pos.le]
  rw [h]
  apply setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc])) (int_w ha 0)
    measurableSet_Ioc
  intro θ _
  simp only [mode, Nat.cast_zero,mul_zero,zero_mul,cos_zero,mul_one,w]
  exact div_le_div_of_nonneg_left ha.le (by positivity)
    (by nlinarith [sin_sq_add_cos_sq θ,sq_nonneg (cos θ)])

lemma geometric {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hq' : q < 1)
    (eqn : q*(4*a^2+2) = 1 + q^2) (m : ℕ) :
    K a m = q^m * K a 0 := by
  have step (l : ℕ) : K a (l+1) - q*K a l = 0 := by
    have rel (n : ℕ) : K a (n+1) - q*K a n = q * (K a (n+2) - q*K a (n+1)) := by
      linear_combination -q * recK ha n - K a (n+1) * eqn
    have iter (n : ℕ) : K a (l+1) - q*K a l =
        q^n * (K a (l+n+1) - q*K a (l+n)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ih,rel (l+n),pow_succ, mul_assoc, ← Nat.add_assoc]
    have ht : Tendsto (fun n : ℕ => q^n * (K a 0 + q * K a 0)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const
        (K a 0 + q * K a 0)
    apply abs_nonpos_iff.mp
    apply ge_of_tendsto ht
    filter_upwards with n
    rw [iter n,abs_mul,abs_of_pos (pow_pos hq n)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_of_pos hq]
    exact add_le_add (boundedK ha _) (mul_le_mul_of_nonneg_left (boundedK ha _) hq.le)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sub_eq_zero.mp (step m),ih,pow_succ']
    ring

lemma Jbound (n : ℕ) (x : ℝ) : |J n x| ≤ 1 := by
  rw [J, abs_div, abs_of_pos pi_pos, div_le_iff₀ pi_pos,one_mul,
    ← intervalIntegral.integral_of_le pi_pos.le, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := π) (f := fun θ => mode n θ * cos (x * sin θ))
    (C := 1) (by
      intro θ _
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _))
  simpa [abs_of_pos pi_pos] using h

lemma Jcont (n : ℕ) : Continuous (J n) := by
  unfold J
  simp_rw [← integral_Icc_eq_integral_Ioc]
  apply Continuous.div_const
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  unfold mode
  fun_prop

def sumJ (b : ℕ → ℝ) (T : ℕ) (x : ℝ) :=
  ∑' k : ℕ, b k * J (T*(k+1)) x

def gen (b : ℕ → ℝ) (u : ℝ) := ∑' k : ℕ, b k * u^k

lemma chooseD (b : ℕ → ℝ) (hs : Summable fun k => |b k|) (hb : b 0 ≠ 0) :
    ∃ D : ℝ, 1 ≤ D ∧ gen b (exp (-(2*D))) ≠ 0 := by
  have hc : ContinuousOn (gen b) (Icc (-1) 1) := by
    refine continuousOn_tsum ?_ hs ?_
    · intro i; fun_prop
    intro n x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx))
  have h0 : gen b 0 = b 0 := by
    unfold gen
    rw [tsum_eq_single 0] <;> simp_all
  have hl : Tendsto (fun D : ℝ => exp (-(2*D))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
  have hne := ((hc.continuousAt (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0)
    (by norm_num : (0:ℝ) < 1))).tendsto.comp hl).eventually
      (eventually_ne_nhds (show gen b 0 ≠ 0 by rwa [h0]))
  exact ((eventually_ge_atTop (1:ℝ)).and hne).exists

lemma laplace_sum (b : ℕ → ℝ) (hs : Summable fun k => |b k|) (T : ℕ)
    {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hq' : q < 1)
    (eqn : q*(4*a^2+2) = 1 + q^2) :
    (∫ x in Ioi (0:ℝ), exp (-a*x) * sumJ b T x) =
      gen b (q^T) * q^T * (K a 0 / π) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let F (k : ℕ) (x : ℝ) := exp (-a*x) * (b k * J (T*(k+1)) x)
  have hi : Integrable (fun x => exp (-a*x)) μ := integrableOn_exp_mul_Ioi (by linarith) _
  have hB (k : ℕ) : ∀ᵐ x ∂μ, ‖F k x‖ ≤ exp (-a*x)*|b k| := by
    filter_upwards with x
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Jbound _ _))
      (exp_pos _).le
  have hF (k : ℕ) : Integrable (F k) μ := by
    apply (hi.mul_const _).mono' _ (hB k)
    have h := Jcont (T*(k+1))
    unfold F
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  have hs' : Summable (fun k => ∫ x, ‖F k x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) _
      (hs.mul_left (∫ x, exp (-a*x) ∂μ))
    intro k
    rw [← integral_mul_const]
    exact integral_mono_ae (hF k).norm (hi.mul_const _) (hB k)
  simp only [sumJ, ← tsum_mul_left]
  rw [← (hasSum_integral_of_summable_integral_norm hF hs').tsum_eq]
  unfold gen
  rw [← tsum_mul_right, ← tsum_mul_right]
  apply tsum_congr
  intro k
  unfold F μ
  simp_rw [mul_left_comm (exp _) (b k), integral_const_mul, transform ha]
  rw [geometric ha hq hq' eqn (T*(k+1)), pow_mul, pow_succ]
  ring


lemma laplace_small (f : ℝ → ℝ) {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hf : ∀ x : ℝ, 0 < x → |f x| ≤ L*x) :
    |∫ x in Ioi (0:ℝ), exp (-a*x) * f x| ≤ 4*L/a^2 := by
  have hi : Integrable (fun x => exp (-(a/2)*x)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith) _
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le (hi.const_mul (2*L/a)) ?_)
  · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(a/2) < 0)]
    simp
    field_simp
    linarith
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left (hf x hx) (exp_pos _).le)
  have hx' : a*x/2 ≤ exp (a*x/2) := by linarith [add_one_le_exp (a*x/2)]
  calc
    _ = (2*L/a*exp (-a*x)) * (a*x/2) := by field_simp
    _ ≤ (2*L/a*exp (-a*x)) * exp (a*x/2) := mul_le_mul_of_nonneg_left hx' (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show -a*x+a*x/2 = -(a/2)*x by ring]

lemma root (z : ℝ) : exp (-(2*z)) * (4*sinh z ^ 2 + 2) = 1 + exp (-(2*z))^2 := by
  rw [two_mul, exp_neg, exp_add, sinh_eq, exp_neg]
  field_simp
  ring

def Small (b : ℕ → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, ∀ T : ℕ, N ≤ T → 1 < T → Odd T →
    ∀ X : ℝ, 0 < X → |sumJ b T X| ≤ C * exp (-(c*T)) * X

theorem no_exp (b : ℕ → ℝ) (hs : Summable fun k => |b k|) (hb : b 0 ≠ 0) : ¬ Small b := by
  rintro ⟨C,c,hC,hc,N,h⟩
  obtain ⟨D,hD,hn⟩ := chooseD b hs hb
  let u := exp (-(2*D))
  let R := |gen b u * u| / (sinh D ^ 2 + 1)
  have hu : 0 < u := exp_pos _
  have hR : 0 < R := div_pos (abs_pos.mpr (mul_ne_zero hn hu.ne')) (by positivity)
  have bound (T : ℕ) (hN : N ≤ T) (ht : 1 < T) (ho : Odd T) :
      R ≤ 4*C * (T:ℝ)^3 * exp (-(c*T)) := by
    have ht1 : 1 < (T:ℝ) := by exact_mod_cast ht
    have ht0 : 0 < (T:ℝ) := by linarith
    let z := D/T
    have hz : 0 < z := div_pos (by linarith) ht0
    let a := sinh z
    have ha : 0 < a := sinh_pos_iff.mpr hz
    have hq : exp (-(2*z)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hqT : exp (-(2*z)) ^ T = u := by
      rw [← exp_nat_mul]
      unfold u z
      congr 1
      field_simp
    have hl := laplace_small (sumJ b T) ha (by positivity : 0 ≤ C*exp (-(c*T))) (h T hN ht ho)
    rw [laplace_sum b hs T ha (exp_pos _) hq (root z), hqT, abs_mul,
      abs_of_nonneg (le_trans (by positivity) (lowerK ha))] at hl
    have hlow := (mul_le_mul_of_nonneg_left (lowerK ha) (abs_nonneg (gen b u * u))).trans hl
    have h1 : 1/(T:ℝ) ≤ a := (div_le_div_of_nonneg_right hD ht0.le).trans
      (self_le_sinh_iff.mpr hz.le)
    have h2 : a ≤ sinh D := sinh_le_sinh.mpr (div_le_self (by linarith) ht1.le)
    have h3 : |gen b u * u| * (1/(T:ℝ) / (sinh D ^ 2 + 1)) ≤
        4 * (C * exp (-(c*T))) / (1/(T:ℝ))^2 := by
      apply le_trans _ (hlow.trans _)
      · gcongr
      · gcongr
    unfold R
    field_simp at h3 ⊢
    linarith
  have hg : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have hh : Tendsto (fun n : ℕ => c*((2*n+1:ℕ):ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hg).const_mul_atTop hc
  have hv := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hh).const_mul (4*C/c^3)
  apply hR.not_ge
  rw [← mul_zero (4*C/c^3)]
  apply ge_of_tendsto hv
  filter_upwards [hg.eventually (eventually_ge_atTop N), hg.eventually (eventually_gt_atTop 1)]
    with n hN ht
  apply (bound (2*n+1) hN ht ⟨n,rfl⟩).trans
  simp only [Function.comp_apply]
  field_simp
  linarith

end Laplace

end Maass

end

/-!
## Equation (3.12), the linear coefficient at zero
 A local test of (3.12). Read the real parts of the two sides and group
orders n and -n. Only order one survives on dividing by X and sending X to zero.
We use the ordinary integer Bessel power series. -/
noncomputable section
open Real Filter Topology Set
namespace Maass.Pairing

def coefficient (n m : ℕ) (x : ℝ) :=
  (-1:ℝ)^m * (x/2)^(2*m) / ((m.factorial:ℝ) * ((n+1+m).factorial:ℝ))

def core (n : ℕ) (x : ℝ) := ∑' m, coefficient n m x

/-- Order n+1. -/
def J (n : ℕ) (x : ℝ) := (x/2)^(n+1) * core n x

def expansion (b : ℕ → ℝ) (x : ℝ) := ∑' n, b n * J n x

lemma core_bound (n m : ℕ) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    ‖coefficient n m x‖ ≤ (1/4:ℝ)^m := by
  rw [coefficient,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_pow,pow_mul]
  have ha : 1 ≤ (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hb : 1 ≤ ((n+1+m).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+1+m)
  apply le_trans (div_le_self (by positivity) ((one_le_mul_of_one_le_of_one_le ha hb).trans
    (le_abs_self _)))
  exact pow_le_pow_left₀ (sq_nonneg _) (by rw [sq_abs]; nlinarith [hx.1,hx.2]) _

lemma expansion_limit (b : ℕ → ℝ) {C : ℝ} (hb : ∀ n, |b n| ≤ C) :
    Tendsto (fun x => expansion b x / x) (𝓝[>] 0) (𝓝 (b 0 / 2)) := by
  let S := Icc (-1:ℝ) 1
  have hc := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))
  have h1 (n : ℕ) : ContinuousOn (core n) S := by
    refine continuousOn_tsum ?_ hc.summable (core_bound n)
    intro m
    unfold coefficient
    fun_prop
  have h2 (n : ℕ) (x : ℝ) (hx : x ∈ S) : ‖core n x‖ ≤ 2 := by
    have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg _)
      (fun i => core_bound n i x hx) hc.summable
    refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum
      (fun i => core_bound n i x hx) hc.summable).trans ?_)
    rw [hc.tsum_eq]; norm_num
  let G (x : ℝ) := ∑' n, b n * (x/2)^n * core n x / 2
  have hG : ContinuousOn G S := by
    refine continuousOn_tsum ?_ ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left C) ?_
    · intro n
      exact ((continuousOn_const.mul (by fun_prop)).mul (h1 n)).div_const _
    intro n x hx
    rw [norm_div,norm_mul,norm_mul,norm_pow,Real.norm_eq_abs (b n),Real.norm_eq_abs (x/2),
      Real.norm_eq_abs (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
    have ha : |x/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hp : 0 ≤ C := le_trans (abs_nonneg _) (hb 0)
    apply le_trans (b := C * (1/2:ℝ)^n * 2 / 2)
    · gcongr
      · exact hb n
      · exact h2 n x hx
    · linarith
  have h0 : G 0 = b 0 / 2 := by
    have he : core 0 0 = 1 := by
      unfold core
      rw [tsum_eq_single 0]
      · simp [coefficient]
      · intro m hm
        simp [coefficient,hm]
    unfold G
    rw [tsum_eq_single 0]
    · simp [he]
    · intro n hn
      simp [hn]
  rw [← h0]
  apply (tendsto_nhdsWithin_of_tendsto_nhds
    (hG.continuousAt (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ)<1)))).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  unfold G expansion
  rw [← tsum_div_const]
  apply tsum_congr
  intro n
  rw [J,pow_succ]
  field_simp

def coeff (T : ℕ) (v : ℝ → ℝ) (n : ℕ) :=
  T * (∑ a ∈ Finset.Icc (-((T/2:ℕ):ℤ)) ((T/2:ℕ):ℤ),
    cos (π * (n+1:ℝ) * a / T)) * v ((n+1:ℝ)/(2*T))

def pos (T : ℕ) (v : ℝ → ℝ) (n : ℕ) :=
  if 2*T ∣ n+1 then 0 else coeff T v n

/-- Group n+1 with -(n+1). The two signs come from g and the
integer-order reflection rule. Include the printed extra subtraction. -/
def rhs (T : ℕ) (v : ℝ → ℝ) (n : ℕ) :=
  (1 - (-1:ℝ)^(n+1)) * coeff T v n -
    if 2*T ∣ n+1 then 2 * (T:ℝ)^2 * v ((n+1:ℝ)/(2*T)) else 0

theorem half_false (T : ℕ) (ho : Odd T) (ht : 1 < T) (v : ℝ → ℝ)
    {C : ℝ} (hv : ∀ x, |v x| ≤ C) (h1 : 0 < v (1/(2*T))) :
    ¬ ∀ x : ℝ, 0 < x → x ≤ T → expansion (pos T v) x / 2 = expansion (rhs T v) x := by
  have hp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  let s := Finset.Icc (-((T/2:ℕ):ℤ)) ((T/2:ℕ):ℤ)
  let M := T * (s.card:ℝ) * C
  have hc : 0 ≤ C := (abs_nonneg _).trans (hv 0)
  have hm : 0 ≤ M := by unfold M; positivity
  have bound (n : ℕ) : |coeff T v n| ≤ M := by
    rw [coeff,abs_mul,abs_mul,abs_of_pos hp]
    apply mul_le_mul _ (hv _) (abs_nonneg _) (by positivity)
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    simpa [s] using Finset.sum_le_sum (s:=s) (fun a _ =>
      abs_cos_le_one (π * (n+1:ℝ) * (a:ℤ) / T))
  have hP (n : ℕ) : |pos T v n| ≤ M := by
    unfold pos
    split <;> simp [hm,bound]
  have hV (n : ℕ) : |rhs T v n| ≤ 2*M + 2*(T:ℝ)^2*C := by
    unfold rhs
    apply le_trans (abs_sub _ _)
    apply add_le_add
    · rw [abs_mul]
      apply mul_le_mul _ (bound _) (abs_nonneg _) (by norm_num)
      apply le_trans (abs_sub _ _)
      simp; norm_num
    · split
      · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(T:ℝ)^2)]
        exact mul_le_mul_of_nonneg_left (hv _) (by positivity)
      · rw [abs_zero]; positivity
  have hfirst : 0 < coeff T v 0 := by
    simp only [coeff,Nat.cast_zero,zero_add,mul_one]
    apply mul_pos _ h1
    apply mul_pos hp
    refine Finset.sum_pos ?_ ⟨0,by simp; omega⟩
    intro a ha
    obtain ⟨u,hu⟩ := ho
    simp only [Finset.mem_Icc] at ha
    have h2 : -(T:ℝ) < 2*a := by exact_mod_cast (show -(T:ℤ) < 2*a by omega)
    have h3 : 2*(a:ℝ) < T := by exact_mod_cast (show 2*a < (T:ℤ) by omega)
    apply cos_pos_of_mem_Ioo
    rw [Set.mem_Ioo,lt_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> nlinarith [pi_pos]
  intro h
  have hl := (expansion_limit _ hP).div_const 2
  have he : pos T v 0 / 2 / 2 = rhs T v 0 / 2 := by
    apply tendsto_nhds_unique_of_eventuallyEq hl (expansion_limit _ hV)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with x hx hxt
    rw [← h x hx hxt.le]
    ring
  have hd : ¬ 2*T ∣ 1 := by rw [Nat.dvd_one]; omega
  simp [pos,rhs,hd] at he
  linarith

end Maass.Pairing

end

/-!
## Trace hypotheses, normalization, Taylor expansion and the prime split
 Separate checks of the hypotheses, Fourier normalization and elementary
steps used in the proof. -/
noncomputable section
open Real Filter Topology MeasureTheory Set
namespace Maass

/-- The strip in Theorem 2.3 with ε = 1/2 allows H ≡ 1. -/
theorem constant_admitted :
    ∃ H : ℂ → ℂ, Function.Even H ∧ Differentiable ℂ H ∧
      (∀ z : ℂ, |z.im| < 1 → ‖H z‖ ≤ 2 / (1 + z.im^2)) ∧
      ¬ Integrable (fun r : ℝ => r * (H r).re * tanh (π*r)) := by
  refine ⟨fun _ => 1,fun _ => rfl,differentiable_const _,?_,?_⟩
  · intro z hz
    rw [norm_one, le_div_iff₀ (by positivity)]
    nlinarith [sq_abs z.im,abs_nonneg z.im]
  intro hi
  have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioi 2) := by
    apply (hi.integrableOn (s := Ioi 2)).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 2 < r := hr
    have hp : 3 < π*r := by nlinarith [Real.pi_gt_three]
    have he := Real.add_one_le_exp (π*r)
    have hne : exp (-(π*r)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hl : 1/2 ≤ tanh (π*r) := by
      rw [tanh_eq_sinh_div_cosh,le_div_iff₀ (cosh_pos _),sinh_eq,cosh_eq]
      linarith
    simp only [norm_one,Complex.one_re,mul_one]
    nlinarith
  simp [integrableOn_const_iff,Real.volume_Ioi] at hc

lemma coefficient_scale (T : ℝ) (ht : 1 < T) :
    2 / log T ≠ 2 / log (T^2) := by
  rw [Real.log_pow]
  push_cast
  have := Real.log_pos ht
  intro h
  field_simp at h
  linarith

lemma normalization (t : ℝ) (ht : 0 < t) :
    1 < cosh (π*t) / cosh t := by
  rw [one_lt_div (cosh_pos _),cosh_lt_cosh,abs_of_pos ht,abs_of_pos (mul_pos pi_pos ht)]
  nlinarith [Real.pi_gt_three]

lemma fourier_variable :
    ¬ ∀ x y : ℝ, 0 < y →
      Complex.exp (↑(2*π*y)*Complex.I) = Complex.exp (↑(2*π*x)*Complex.I) := by
  intro h
  have e := h 0 (1/2) (by norm_num)
  rw [show (2:ℝ)*π*(1/2) = π by ring,Complex.exp_pi_mul_I] at e
  norm_num at e

/-- This tests the size of the continuous coefficient, not the oscillatory integral. -/
lemma no_pointwise_prime_saving :
    ¬ ∃ C : ℝ, ∀ p : ℕ, p.Prime → ∀ t : ℝ, |2*cos (t*log p)| ≤ C/√p := by
  rintro ⟨C,h⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (C^2)
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes N
  have hs : C^2 < (p:ℝ) := hN.trans_le (by exact_mod_cast hp)
  have he := h p hpr 0
  rw [zero_mul,cos_zero,mul_one,abs_of_pos (by norm_num : (0:ℝ) < 2),
    le_div_iff₀ (sqrt_pos.mpr (by nlinarith))] at he
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p),Real.sqrt_nonneg (p:ℝ)]

/-- There are arbitrarily large odd T with a prime in the last range of (4.4)
whose Bessel argument at c=1 exceeds the ceiling of Proposition 3.1. -/
theorem split_fails (N : ℕ) : ∃ T p : ℕ, N < T ∧ Odd T ∧ Nat.Prime p ∧
    (p:ℝ) < (T:ℝ)^2 / (4*π^2) ∧ (T:ℝ) < 4*π*√p := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes ((N+1)^2)
  have hps : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
  have hs : (N:ℝ)+1 ≤ √p := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt hps.le]
    exact_mod_cast hp
  let x := π*√p
  have hx : (N:ℝ)+3 < x := by
    unfold x
    nlinarith [pi_gt_three, Nat.cast_nonneg (α := ℝ) N]
  let T := 2*(⌊x⌋₊+1)+1
  have h1 : 2*x < (T:ℝ) := by unfold T; push_cast; linarith [Nat.lt_floor_add_one x]
  have h2 : (T:ℝ) ≤ 2*x+3 := by
    unfold T; push_cast; linarith [Nat.floor_le (show 0 ≤ x by positivity)]
  refine ⟨T,p,?_,⟨⌊x⌋₊+1,rfl⟩,hpr,?_,?_⟩
  · exact_mod_cast (by linarith [Nat.cast_nonneg (α:=ℝ) N] : (N:ℝ) < T)
  · rw [lt_div_iff₀ (by positivity)]
    have he := pow_lt_pow_left₀ h1 (by unfold x; positivity) (by decide : 2 ≠ 0)
    unfold x at he
    rw [mul_pow,mul_pow,sq_sqrt hps.le] at he
    linarith
  · change (T:ℝ) < 4*π*√p
    unfold x at hx h2
    linarith [Nat.cast_nonneg (α:=ℝ) N]


/-- At t=1 in (3.16) put u=π/T. Keep even the more generous O(u^4) error. -/
def sineError (a u : ℝ) : ℝ :=
  sin (u+a) - (sin a + u*cos a - u^2*sin a - u^3*cos a)

lemma sineError_lower {a u : ℝ} (ha : 0 ≤ sin a) (hc : 0 ≤ cos a)
    (hu : 0 < u) (hu' : u ≤ 1) :
    u^2/2 * sin a + u^3/2 * cos a ≤ sineError a u := by
  have hb := neg_le_of_abs_le (Real.sin_bound (x := u) (by rwa [abs_of_pos hu]))
  rw [abs_of_pos hu] at hb
  have h1 : u^3/2 ≤ sin u - u + u^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hu' (show 0 ≤ u^3 by positivity),
      show 0 ≤ u^3 by positivity]
  have h2 : u^2/2 ≤ cos u - 1 + u^2 := by linarith [one_sub_sq_div_two_le_cos (x:=u)]
  rw [sineError,sin_add]
  linarith [mul_le_mul_of_nonneg_right h1 hc,mul_le_mul_of_nonneg_right h2 ha]

/-- Two exact counterexamples to a uniform Taylor remainder. We force
the quadratic error at α=2n+1 and the cubic error at α=0. -/
theorem taylor_fails (C : ℝ) (N : ℕ) :
    ∃ (T a : ℕ), N < T ∧ Odd T ∧ 2*a < T ∧
      C*(π/T)^4 < |sineError (π*a/T) (π/T)| ∧ C*(π/T)^4 < |sineError 0 (π/T)| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max (N:ℝ) π) (4*C*π))
  simp only [max_lt_iff] at hn
  let T := 12*n+1
  let a := 2*n+1
  have hN : N < n := by exact_mod_cast hn.1.1
  have ht : (n:ℝ) < T := by exact_mod_cast (show n < T by unfold T; omega)
  have ht0 : 0 < (T:ℝ) := by linarith [pi_pos,hn.1.2]
  let u := π/T
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_iff₀ ht0).mpr (by linarith [hn.1.2])
  have hcu : C*u^4 < u^3/4 := by
    have h : 4*C*u < 1 := by
      unfold u
      rw [← mul_div_assoc,div_lt_iff₀ ht0]
      linarith [hn.2]
    nlinarith [mul_lt_mul_of_pos_right h (show 0 < u^3 by positivity)]
  let v := π*a/T
  have hav : π/6 ≤ v ∧ v ≤ π/2 := by
    unfold v
    rw [le_div_iff₀ ht0,div_le_iff₀ ht0]
    unfold a T
    push_cast
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    constructor <;> nlinarith [pi_pos]
  have hs : 1/2 ≤ sin v := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hav.2 hav.1
  have hc := Real.cos_nonneg_of_mem_Icc (show v ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos,hav.1],hav.2⟩)
  refine ⟨T,a,by unfold T; omega,⟨6*n,by unfold T; omega⟩,by unfold T a; omega,?_,?_⟩
  · have h := sineError_lower (a:=v) (by linarith) hc hu hu'
    apply lt_of_lt_of_le _ (le_abs_self _)
    change C*u^4 < sineError v u
    nlinarith [mul_nonneg (show 0 ≤ u^3 by positivity) hc,
      mul_le_mul_of_nonneg_left hs (sq_nonneg u),mul_le_mul_of_nonneg_left hu' (sq_nonneg u)]
  · have h := sineError_lower (a:=0) (by simp) (by simp) hu hu'
    simp only [sin_zero,cos_zero] at h
    apply lt_of_lt_of_le _ (le_abs_self _)
    change C*u^4 < sineError 0 u
    linarith [show 0 < u^3 by positivity]

end Maass

end

/-!
## Counterexamples for one admissible weight
-/

namespace Maass

theorem lemma36_false :
    ∃ h : ℝ → ℝ, TestWeight h ∧
      ¬ Estimate h 2 5 9 ∧ ¬ Estimate h 3 5 10 ∧ ¬ Estimate h 4 6 11 :=
  ⟨weight, weight_ok, three_failures (fun x => kernel x ^ 4)
    (kernel_smooth.pow 4) (by simp [kernel_zero])⟩

noncomputable def alternating (k : ℕ) := (-1:ℝ)^(k+1) * samples weight k

theorem signed_summable : Summable fun k => |alternating k| := by
  simpa [alternating, abs_mul] using weight_summable

theorem proposition33_error :
    ¬ Laplace.Small (samples weight) ∧ ¬ Laplace.Small alternating :=
  ⟨Laplace.no_exp _ weight_summable (by simpa [samples] using weight_one.ne'),
   Laplace.no_exp _ signed_summable (by simpa [alternating,samples] using weight_one.ne')⟩


open Real

/-- The two equalities in (3.3), with arbitrary functions for the left
side and the common first sum. If c₂ is nonzero they are incompatible. -/
theorem proposition33_incompatible (c₂ : ℂ) (hc : c₂ ≠ 0)
    (D first : ℕ → ℝ → ℂ) :
    ¬ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, ∀ T : ℕ, N ≤ T → 1 < T → Odd T →
      ∀ X : ℝ, 0 < X →
        D T X = first T X + c₂*T*Laplace.sumJ alternating T X ∧
        ‖D T X - first T X‖ ≤ C*exp (-(c*T))*X := by
  rintro ⟨C,c,hC,hc',N,h⟩
  have hp : 0 < ‖c₂‖ := norm_pos_iff.mpr hc
  apply proposition33_error.2
  refine ⟨C/‖c₂‖,c,by positivity,hc',N,?_⟩
  intro T hN ht ho X hx
  obtain ⟨he,hb⟩ := h T hN ht ho X hx
  rw [he,add_sub_cancel_left,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs] at hb
  have h1 : (1:ℝ) ≤ T := by exact_mod_cast ht.le
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp]
  refine le_trans ?_ hb
  rw [mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) h1) hp.le


open FourierTransform Filter Topology

theorem equation312_false :
    ∀ᶠ T : ℕ in atTop, Odd T →
      let v := fun x => x^2 * weight x
      ¬ ∀ x : ℝ, 0 < x → x ≤ T →
        Pairing.expansion (Pairing.pos T v) x / 2 = Pairing.expansion (Pairing.rhs T v) x := by
  obtain ⟨b,_,hb⟩ := weight_band.times_pow 2
  obtain ⟨C,_,h⟩ := (𝓕 b).decay 0 0
  have hu : Tendsto (fun T : ℕ => 1/(2*(T:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hn := (kernel_smooth.continuous.continuousAt.tendsto.comp hu).eventually
    (lt_mem_nhds (show 0 < kernel 0 by rw [kernel_zero]; norm_num))
  filter_upwards [hn, eventually_gt_atTop 1] with T hk ht
  intro ho
  apply Pairing.half_false T ho ht _ (C := C)
  · intro x
    have hx := h x
    simp only [norm_iteratedFDeriv_zero,hb,pow_zero,one_mul,← Complex.ofReal_pow,
      ← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs] at hx
    exact hx
  · change 0 < kernel (1/(2*(T:ℝ))) at hk
    have hp : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
    unfold weight
    positivity

end Maass

/-!
## Logical dependencies
-/

#print axioms Maass.cancellable
#print axioms Maass.lemma36_false
#print axioms Maass.Bessel.lemma37_false
#print axioms Maass.clockwise
#print axioms Maass.multiplier_false
#print axioms Maass.proposition33_error
#print axioms Maass.proposition33_incompatible
#print axioms Maass.equation312_false
#print axioms Maass.taylor_fails
#print axioms Maass.constant_admitted
#print axioms Maass.coefficient_scale
#print axioms Maass.normalization
#print axioms Maass.fourier_variable
#print axioms Maass.no_pointwise_prime_saving
#print axioms Maass.split_fails
