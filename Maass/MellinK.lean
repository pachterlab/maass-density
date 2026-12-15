/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
/-
Adapted from lean-DLMF on Lean 4.30.0-rc2. See THIRD_PARTY.md.
Use Schläfli's integral as the definition on the positive real axis.
-/
import Mathlib

noncomputable section
set_option autoImplicit false
open Complex MeasureTheory Set Filter
open scoped Real Topology
namespace Maass.MellinK

/-- Schläfli normalization of K on the positive real axis. -/
def besselK (ν : ℂ) (x : ℝ) : ℂ :=
  1 / 2 * ((x : ℂ) / 2) ^ ν *
    ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) - (x : ℂ)^2 / (4*t)) * (t : ℂ)^(-ν-1)

/-- The Gaussian moment `x^{s-1} e^{-b x²}` is integrable on `(0, ∞)` for `Re s > 0`, `b > 0`. -/
theorem BesselKMellin.integrableOn_gaussian {s : ℂ} (hs : 0 < s.re) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * exp (-(b * (x : ℂ) ^ 2))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := s.re - 1) (p := 2) (by linarith)
    (by norm_num) hb).mono' (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  have hx : 0 < x := hx
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, norm_exp, Real.rpow_two]
  simp [← ofReal_pow]

/-- The absolute Gaussian moment: `∫₀^∞ x^{Re s-1} e^{-b x²} dx = ½ b^{-Re s/2} Γ(Re s/2)`. -/
theorem BesselKMellin.norm_integral_gaussian {s : ℂ} (hs : 0 < s.re) {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in Ioi 0, ‖(x : ℂ) ^ (s - 1)‖ * ‖exp (-(b * (x : ℂ) ^ 2))‖ =
      b ^ (-s.re / 2) * (1 / 2) * Real.Gamma (s.re / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (q := s.re - 1) (p := 2) two_pos
    (by linarith) hb
  rw [show s.re - 1 + 1 = s.re by ring] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  rw [norm_cpow_eq_rpow_re_of_pos hx, norm_exp, Real.rpow_two]
  simp [← ofReal_pow]

/-- `(x²)^w = x^{2w}` for `x > 0`. -/
theorem BesselKMellin.ofReal_sq_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ((x ^ 2 : ℝ) : ℂ) ^ w = (x : ℂ) ^ (2 * w) := by
  have hl : (Complex.log x).im = 0 := by rw [← ofReal_log hx.le]; rfl
  rw [ofReal_pow, ← cpow_natCast, ← cpow_mul]
  · push_cast; ring_nf
  · simp [hl]; exact Real.pi_pos
  · simp [hl]; exact Real.pi_pos.le

/-- The complex Gaussian moment: `∫₀^∞ x^{s-1} e^{-b x²} dx = ½ b^{-s/2} Γ(s/2)` for
`Re s > 0`, `b > 0`. -/
theorem BesselKMellin.integral_gaussian {s : ℂ} (hs : 0 < s.re) {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (s - 1) * exp (-(b * (x : ℂ) ^ 2)) =
      (1 / (b : ℂ)) ^ (s / 2) * Gamma (s / 2) / 2 := by
  have hs2 : 0 < (s / 2).re := by simp; linarith
  have h := integral_comp_rpow_Ioi
    (fun y : ℝ => (1 / 2 : ℂ) * ((y : ℂ) ^ (s / 2 - 1) * exp (-(b * y)))) (p := 2) two_ne_zero
  erw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi hs2 hb] at h
  rw [show (1 / (b : ℂ)) ^ (s / 2) * Gamma (s / 2) / 2 = 1 / 2 *
      ((1 / (b:ℂ)) ^ (s / 2) * Gamma (s / 2)) by
    ring, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  dsimp only
  erw [abs_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
    BesselKMellin.ofReal_sq_cpow hx, real_smul]
  push_cast
  rw [show 2 * (s / 2 - 1) = (s - 1) - 1 by ring, cpow_sub _ _ hx0, cpow_one]
  field_simp
  rw [← cpow_natCast, ← cpow_add _ _ hx0]
  push_cast; ring_nf

/-- The integrand of the double integral behind 10.43.19, in the variables `(t, x)`. -/
def BesselKMellin.kernel (μ ν : ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) ^ (-ν - 1) * exp (-(p.1 : ℂ)) *
    ((p.2 : ℂ) ^ (μ + ν - 1) * exp (-(((1 / (4 * p.1) : ℝ) : ℂ) * (p.2 : ℂ) ^ 2)))

/-- The kernel is measurable. -/
theorem BesselKMellin.measurable_kernel (μ ν : ℂ) : Measurable (BesselKMellin.kernel μ ν) := by
  unfold BesselKMellin.kernel; fun_prop

/-- The inner (Gaussian) integral of the kernel in `x`. -/
theorem BesselKMellin.inner {μ ν : ℂ} (h : 0 < (μ + ν).re) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ in Ioi 0, BesselKMellin.kernel μ ν (t, x) =
      (4 : ℂ) ^ ((μ + ν) / 2) * Gamma ((μ + ν) / 2) / 2 *
        ((t : ℂ) ^ ((μ - ν) / 2 - 1) * exp (-(t : ℂ))) := by
  have hb : (0 : ℝ) < 1 / (4 * t) := by positivity
  simp only [BesselKMellin.kernel]
  erw [integral_const_mul, BesselKMellin.integral_gaussian h hb]
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have e1 : (1 / ((1 / (4 * t) : ℝ) : ℂ)) = ((4 : ℝ) : ℂ) * (t : ℂ) := by push_cast; field_simp
  rw [e1, mul_cpow_ofReal_nonneg (by norm_num) ht.le]
  have e2 : (t : ℂ) ^ (-ν - 1) * (t : ℂ) ^ ((μ + ν) / 2) = (t : ℂ) ^ ((μ - ν) / 2 - 1) := by
    rw [← cpow_add _ _ ht0]; ring_nf
  linear_combination ((4 : ℂ) ^ ((μ + ν) / 2) * Gamma ((μ + ν) / 2) / 2 * exp (-(t : ℂ))) * e2

/-- The inner integral of the absolute kernel in `x`. -/
theorem BesselKMellin.norm_inner {μ ν : ℂ} (h : 0 < (μ + ν).re) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ in Ioi 0, ‖BesselKMellin.kernel μ ν (t, x)‖ =
      (4 : ℝ) ^ ((μ + ν).re / 2) * (1 / 2) * Real.Gamma ((μ + ν).re / 2) *
        (Real.exp (-t) * t ^ ((μ.re - ν.re) / 2 - 1)) := by
  have hb : (0 : ℝ) < 1 / (4 * t) := by positivity
  simp only [BesselKMellin.kernel, norm_mul]
  rw [integral_const_mul, BesselKMellin.norm_integral_gaussian h hb,
      norm_cpow_eq_rpow_re_of_pos ht, norm_exp]
  simp only [neg_re, ofReal_re, sub_re, one_re]
  rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div, neg_neg,
    Real.mul_rpow (by norm_num) ht.le]
  have e : t ^ (-ν.re - 1) * t ^ ((μ + ν).re / 2) = t ^ ((μ.re - ν.re) / 2 - 1) := by
    rw [← Real.rpow_add ht]; congr 1; simp only [add_re]; ring
  linear_combination ((4 : ℝ) ^ ((μ + ν).re / 2) * (1 / 2) * Real.Gamma ((μ + ν).re / 2) *
    Real.exp (-t)) * e

/-- The kernel is integrable on `(0, ∞)²` when `|Re ν| < Re μ`. -/
theorem BesselKMellin.integrable_kernel {μ ν : ℂ} (h : |ν.re| < μ.re) :
    Integrable (BesselKMellin.kernel μ ν) ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioi (0 : ℝ)))) := by
  have h1 : 0 < (μ + ν).re := by simp only [add_re]; linarith [neg_abs_le ν.re]
  have h2 : 0 < (μ.re - ν.re) / 2 := by linarith [le_abs_self ν.re]
  refine (integrable_prod_iff
      (BesselKMellin.measurable_kernel μ ν).aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht : 0 < t := ht
    have hb : (0 : ℝ) < 1 / (4 * t) := by positivity
    simp only [BesselKMellin.kernel]
    exact (BesselKMellin.integrableOn_gaussian (s := μ + ν) h1 hb).const_mul _
  · refine IntegrableOn.congr_fun (((Real.GammaIntegral_convergent h2).const_mul
      ((4 : ℝ) ^ ((μ + ν).re / 2) * (1 / 2) * Real.Gamma ((μ + ν).re / 2)))) (fun t ht => ?_)
      measurableSet_Ioi
    exact (BesselKMellin.norm_inner h1 ht).symm

/-- Schläfli's form of `x^{μ-1} K_ν(x)` as an integral of the kernel. -/
theorem BesselKMellin.schlafli {μ ν : ℂ} {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (μ - 1) * besselK ν x =
      1 / 2 * (2 : ℂ) ^ (-ν) * ∫ t : ℝ in Ioi 0, BesselKMellin.kernel μ ν (t, x) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [besselK]
  have e1 : ((x : ℂ) / 2) ^ ν = (x : ℂ) ^ ν * (2 : ℂ) ^ (-ν) := by
    have e := mul_cpow_ofReal_nonneg (a := x/2) (b := 2) (by positivity) (by norm_num) ν
    rw [← ofReal_mul,div_mul_cancel₀ _ two_ne_zero,ofReal_div,ofReal_ofNat] at e
    rw [cpow_neg,e,mul_assoc,mul_inv_cancel₀ (cpow_ne_zero_iff.mpr (.inl two_ne_zero)),mul_one]
  have e2 : (∫ t : ℝ in Ioi 0, BesselKMellin.kernel μ ν (t, x)) = (x : ℂ) ^ (μ + ν - 1) *
      ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) - (x : ℂ) ^ 2 / (4 * t)) * (t : ℂ) ^ (-ν - 1) := by
    erw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have e : exp (-(t : ℂ) - (x : ℂ) ^ 2 / (4 * t)) =
        exp (-(t : ℂ)) * exp (-(((1 / (4 * t) : ℝ) : ℂ) * (x : ℂ) ^ 2)) := by
      rw [← exp_add]; congr 1; push_cast; field_simp; ring
    simp only [BesselKMellin.kernel]
    rw [e]; ring
  have e3 : (x : ℂ) ^ (μ - 1) * (x : ℂ) ^ ν = (x : ℂ) ^ (μ + ν - 1) := by
    rw [← cpow_add _ _ hx0]; ring_nf
  rw [e1, e2]
  linear_combination (1 / 2 * (2 : ℂ) ^ (-ν) *
    ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) - (x : ℂ) ^ 2 / (4 * t)) * (t : ℂ) ^ (-ν - 1)) * e3

/-- `∫₀^∞ t^{a-1} e^{-t} dt = Γ(a)` for `Re a > 0`. -/
theorem BesselKMellin.gamma_integral {a : ℂ} (ha : 0 < a.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * exp (-(t : ℂ)) = Gamma a := by
  have := integral_cpow_mul_exp_neg_mul_Ioi ha one_pos
  simpa using this

/-- **Mellin transform of `K_ν`** (DLMF 10.43.19): for `|Re ν| < Re μ`,
`∫₀^∞ t^{μ-1} K_ν(t) dt = 2^{μ-2} Γ((μ-ν)/2) Γ((μ+ν)/2)`, the integral converging absolutely. -/
theorem besselK_mellin {μ ν : ℂ} (h : |ν.re| < μ.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (μ - 1) * besselK ν t) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (μ - 1) * besselK ν t) =
        2 ^ (μ - 2) * Gamma ((μ - ν) / 2) * Gamma ((μ + ν) / 2) := by
  have h1 : 0 < (μ + ν).re := by simp only [add_re]; linarith [neg_abs_le ν.re]
  have h2 : 0 < ((μ - ν) / 2).re := by
    have : ((μ - ν) / 2).re = (μ.re - ν.re) / 2 := by simp [div_ofNat_re]
    rw [this]; linarith [le_abs_self ν.re]
  have hint := BesselKMellin.integrable_kernel h
  constructor
  · refine IntegrableOn.congr_fun ((hint.integral_prod_right).const_mul (1 / 2 * (2 : ℂ) ^ (-ν)))
      (fun x hx => (BesselKMellin.schlafli hx).symm) measurableSet_Ioi
  · erw [setIntegral_congr_fun measurableSet_Ioi fun x hx =>
        BesselKMellin.schlafli (μ := μ) (ν := ν) hx,
      integral_const_mul]
    have hswap := integral_integral_swap (f := fun t x => BesselKMellin.kernel μ ν (t, x)) hint
    erw [← hswap, setIntegral_congr_fun measurableSet_Ioi fun t ht => BesselKMellin.inner h1 ht,
      integral_const_mul, BesselKMellin.gamma_integral h2]
    have e4 : (4 : ℂ) ^ ((μ + ν) / 2) = (2 : ℂ) ^ (μ + ν) := by
      have := BesselKMellin.ofReal_sq_cpow (x := 2) two_pos ((μ + ν) / 2)
      push_cast at this; norm_num at this; rw [this]; ring_nf
    have e5 : (2 : ℂ) ^ (-ν) * (2 : ℂ) ^ (μ + ν) = 4 * (2 : ℂ) ^ (μ - 2) := by
      rw [← cpow_add _ _ two_ne_zero, cpow_sub _ _ two_ne_zero]
      norm_num; ring
    rw [e4]
    linear_combination (Gamma ((μ + ν) / 2) * Gamma ((μ - ν) / 2) / 4) * e5

#print axioms besselK_mellin

/-- The parity shift is zero for an even mode and one for the
normalized horizontal derivative of an odd mode. -/
def mode (δ t : ℝ) (y : ℝ) : ℂ :=
  (4:ℂ) • ((y:ℂ) ^ (δ:ℂ) • besselK (t*I) (2*π*y))

def factor (δ t : ℝ) (s : ℂ) :=
  (π:ℂ) ^ (-(s+δ)) * Gamma ((s+δ-t*I)/2) * Gamma ((s+δ+t*I)/2)

/-- Mellin transform in the normalization used for a Maass completion. -/
theorem mode_mellin {δ : ℝ} (hd : 0 ≤ δ) (t : ℝ) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (mode δ t) s (factor δ t s) := by
  have hp : 0 < 2*π := by positivity
  have h : |((t:ℂ)*I).re| < (s+δ).re := by simp; linarith
  obtain ⟨hi,he⟩ := besselK_mellin h
  have h0 : MellinConvergent (besselK (t*I)) (s+δ) := hi
  constructor
  · exact (MellinConvergent.cpow_smul.mpr ((MellinConvergent.comp_mul_left hp).mpr
      h0)).const_smul (4:ℂ)
  · unfold mode
    rw [mellin_const_smul,mellin_cpow_smul,mellin_comp_mul_left _ _ hp]
    have h1 : mellin (besselK (t*I)) (s+δ) = _ := he
    rw [h1,smul_eq_mul,smul_eq_mul,ofReal_mul,
      mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le,ofReal_ofNat]
    have h2 : (2:ℂ)^(-(s+δ)) * (2:ℂ)^(s+δ-2) = 1/4 := by
      rw [← cpow_add _ _ two_ne_zero,show -(s+(δ:ℂ)) + (s+δ-2) = -2 by ring,cpow_neg]
      norm_num
    unfold factor
    linear_combination 4 * (π:ℂ)^(-(s+δ)) * Gamma ((s+δ-t*I)/2) * Gamma ((s+δ+t*I)/2) * h2

/-- The integral of the norm of an individual scaled term. -/
lemma scaled_norm (f : ℝ → ℂ) (s a : ℂ) {n : ℝ} (hn : 0 < n) :
    (∫ y : ℝ in Ioi 0, ‖(y:ℂ)^(s-1) * (a * f (n*y))‖) =
      ‖a‖ / n^s.re * ∫ y : ℝ in Ioi 0, ‖(y:ℂ)^(s-1) * f y‖ := by
  let g := fun y : ℝ => ‖(y:ℂ)^(s-1) * f y‖
  calc
    _ = ∫ y : ℝ in Ioi 0, (‖a‖ / n^s.re * n) * g (n*y) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy : 0 < y := hy
      dsimp [g]
      rw [norm_mul,norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos hy,
        norm_cpow_eq_rpow_re_of_pos (mul_pos hn hy),sub_re,one_re,Real.mul_rpow hn.le hy.le,
        Real.rpow_sub hn,Real.rpow_one]
      field_simp
    _ = _ := by
      rw [integral_const_mul,integral_comp_mul_left_Ioi g 0 hn,mul_zero,smul_eq_mul]
      change _ = _ * ∫ y in Ioi 0, g y
      field_simp

/-- Terms start at n=1. Reindexing by i=n-1 keeps the frequency positive. -/
def dirichlet (a : ℕ → ℂ) (s : ℂ) :=
  ∑' i : ℕ, a (i+1) / (↑(i+1 : ℕ) : ℂ)^s

/-- The normalized Fourier restriction on the imaginary axis. -/
def Expansion (f : ℝ → ℂ) (δ t : ℝ) (a : ℕ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → HasSum (fun i : ℕ => a (i+1) * mode δ t (↑(i+1 : ℕ) * y)) (f y)

def Absolute (a : ℕ → ℂ) (s : ℂ) := Summable (fun i : ℕ => ‖a (i+1)‖ / (↑(i+1:ℕ):ℝ)^s.re)

/-- Justify termwise integration by absolute convergence of the ordinary
Dirichlet series and the norm calculation, before identifying the product. -/
theorem Expansion.mellin_eq {δ t : ℝ} {f : ℝ → ℂ} {a : ℕ → ℂ} {s : ℂ}
    (hf : Expansion f δ t a) (hd : 0 ≤ δ) (hs : 0 < s.re) (ha : Absolute a s) :
    mellin f s = factor δ t s * dirichlet a s := by
  let n := fun i : ℕ => (↑(i+1:ℕ):ℝ)
  have hn (i) : 0 < n i := by unfold n; positivity
  let B := mode δ t
  let U := fun (i : ℕ) (y : ℝ) => (y:ℂ)^(s-1) * (a (i+1) * B (n i*y))
  have hm := mode_mellin hd t hs
  have hi (i) : IntegrableOn (U i) (Ioi 0) :=
    ((MellinConvergent.comp_mul_left (hn i)).mpr hm.1).const_smul (a (i+1))
  have hu : Summable (fun i => ∫ y in Ioi 0, ‖U i y‖) := by
    refine (Summable.mul_right (∫ y : ℝ in Ioi 0, ‖(y:ℂ)^(s-1)*B y‖) ha).congr fun i => ?_
    exact (scaled_norm B s (a (i+1)) (hn i)).symm
  have he (i : ℕ) : (∫ y in Ioi 0, U i y) =
      factor δ t s * (a (i+1) / (↑(i+1:ℕ):ℂ)^s) := by
    change mellin (fun y => a (i+1) • mode δ t (n i*y)) s = _
    rw [mellin_const_smul,mellin_comp_mul_left _ _ (hn i),hm.2,smul_eq_mul,smul_eq_mul,cpow_neg]
    dsimp only [n]
    rw [ofReal_natCast]
    ring
  have hsum : mellin f s = ∫ y in Ioi 0, ∑' i, U i y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    change (y:ℂ)^(s-1) * f y = ∑' i, (y:ℂ)^(s-1) * (a (i+1) * B (n i*y))
    rw [tsum_mul_left,← (hf y hy).tsum_eq]
  rw [hsum,← integral_tsum_of_summable_integral_norm hi hu,dirichlet,← tsum_mul_left]
  exact tsum_congr he

#print axioms mode_mellin
#print axioms Expansion.mellin_eq
end Maass.MellinK
