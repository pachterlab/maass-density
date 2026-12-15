import Maass.Horizontal

/-!
# Mellin inversion for smooth height functions

We use the same log-height variable on all vertical lines. On the
critical line the transform agrees with the packet coordinate up to
the factor 1 / √(2π).
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Topology Set FourierTransform
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
namespace Maass.Kuz

namespace SmoothHeight

variable (G : SmoothHeight)

def weighted (σ x : ℝ) : ℂ :=
  (↑(exp ((1-2*σ)*π*x)) / ↑(√(2*π))) * logProfile G.val x

def mellinLine (σ : ℝ) : ℝ → ℂ := 𝓕 (G.weighted σ)

lemma weighted_smooth (σ : ℝ) : ContDiff ℝ ∞ (G.weighted σ) := by
  have he : ContDiff ℝ ∞ (fun x => exp ((1-2*σ)*π*x)) := by fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp he).div_const _).mul G.property

lemma weighted_support (σ : ℝ) : HasCompactSupport (G.weighted σ) :=
  HasCompactSupport.of_support_subset_isCompact (logProfile_support G.val).isCompact
    fun x hx => subset_closure (show x ∈ Function.support (logProfile G.val) from
      fun h => hx (by simp [weighted,h]))

lemma mellinLine_int (σ : ℝ) : Integrable (G.mellinLine σ) := by
  let f := (G.weighted_support σ).toSchwartzMap (G.weighted_smooth σ)
  change Integrable (𝓕 (f : ℝ → ℂ))
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 f).integrable

lemma mellinLine_half (t : ℝ) :
    G.mellinLine (1/2) t = G.transform t / (√(2*π):ℂ) := by
  rw [mellinLine,transform,Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  erw [← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,weighted]
  norm_num
  ring

lemma weighted_at (σ : ℝ) {y : ℝ} (hy : 0 < y) :
    (y:ℂ)^(σ:ℂ) * G.weighted σ (log y/(2*π)) = G.val y := by
  let x := log y/(2*π)
  have hx : 2*π*x = log y := mul_div_cancel₀ _ (by positivity)
  have he : (y:ℂ)^(σ:ℂ) = ↑(exp (σ*log y)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),← Complex.ofReal_log hy.le,
      Complex.ofReal_exp,Complex.ofReal_mul,mul_comm]
  change _ * G.weighted σ x = _
  rw [weighted,logProfile,hx,exp_log hy,he,Complex.ofReal_mul]
  have hn : (↑(√(2*π)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hm : (↑(exp (σ*log y)):ℂ) * ↑(exp ((1-2*σ)*π*x)) * ↑(exp (-π*x)) = 1 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← exp_add,← exp_add,
      show σ*log y + (1-2*σ)*π*x + -π*x = 0 by rw [← hx]; ring, exp_zero,Complex.ofReal_one]
  calc
    _ = ↑(exp (σ*log y)) * ↑(exp ((1-2*σ)*π*x)) * ↑(exp (-π*x)) * G.val y := by field_simp
    _ = _ := by rw [hm,one_mul]

theorem mellinLine_inv (σ : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ t : ℝ, G.mellinLine σ t * (y:ℂ)^((σ:ℂ) + t*Complex.I)) = G.val y := by
  let x := log y/(2*π)
  have hc := (G.weighted_smooth σ).continuous
  have he := (hc.integrable_of_hasCompactSupport (G.weighted_support σ)).fourierInv_fourier_eq
    (G.mellinLine_int σ) (hc.continuousAt (x := x))
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at he
  rw [← G.weighted_at σ hy,show log y/(2*π) = x from rfl,← he]
  erw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have hn := Complex.ofReal_ne_zero.mpr hy.ne'
  have hx : -2*π*t*(-x) = log y*t := by unfold x; field_simp
  rw [Complex.cpow_add _ _ hn,Complex.cpow_def_of_ne_zero hn (↑t*Complex.I),← Complex.ofReal_log hy.le,
    hx,Complex.ofReal_mul,smul_eq_mul]
  unfold mellinLine
  rw [← mul_assoc (↑(log y)) (↑t) Complex.I]
  ring

end SmoothHeight

#print axioms SmoothHeight.mellinLine_inv



def lineArg (σ t : ℝ) : ℂ := ↑σ + ↑t*Complex.I

@[simp] lemma lineArg_re (σ t : ℝ) : (lineArg σ t).re = σ := by simp [lineArg]

lemma horizontal_norm (s : ℂ) (a u : ℝ) :
    ‖horizontal s a u‖ = (1/(1+u^2))^s.re := by
  rw [horizontal,norm_mul,← Complex.ofReal_one,← Complex.ofReal_div,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp [e,Complex.norm_exp]

lemma arc_pow {c : ℕ} (hc : 0 < c) {y : ℝ} (hy : 0 < y) (u : ℝ) (s : ℂ) :
    (y:ℂ) * (↑(radiusSq 1 c / y / (1+u^2):ℝ):ℂ)^s =
      (y:ℂ)^(1-s) * (1 / (↑(1+u^2:ℝ):ℂ))^s / (c:ℂ)^(2*s) := by
  have he : radiusSq 1 c / y / (1+u^2) =
      ((c:ℝ)^2*y)⁻¹ * (1/(1+u^2)) := by unfold radiusSq; push_cast; ring
  have hn : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [he,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
    Complex.ofReal_inv,Complex.inv_cpow_eq_ite,if_neg (by
      rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact pi_pos.ne),
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) hy.le,
    Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_div,Complex.ofReal_one,
    Complex.cpow_sub _ _ hn,Complex.cpow_one]
  have hq : ((c:ℂ)^2)^s = (c:ℂ)^(2*s) := by
    have h := Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) c) 2 s
    rw [Real.rpow_two] at h
    push_cast at h
    exact h.symm
  rw [hq]
  simp only [div_eq_mul_inv,mul_inv]
  ring

def lineOrbit (G : SmoothHeight) (σ : ℝ) (n : ℕ) (y t u : ℝ) :=
  G.mellinLine σ t * (y:ℂ)^(1-lineArg σ t) * horizontal (lineArg σ t) (n*y) u

lemma arc_inverted (G : SmoothHeight) (σ : ℝ) (n : ℕ) {c : ℕ} (hc : 0 < c)
    {y : ℝ} (hy : 0 < y) (u : ℝ) :
    (y:ℂ) * conj (arcMode G.val n c y (-(y*u))) =
      ∫ t, lineOrbit G σ n y t u / (c:ℂ)^(2*lineArg σ t) := by
  have hp : 0 < radiusSq 1 c / y / (1+u^2) := by unfold radiusSq; positivity
  have he : conj (e (n * -(y*u))) = e (n*y*u) := by
    rw [e,e,← Complex.exp_conj]
    simp only [map_mul,Complex.conj_ofReal,map_ofNat,Complex.conj_I]
    push_cast
    ring_nf
  rw [arcMode,map_mul,starRingEnd_self_apply,he,arcHeight,orbit_height _ hy,
    neg_div,mul_div_cancel_left₀ _ hy.ne',neg_sq,← G.mellinLine_inv σ hp]
  erw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  change _ * (_ * (_ * _ ^ lineArg σ t)) = _
  rw [mul_left_comm (e _),mul_left_comm,mul_left_comm (y:ℂ),arc_pow hc hy]
  unfold lineOrbit horizontal
  ring


lemma lineOrbit_int (G : SmoothHeight) {σ : ℝ} (hs : 1/2 < σ) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    Integrable (Function.uncurry (lineOrbit G σ n y)) (volume.prod volume) := by
  have hi := ((G.mellinLine_int σ).norm.mul_const (y ^ (1-σ))).mul_prod
    (horizontal_int (n*y) (s := (σ:ℂ)) (by simpa using hs)).norm
  refine hi.mono' ?_ (ae_of_all _ fun ⟨t,u⟩ => ?_)
  · have hm : Measurable (G.mellinLine σ) := by
      let f := (G.weighted_support σ).toSchwartzMap (G.weighted_smooth σ)
      change Measurable (𝓕 (f : ℝ → ℂ))
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 f).continuous.measurable
    unfold Function.uncurry lineOrbit horizontal e lineArg
    fun_prop
  · dsimp only [Function.uncurry,lineOrbit]
    rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,horizontal_norm,horizontal_norm]
    simp

lemma lineOrbit_integral (G : SmoothHeight) {σ : ℝ} (hs : 1/2 < σ) (n : ℕ)
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    (∫ u, lineOrbit G σ n y t u) = G.mellinLine σ t * archMode n (lineArg σ t) y := by
  unfold lineOrbit
  erw [integral_const_mul,mul_assoc,archMode_eq (by simpa using hs : 1/2 < (lineArg σ t).re) hy]

lemma line_arch_int (G : SmoothHeight) {σ : ℝ} (hs : 1/2 < σ) (n : ℕ)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun t => G.mellinLine σ t * archMode n (lineArg σ t) y) := by
  simp_rw [← lineOrbit_integral G hs n hy]
  exact (lineOrbit_int G hs n hy).integral_prod_left

lemma norm_c_vertical {c : ℕ} (hc : 0 < c) (σ t : ℝ) :
    ‖(c:ℂ)^(2*lineArg σ t)‖ = (c:ℝ)^(2*σ) := by
  rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp

theorem arcMode_line (G : SmoothHeight) {σ : ℝ} (hs : 1/2 < σ) (n : ℕ)
    {c : ℕ} (hc : 0 < c) {y : ℝ} (hy : 0 < y) :
    conj (∫ x, arcMode G.val n c y x) =
      ∫ t, G.mellinLine σ t * archMode n (lineArg σ t) y / (c:ℂ)^(2*lineArg σ t) := by
  have hi : Integrable (Function.uncurry (fun t u =>
      lineOrbit G σ n y t u / (c:ℂ)^(2*lineArg σ t))) (volume.prod volume) := by
    have hm := lineOrbit_int G hs n hy
    refine (hm.norm.div_const ((c:ℝ)^(2*σ))).mono' ?_ ?_
    · have hq : Measurable (fun p : ℝ × ℝ => ((c:ℂ)^(2*lineArg σ p.1))⁻¹) := by
        unfold lineArg
        fun_prop
      simp only [div_eq_mul_inv]
      exact hm.1.mul hq.aestronglyMeasurable
    exact ae_of_all _ fun ⟨t,u⟩ => by simp only [Function.uncurry,norm_div,
      norm_c_vertical hc,le_refl]
  have hr : conj (∫ x, arcMode G.val n c y x) =
      ∫ u : ℝ, (y:ℂ) * conj (arcMode G.val n c y (-(y*u))) := by
    simp_rw [← neg_mul]
    erw [integral_const_mul,integral_conj (𝕜 := ℂ),
      Measure.integral_comp_mul_left (arcMode G.val n c y) (-y),Complex.real_smul]
    simp [abs_of_pos hy,Complex.ofReal_inv,mul_inv_cancel_left₀
      (Complex.ofReal_ne_zero.mpr hy.ne')]
  rw [hr]
  simp_rw [arc_inverted G σ n hc hy]
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with t
  erw [integral_div,lineOrbit_integral G hs n hy]

#print axioms arcMode_line

end Maass.Kuz
