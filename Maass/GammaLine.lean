import Maass.TracePowers
import Maass.EulerLine
import Maass.Digamma

/-!
# The two gamma factors of a Maass form

Separate the main term on the right line. Move only the remainder to
Re s = 1/2, where the exponential tilt disappears. The estimates below
are uniform in the spectral parameter and in both parities.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Real Maass.Contour
open scoped ContDiff
namespace Maass.Density.Explicit

variable {F : ℝ → ℂ} {b T c : ℝ}

def argument (δ t : ℝ) (z : ℂ) := (z + δ + t * Complex.I) / 2

/-- The logarithmic derivative of the two real gamma factors together. -/
def gammaPart (δ t : ℝ) (z : ℂ) :=
  (Complex.digamma (argument δ t z) + Complex.digamma (argument δ (-t) z)) / 2 -
    ↑(log π)

def mainTerm (t : ℝ) : ℂ := ↑(log (1+t^2)/2)

lemma analytic_psi {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Complex.digamma z := by
  have hn (w : ℂ) (hw : 0 < w.re) : ∀ n : ℕ, w ≠ -↑n := by
    intro n h
    rw [h,Complex.neg_re,Complex.natCast_re] at hw
    exact (neg_nonpos.mpr (Nat.cast_nonneg _)).not_gt hw
  have h : DifferentiableOn ℂ Complex.Gamma {w | 0 < w.re} :=
    fun w hw => (Complex.differentiableAt_Gamma w (hn w hw)).differentiableWithinAt
  have ha := h.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) z hz
  exact ha.deriv.div ha (Complex.Gamma_ne_zero (hn z hz))

lemma gamma_diff {δ : ℝ} (hd : 0 ≤ δ) (t : ℝ) {z : ℂ} (hz : 1/2 ≤ z.re) :
    DifferentiableAt ℂ (gammaPart δ t) z := by
  have h (r : ℝ) : DifferentiableAt ℂ (fun w => Complex.digamma (argument δ r w)) z := by
    have hpos : 0 < (argument δ r z).re := by
      simp [argument]
      linarith
    exact (analytic_psi hpos).differentiableAt.comp z (by unfold argument; fun_prop)
  exact (((h t).add (h (-t))).div_const 2).sub_const _

lemma log_compare {x y C : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 0 ≤ C)
    (h1 : x ≤ y+C) (h2 : y ≤ 2*x+C) : |log x - log y| ≤ 1+C := by
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := by linarith
  rw [abs_sub_le_iff]
  constructor
  · rw [← log_div hxp.ne' hyp.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ hyp]
    nlinarith
  · rw [← log_div hyp.ne' hxp.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ hxp]
    nlinarith

lemma log_parameter (t : ℝ) :
    |log (1+|t|) - log (1+t^2)/2| ≤ 1 := by
  have h := sq_abs t
  have h1 := log_le_log (by positivity : 0 < 1+t^2)
    (show 1+t^2 ≤ (1+|t|)^2 by nlinarith [abs_nonneg t])
  have h2 := log_le_log (by positivity : 0 < (1+|t|)^2)
    (show (1+|t|)^2 ≤ 2*(1+t^2) by nlinarith [sq_nonneg (1-|t|)])
  rw [log_mul (by norm_num) (by positivity)] at h2
  rw [log_pow,Nat.cast_ofNat] at h1 h2
  rw [abs_le]
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma psi_error {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (1/2) c) (t : ℝ) :
    ‖Complex.digamma (argument δ t z) - mainTerm t‖ ≤
      18 + |eulerMascheroniConstant| + c + |z.im| := by
  let w := argument δ t z
  have hr : w.re = (z.re + δ)/2 := by simp [w,argument]
  have hi : w.im = (z.im + t)/2 := by simp [w,argument]
  have hq : 1/4 ≤ w.re := by linarith [hz.1,hd.1]
  have hr' := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_pos (by linarith : 0 < w.re),hi,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hr'
  have hc : 0 < c := by linarith [hz.1,hz.2]
  have hl : |log (1+‖w‖) - log (1+|t|)| ≤ 1 + (c + 1 + |z.im|) := by
    apply log_compare (by simp) (by simp) (by positivity)
    · linarith [abs_add_le z.im t,hz.2,hd.2,abs_nonneg t,abs_nonneg z.im]
    · have ht : t = 2*w.im - z.im := by linarith
      have h := abs_sub (2*w.im) z.im
      rw [← ht,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
      linarith [Complex.abs_im_le_norm w]
  have hlog : |log (1+‖w‖) - log (1+t^2)/2| ≤ 1 + (c+1+|z.im|) + 1 :=
    (abs_sub_le _ (log (1+|t|)) _).trans (add_le_add hl (log_parameter t))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (↑(log (1+‖w‖)):ℂ) _).trans ?_
  rw [mainTerm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change ‖Complex.digamma w - _‖ + _ ≤ _
  linarith [Maass.Psi.uniform hq]

def gammaSize (c : ℝ) := 19 + |eulerMascheroniConstant| + c + |log π|

lemma gamma_bound {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (1/2) c) (t : ℝ) :
    ‖gammaPart δ t z - mainTerm t‖ ≤ gammaSize c * (1+z.im^2) := by
  have hm : mainTerm (-t) = mainTerm t := by simp [mainTerm]
  have h1 := psi_error hd hz t
  have h2 := psi_error hd hz (-t)
  rw [hm] at h2
  have he : gammaPart δ t z - mainTerm t =
      ((Complex.digamma (argument δ t z) - mainTerm t) +
        (Complex.digamma (argument δ (-t) z) - mainTerm t)) / 2 - ↑(log π) := by
    unfold gammaPart
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  have h3 := (norm_add_le _ _).trans (add_le_add h1 h2)
  have h4 : |z.im| ≤ 1 + z.im^2 := by nlinarith [sq_nonneg (1-|z.im|),sq_abs z.im]
  have h5 : 1 ≤ gammaSize c := by
    unfold gammaSize
    linarith [hz.1,hz.2,abs_nonneg eulerMascheroniConstant,abs_nonneg (log π)]
  have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg z.im)
  unfold gammaSize at *
  linarith

def size (F : ℝ → ℂ) := shiftSize F + shiftSize (deriv (deriv F))
lemma size_nn (F : ℝ → ℂ) : 0 ≤ size F := add_nonneg (shiftSize_nonneg _) (shiftSize_nonneg _)

/-- Two further integrations by parts pay for the factor 1+y² in
the gamma estimate. The remaining majorant is on scale 1/(2 log T). -/
lemma decay (hF : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b) (u : ℂ) :
    ‖laplace F u‖ * (1+‖u‖^2)^2 ≤ size F * exp (b * |u.re|) := by
  have hs : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc (Set.Subset.trans subset_closure hf)
  have h1 := (contDiff_infty_iff_deriv.mp hF).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2
  have he : ‖laplace (deriv (deriv F)) u‖ = ‖laplace F u‖ * ‖u‖^2 := by
    erw [sq,← mul_assoc,← norm_mul,← norm_mul,laplace_parts hF hs,neg_mul,
      laplace_parts h1 hs.deriv,neg_neg]
  have hu := laplace_decay h2 (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hf)) u
  erw [he] at hu
  unfold size shiftSize
  linarith [laplace_decay hF hf u]

def remainder (F : ℝ → ℂ) (T δ t : ℝ) (z : ℂ) :=
  weight F T z * (gammaPart δ t z - mainTerm t)

def major (F : ℝ → ℂ) (b T c d : ℝ) :=
  size F * gammaSize c * exp (b * (2*log T*d))

variable {δ : ℝ}

lemma remainder_bound (hF : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hb : 0 < b) (hl : 1 < log T) (hc : 1 < c) (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (t : ℝ) {z : ℂ} (hz : z.re ∈ Set.Icc (1/2) c) {d : ℝ} (hx : z.re-1/2 ≤ d) :
    ‖remainder F T δ t z‖ ≤ major F b T c d * bump (2*log T*z.im) := by
  let u := (↑(2*log T:ℝ):ℂ) * (z-1/2)
  have hlog : 1 ≤ 2*log T := by linarith
  have hr : |u.re| ≤ 2*log T*d := by
    have hr' : u.re = 2*log T*(z.re-1/2) := by simp [u,Complex.mul_re]
    rw [hr',abs_of_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hz.1))]
    exact mul_le_mul_of_nonneg_left hx (by linarith)
  have hi : |2*log T*z.im| ≤ ‖u‖ := by
    have hi' : u.im = 2*log T*z.im := by simp [u,Complex.mul_im]
    rw [← hi']
    exact Complex.abs_im_le_norm _
  have hy : |z.im| ≤ |2*log T*z.im| := by
    rw [abs_mul,abs_of_pos (by linarith : 0 < 2*log T)]
    exact le_mul_of_one_le_left (abs_nonneg _) hlog
  have h1 : z.im^2 ≤ ‖u‖^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hy.trans hi) 2
  have h2 : (2*log T*z.im)^2 ≤ ‖u‖^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hg : 0 ≤ gammaSize c := by unfold gammaSize; positivity
  rw [remainder,norm_mul]
  refine (mul_le_mul_of_nonneg_left (gamma_bound hd hz t) (norm_nonneg _)).trans ?_
  rw [bump,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  change ‖laplace F u‖ * _ * _ ≤ _
  calc
    _ ≤ ‖laplace F u‖ * (gammaSize c * (1+‖u‖^2)) * (1+‖u‖^2) := by gcongr
    _ = ‖laplace F u‖ * (1+‖u‖^2)^2 * gammaSize c := by ring
    _ ≤ size F * exp (b*|u.re|) * gammaSize c :=
      mul_le_mul_of_nonneg_right (decay hF hf u) hg
    _ ≤ major F b T c d := by
      rw [major,mul_right_comm _ (gammaSize c)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hb.le)) (size_nn F)) hg

lemma rem_diff (hF : Continuous F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hd : 0 ≤ δ) (T t : ℝ) {z : ℂ} (hz : 1/2 ≤ z.re) :
    DifferentiableAt ℂ (remainder F T δ t) z :=
  (weight_analytic hF hf z trivial).differentiableAt.mul
    ((gamma_diff hd t hz).sub_const _)

lemma rem_integrable (hF : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hb : 0 < b) (hl : 1 < log T) (hc : 1 < c) (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (1/2) c) :
    Integrable (fun y : ℝ => remainder F T δ t (x + y*Complex.I)) := by
  have h0 : Continuous (fun y : ℝ => remainder F T δ t (x+y*Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (rem_diff hF.continuous hf hd.1 T t (z := x + y*Complex.I)
      (by simpa using hx.1)).continuousAt.comp (f := fun y : ℝ => (x:ℂ) + y*Complex.I)
        (by fun_prop)
  refine ((bump_integrable.comp_mul_left' (by linarith : 2*log T ≠ 0)).const_mul
    (major F b T c (x-1/2))).mono' h0.aestronglyMeasurable ?_
  filter_upwards with y
  simpa using remainder_bound hF hf hb hl hc hd t (z := x + y*Complex.I)
    (by simpa using hx) (d := x-1/2) (by simp)

lemma rem_horizontal (hF : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hb : 0 < b) (hl : 1 < log T) (hc : 1 < c) (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (t : ℝ) (u : ℝ → ℝ) (hu : ∀ r, (u r)^2 = r^2) :
    Tendsto (fun r => HIntegral (remainder F T δ t) (1/2) c (u r)) atTop (𝓝 0) := by
  have ha : Tendsto (fun r : ℝ => bump (2*log T*r)) atTop (𝓝 0) := by
    have h := (tendsto_atTop_add_const_left atTop (1:ℝ)
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_id.const_mul_atTop (by linarith : 0 < 2*log T)))).inv_tendsto_atTop
    exact h
  let B := major F b T c c
  have hlim : Tendsto (fun r => B*bump (2*log T*r)*|c-1/2|) atTop (𝓝 0) := by
    simpa using (ha.const_mul B).mul_const |c-1/2|
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards with r
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le (by linarith : 1/2 ≤ c)] at hx
  have hx' : x ∈ Set.Icc (1/2) c := ⟨hx.1.le,hx.2⟩
  have hh := remainder_bound hF hf hb hl hc hd t (z := x + u r * Complex.I)
    (by simpa using hx') (d := c) (by simp; linarith [hx.2])
  simpa only [B,bump,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,
    zero_add,mul_pow,hu] using hh

theorem rem_shift (hF : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hb : 0 < b) (hl : 1 < log T) (hc : 1 < c) (hd : δ ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    (∫ y : ℝ, remainder F T δ t (c + y*Complex.I)) =
      ∫ y : ℝ, remainder F T δ t (↑(1/2:ℝ) + y*Complex.I) := by
  have hlc : (1:ℝ)/2 ≤ c := by linarith
  have hm := rem_horizontal hF hf hb hl hc hd t (fun r => -r) (by simp)
  have hp := rem_horizontal hF hf hb hl hc hd t id (by simp)
  have hv (x) (hx : x ∈ Set.Icc (1/2) c) :=
    (intervalIntegral_tendsto_integral (rem_integrable hF hf hb hl hc hd t hx)
      tendsto_neg_atTop_atBot tendsto_id).const_smul Complex.I
  have hlim := (((hm.sub hp).add (hv c ⟨hlc,le_rfl⟩)).sub (hv _ ⟨le_rfl,hlc⟩))
  simp only [sub_zero,zero_add,smul_eq_mul] at hlim
  apply mul_left_cancel₀ Complex.I_ne_zero
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards with r
  let a : ℂ := ↑(1/2:ℝ) + ↑(-r)*Complex.I
  have hz : HolomorphicOn (remainder F T δ t) {z | 1/2 ≤ z.re} :=
    fun _ h => (rem_diff hF.continuous hf hd.1 T t h).differentiableWithinAt
  have he := hz.vanishesOnRectangle (z := a) (w := hi c r) (by
    intro z hz'
    have h := hz'.1
    simp only [a,hi,Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,
      add_zero,Complex.ofReal_re,Set.uIcc_of_le hlc] at h
    exact h.1)
  simp only [RectangleIntegral,VIntegral,a,hi,Complex.add_re,Complex.mul_I_re,
    Complex.ofReal_im,neg_zero,add_zero,Complex.ofReal_re,Complex.add_im,
    Complex.mul_I_im,zero_add,smul_eq_mul] at he
  exact he.symm

def arch (F : ℝ → ℂ) (T c δ t : ℝ) :=
  (π:ℂ)⁻¹ * ∫ y : ℝ, remainder F T δ t (c + y*Complex.I)

/-- Both parameters t and -t are allowed. The bound is independent of
the parity and the spectral parameter, including t = 0. -/
theorem arch_bound (hF : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hb : 0 < b) (hl : 1 < log T) (hc : 1 < c) (hd : δ ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    ‖arch F T c δ t‖ ≤ (size F * gammaSize c / 2) / log T := by
  have hp : 0 < 2*log T := by linarith
  have hi := (bump_integrable.comp_mul_left' hp.ne').const_mul (major F b T c 0)
  have he : ‖∫ y : ℝ, remainder F T δ t (↑(1/2:ℝ) + y*Complex.I)‖ ≤
      ∫ y : ℝ, major F b T c 0 * bump (2*log T*y) := by
    apply norm_integral_le_of_norm_le hi
    filter_upwards with y
    simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
      using remainder_bound hF hf hb hl hc hd t (z := ↑(1/2:ℝ) + y*Complex.I)
        (by simp; linarith) (d := 0) (by simp)
  rw [integral_const_mul,Measure.integral_comp_mul_left,bump_integral,smul_eq_mul,
    abs_of_pos (inv_pos.mpr hp),major,mul_zero,mul_zero,exp_zero,mul_one] at he
  rw [arch,rem_shift hF hf hb hl hc hd t,norm_mul,norm_inv,Complex.norm_of_nonneg pi_pos.le]
  refine (mul_le_mul_of_nonneg_left he (inv_pos.mpr pi_pos).le).trans_eq ?_
  have ht : 0 < log T := by linarith
  field_simp

/-- The part proportional to log(1+t²) comes from frequency zero. -/
theorem main_integral (hF : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (ht : 1 < T) (hl : 1 < log T) (c t : ℝ) :
    (π:ℂ)⁻¹ * (∫ y, W F T c y * mainTerm t) =
      F 0 * ↑(log (1+t^2) / (2*log T)) := by
  have h : (∫ y, W F T c y) = ↑(π / log T) * F 0 := by
    simpa using integrate_frequency hF hf ht hl c 0
  erw [integral_mul_const,h,mainTerm]
  push_cast
  field_simp [Real.pi_ne_zero]

#print axioms gamma_bound
#print axioms rem_shift
#print axioms arch_bound
#print axioms main_integral

end Maass.Density.Explicit
