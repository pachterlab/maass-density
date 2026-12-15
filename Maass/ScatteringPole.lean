import Maass.MixedIdentity

/-!
# The pole in the constant term

Multiplying completed zeta by w(w−1) makes the singularities at 0 and
1 removable. This normalizes the scattering coefficient throughout the
closed right half-strip and fixes its residue including the area factor.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Topology Set
open scoped ComplexConjugate
namespace Maass.Kuz

/-- Twice Riemann's xi. -/
def xi2 (w : ℂ) := w*(w-1)*completedRiemannZeta₀ w + 1

theorem xi2_entire : Differentiable ℂ xi2 :=
  ((differentiable_id.mul (differentiable_id.sub_const _)).mul
    differentiable_completedZeta₀).add_const _

lemma xi2_eq {w : ℂ} (hw : w ≠ 0) (hw' : w ≠ 1) :
    xi2 w = w*(w-1)*completedRiemannZeta w := by
  rw [xi2,completedRiemannZeta_eq]
  have hn := sub_ne_zero.mpr hw'.symm
  field_simp
  ring

lemma xi2_nonzero {w : ℂ} (hw : 1 ≤ w.re) : xi2 w ≠ 0 := by
  by_cases h : w = 1
  · simp [h,xi2]
  have hp : 0 < w.re := by linarith
  have h0 : w ≠ 0 := fun he => by simp [he] at hp
  have hz := riemannZeta_ne_zero_of_one_le_re hw
  rw [riemannZeta_def_of_ne_zero h0] at hz
  rw [xi2_eq h0 h]
  exact mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h))
    (fun he => hz (by rw [he,zero_div]))

theorem xi2_two : xi2 2 = (π:ℂ)/3 := by
  have he := riemannZeta_two
  rw [riemannZeta_def_of_ne_zero two_ne_zero,Complex.Gammaℝ_def,
    show (2:ℂ)/2 = 1 by norm_num,Complex.Gamma_one,mul_one,
    show -(2:ℂ)/2 = -1 by norm_num,Complex.cpow_neg,Complex.cpow_one,div_inv_eq_mul] at he
  rw [xi2_eq two_ne_zero (by norm_num)]
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr pi_ne_zero)
  linear_combination 2 * he

def scatterNumerator (s : ℂ) := s * xi2 (2*s-1) / xi2 (2*s)
def scatterRatio (s : ℂ) := scatterNumerator s / (s-1)

lemma scatterNumerator_diff {s : ℂ} (hs : 1/2 ≤ s.re) :
    DifferentiableAt ℂ scatterNumerator s := by
  have h : 1 ≤ (2*s).re := by simp; linarith
  have hc : Differentiable ℂ (fun w : ℂ => 2*w) := by fun_prop
  exact (differentiableAt_id.mul (xi2_entire.comp (hc.sub_const 1) s)).div
    (xi2_entire.comp hc s) (xi2_nonzero h)

theorem scatter_residue : scatterNumerator 1 = 3 / (π:ℂ) := by
  rw [scatterNumerator,mul_one,xi2_two,show (2:ℂ)-1=1 by norm_num]
  simp [xi2]

theorem scatter_identity {s : ℂ} (hs : 1/2 ≤ s.re) (hn : 2*s ≠ 1) (hp : s ≠ 1) :
    scatterRatio s = completedRiemannZeta (2*s-1) / completedRiemannZeta (2*s) := by
  have h : 1 ≤ (2*s).re := by simp; linarith
  have h0 : 2*s ≠ 0 := fun he => by norm_num [he] at h
  have h1 : 2*s-1 ≠ 1 := fun he => hp (by linear_combination he / 2)
  have h2 := sub_ne_zero.mpr hn
  rw [scatterRatio,scatterNumerator,xi2_eq h2 h1,xi2_eq h0 hn]
  have h3 := sub_ne_zero.mpr hp
  have h5 : completedRiemannZeta (2*s) ≠ 0 := by
    intro he
    exact xi2_nonzero h (by rw [xi2_eq h0 hn,he,mul_zero])
  rw [div_div,div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h2) h5) h3) h5]
  ring

theorem scatter_boundary {t : ℝ} (ht : t ≠ 0) :
    scatterRatio (lineArg (1/2) t) = phaseE (-t) := by
  have he : 2 * lineArg (1/2) t = eisArg t := by unfold lineArg eisArg; push_cast; ring
  have hh : lineArg (1/2) t ≠ 1 := by
    intro h
    have hu := congrArg Complex.re h
    norm_num at hu
  rw [scatter_identity (by simp) (by rw [he]; exact eisArg_ne_one ht) hh,he,
    show eisArg t-1 = 1-eisArg (-t) by unfold eisArg; push_cast; ring,
    completedRiemannZeta_one_sub,phaseE_eq (neg_ne_zero.mpr ht),neg_neg]

#print axioms scatter_residue
#print axioms scatter_boundary



theorem scatter_open {s : ℂ} (hs : 1 < s.re) (y : ℝ) :
    eisMode 0 s y = (y:ℂ)^(1-s) * scatterRatio s := by
  have hv : 1 < (2*s).re := by simp; linarith
  have he : 0 < (2*s-1).re := by simp; linarith
  have hn : 2*s ≠ 1 := fun h => by simp [h] at hv
  have hp : s ≠ 1 := fun h => by simp [h] at hs
  have h0 : 2*s ≠ 0 := fun h => by norm_num [h] at hv
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos he
  have hg' := Complex.Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hv)
  rw [eisMode,archMode,ramFactor,if_pos rfl,if_pos rfl,scatter_identity (by linarith) hn hp,
    riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hn),riemannZeta_def_of_ne_zero h0,
    div_div_div_comm,mul_left_comm,mul_comm (_ / (_ / _)),mul_div_cancel₀ _ (div_ne_zero hg hg')]

/-- The Gaussian is one at the pole for every value of the damping parameter. -/
def zeroNumerator (G : SmoothHeight) (y ε : ℝ) (s : ℂ) :=
  Complex.exp (ε*(s-1)^2) * heightTransform G s * (y:ℂ)^(1-s) * scatterNumerator s

def zeroIntegrand (G : SmoothHeight) (y ε : ℝ) (s : ℂ) :=
  zeroNumerator G y ε s / (s-1)

lemma zeroNumerator_diff (G : SmoothHeight) {y : ℝ} (hy : 0 < y) (ε : ℝ)
    {s : ℂ} (hs : 1/2 ≤ s.re) : DifferentiableAt ℂ (zeroNumerator G y ε) s := by
  have h := heightTransform_entire G
  have he := scatterNumerator_diff hs
  have hy' := Complex.ofReal_ne_zero.mpr hy.ne'
  have hc : DifferentiableAt ℂ (fun z : ℂ => (y:ℂ)^(1-z)) s :=
    (differentiableAt_const 1 |>.sub differentiableAt_id).const_cpow (.inl hy')
  have hh : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (ε*(z-1)^2)) s := by fun_prop
  exact (((hh.mul (h s)).mul hc).mul he)

lemma zeroIntegrand_diff (G : SmoothHeight) {y : ℝ} (hy : 0 < y) (ε : ℝ)
    {s : ℂ} (hs : 1/2 ≤ s.re) (hne : s ≠ 1) :
    DifferentiableAt ℂ (zeroIntegrand G y ε) s :=
  (zeroNumerator_diff G hy ε hs).div (differentiableAt_id.sub_const _) (sub_ne_zero.mpr hne)

lemma zeroIntegrand_near (G : SmoothHeight) {y : ℝ} (hy : 0 < y) (ε : ℝ) :
    (zeroIntegrand G y ε - fun s => zeroNumerator G y ε 1 / (s-1))
      =O[𝓝[≠] 1] (1 : ℂ → ℂ) := by
  have h := (zeroNumerator_diff G hy ε (s := 1) (by norm_num)).hasDerivAt.tendsto_slope
  have he : (zeroIntegrand G y ε - fun s => zeroNumerator G y ε 1 / (s-1)) =
      slope (zeroNumerator G y ε) 1 := by
    funext s
    rw [Pi.sub_apply,zeroIntegrand,slope_def_field,sub_div]
  rw [he]
  exact h.isBigO_one ℂ

lemma heightTransform_one (G : SmoothHeight) :
    heightTransform G 1 * ((√6:ℂ) * ↑(√(2*π))) = pole G.val := by
  have hn : (↑(√(2*π)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [heightTransform,mul_comm (√6:ℂ),← mul_assoc,div_mul_cancel₀ _ hn,
    Maass.Density.laplace,pole]
  erw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [residualWeight,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_exp]
  push_cast
  ring_nf

theorem zero_residue (G : SmoothHeight) (y ε : ℝ) :
    (2*(π:ℂ)) * zeroNumerator G y ε 1 = (↑(√(3/π)):ℂ) * pole G.val := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hr : (↑(√(3/π)):ℂ) * ((√6:ℂ) * ↑(√(2*π))) = 6 := by
    norm_cast
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt (by positivity)]
    field_simp
    ring
  rw [zeroNumerator,sub_self,zero_pow (by decide),mul_zero,Complex.exp_zero,one_mul,
    Complex.cpow_zero,mul_one,scatter_residue,← heightTransform_one]
  rw [mul_left_comm (↑(√(3/π)):ℂ),hr]
  field_simp
  ring

#print axioms zeroIntegrand_near
#print axioms zero_residue


open Maass.Contour

/-- The contour encloses s=1. The apparent singularity at the center
of the left edge was removed when defining the ratio with xi2. -/
theorem zero_rectangle (G : SmoothHeight) {y : ℝ} (hy : 0 < y) (ε : ℝ)
    {T : ℝ} (hT : 0 < T) :
    RectangleIntegral' (zeroIntegrand G y ε) (lineArg (1/2) (-T)) (lineArg (3/2) T) =
      zeroNumerator G y ε 1 := by
  let z := lineArg (1/2) (-T)
  let w := lineArg (3/2) T
  have hr : z.re ≤ w.re := by norm_num [z,w]
  have hi : z.im ≤ w.im := by simp [z,w,lineArg]; linarith
  have hS : ∀ p ∈ ({1}:Finset ℂ), Complex.Rectangle z w ∈ 𝓝 p := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst p
    rw [rectangle_mem_nhds_iff,Complex.mem_reProdIm,Set.uIoo_of_lt (by norm_num [z,w] : z.re < w.re),
      Set.uIoo_of_lt (by simp [z,w,lineArg]; linarith : z.im < w.im)]
    norm_num [z,w,lineArg,hT]
  have hh : HolomorphicOn (zeroIntegrand G y ε)
      (Complex.Rectangle z w \ (↑({1}:Finset ℂ) : Set ℂ)) := by
    intro p hp
    have hx := hp.1
    rw [Complex.Rectangle,Complex.mem_reProdIm,Set.uIcc_of_le hr] at hx
    exact (zeroIntegrand_diff G hy ε (by simpa [z] using hx.1.1)
      (by simpa using hp.2)).differentiableWithinAt
  have h := Zeta23.Analytic.residueTheorem_finset hr hi {1} (zeroNumerator G y ε) hS hh
    (by
      intro p hp
      rw [Finset.mem_singleton] at hp
      subst p
      exact zeroIntegrand_near G hy ε)
  rwa [Finset.sum_singleton] at h

theorem zero_right_line (G : SmoothHeight) (y ε t : ℝ) :
    zeroIntegrand G y ε (lineArg (3/2) t) =
      Complex.exp (ε*(lineArg (3/2) t-1)^2) * lineMode G 0 (3/2) y t := by
  rw [zeroIntegrand,zeroNumerator,heightTransform_eq,lineMode,
    scatter_open (by rw [lineArg_re]; norm_num),scatterRatio]
  ring

theorem zero_left_line (G : SmoothHeight) (y ε : ℝ) {t : ℝ} (ht : t ≠ 0) :
    zeroIntegrand G y ε (lineArg (1/2) t) =
      Complex.exp (ε*(lineArg (1/2) t-1)^2) *
        (G.mellinLine (1/2) t * (y:ℂ)^(1-lineArg (1/2) t) * phaseE (-t)) := by
  rw [zeroIntegrand,zeroNumerator,heightTransform_eq,← scatter_boundary ht,scatterRatio]
  ring

#print axioms zero_rectangle

end Maass.Kuz
