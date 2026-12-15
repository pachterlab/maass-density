import Maass.KLLaplace

/-!
# The derivative of the Laplace integral of a synthesized function

Differentiation removes the singular dy/y factor in the inversion problem.
The remaining K integral is absolutely convergent before applying the
Laplace transform.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate
namespace Maass.Kuz
open Maass.Density

def crossK (A : ℝ → ℝ) (x y t : ℝ) :=
  Complex.ofReal ((t * sinh (π*t) * A t / π^2) * (-(2*π*sinh x))) * laplaceK t x y

def sineK (A : ℝ → ℝ) (x t : ℝ) : ℂ := ↑(-t * A t / π * sin (t*x))

variable {A w : ℝ → ℝ} {T : ℝ}

lemma waveK_int {b : ℝ} (hb0 : 0 ≤ b) (hb : b < π/2) :
    IntegrableOn (fun y => ‖waveK 0 (y*cos b)‖) (Ioi 0) := by
  have hc : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith,hb⟩
  have hm : MellinConvergent (Maass.MellinK.besselK (↑(0:ℝ)*Complex.I)) 1 :=
    (Maass.MellinK.besselK_mellin (by simp)).1
  have hi := (MellinConvergent.comp_mul_left (mul_pos (show 0 < 2*π by positivity) hc)).mpr hm
  unfold MellinConvergent at hi
  simpa only [sub_self,Complex.cpow_zero,one_smul,waveK,mul_assoc,mul_comm (cos b)] using hi.norm

lemma crossK_eq (A : ℝ → ℝ) (x t : ℝ) {y : ℝ} (hy : 0 < y) :
    crossK A x y t = synthesis A y t / (√y:ℂ) * ↑(-(2*π*sinh x) * exp (-(2*π*cosh x)*y)) := by
  have hn : (↑(√y):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [crossK,laplaceK,synthesis,Complex.ofReal_mul,Complex.ofReal_mul (-(2*π*sinh x))]
  field_simp

lemma crossK_int (ht : 1 ≤ T) (hw : FastWindow w) (ha : Continuous A)
    (hs : ∀ t, A t^2 = w (t/T) / cosh (π*t)) (x : ℝ) :
    Integrable (Function.uncurry (crossK A x)) ((volume.restrict (Ioi 0)).prod volume) := by
  obtain ⟨C,d,b,hc,hd,hb0,hb,h⟩ := spectral_decay ht hw hs
  have hi := waveK_int hb0 hb
  unfold IntegrableOn at hi
  apply ((hi.const_mul (C/π^2 * |-(2*π*sinh x)|)).mul_prod (tail_integral hd)).mono'
  · have hm := wave_joint
    unfold Function.uncurry crossK laplaceK
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
    with p hp
  rcases p with ⟨y,t⟩
  have hy : 0 < y := hp
  change ‖crossK A x y t‖ ≤ _
  rw [crossK_eq _ _ _ hy,norm_mul,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  have he : exp (-(2*π*cosh x)*y) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (mul_nonneg (by positivity) (cosh_pos _).le)) hy.le)
  have hb' := synthesis_bound hb0 hb h hy t
  apply (mul_le_mul (div_le_div_of_nonneg_right hb' (sqrt_nonneg _))
    (mul_le_of_le_one_right (abs_nonneg _) he) (by positivity)
    (div_nonneg ((norm_nonneg _).trans hb') (sqrt_nonneg _))).trans_eq
  dsimp only
  field_simp

lemma crossK_inner (A : ℝ → ℝ) (x t : ℝ) :
    (∫ y in Ioi (0:ℝ), crossK A x y t) = sineK A x t := by
  unfold crossK sineK
  erw [integral_const_mul]
  have h := laplace_transform t x
  push_cast at h ⊢
  rw [← h]
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp
  ring!

theorem crossK_integral (ht : 1 ≤ T) (hw : FastWindow w) (ha : Continuous A)
    (hs : ∀ t, A t^2 = w (t/T) / cosh (π*t)) (x : ℝ) :
    (∫ y in Ioi (0:ℝ), conj (inverseKL A y) / (√y:ℂ) *
      ↑(-(2*π*sinh x) * exp (-(2*π*cosh x)*y))) = ∫ t, sineK A x t := by
  have h := integral_integral_swap (crossK_int ht hw ha hs x)
  simp_rw [crossK_inner] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  simp_rw [crossK_eq A x _ hy]
  erw [integral_mul_const,integral_div,inverseKL,if_pos hy,starRingEnd_self_apply]
  rfl

#print axioms crossK_integral

end Maass.Kuz
