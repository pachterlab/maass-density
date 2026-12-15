import Maass.HeatK
import Maass.KLForward

/-!
# Pairing two heights against Macdonald's kernel

The first interchange uses exponential decay of the Macdonald kernel at
the origin. The second uses the mixed absolute integral for a profile.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate
namespace Maass.Kuz
open Maass.Density

def macPair (F : ℝ → ℂ) (z : ℝ) :=
  ∫ y in Ioi (0:ℝ), F y * (√y:ℂ) / (y:ℂ)^2 *
    ∫ v in Ioi (0:ℝ), conj (F v) / (√v:ℂ) * ↑(macWeight y z v) / (v:ℂ)

def macTest (A : ℝ → ℝ) (y z v t : ℝ) :=
  synthesis A v t / (√v:ℂ) * ↑(macWeight y z v) / (v:ℂ)

variable {A w : ℝ → ℝ} {T y z : ℝ}

lemma mac_decay (hy : 0 < y) (hz : 0 < z) {v : ℝ} (hv : 0 < v) :
    macWeight y z v / v ≤ 1/(π*y*z) := by
  have h : macWeight y z v ≤ exp (-(π*y*z/v)) := by
    rw [macWeight,exp_le_exp,sub_eq_add_neg]
    exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))
  apply (div_le_div_of_nonneg_right h hv.le).trans
  rw [exp_neg,← one_div,div_div]
  apply one_div_le_one_div_of_le (by positivity)
  have he := Real.add_one_le_exp (π*y*z/v)
  have ht := mul_le_mul_of_nonneg_right he hv.le
  rw [add_mul,div_mul_cancel₀ _ hv.ne'] at ht
  linarith

lemma macTest_int (ht : 1 ≤ T) (hw : FastWindow w) (ha : Continuous A)
    (hs : ∀ t, A t^2 = w (t/T) / cosh (π*t)) (hy : 0 < y) (hz : 0 < z) :
    Integrable (Function.uncurry (macTest A y z)) ((volume.restrict (Ioi 0)).prod volume) := by
  obtain ⟨C,d,b,hc,hd,hb0,hb,h⟩ := spectral_decay ht hw hs
  have hi := waveK_int hb0 hb
  unfold IntegrableOn at hi
  apply ((hi.const_mul (C/π^2 * (1/(π*y*z)))).mul_prod (tail_integral hd)).mono'
  · have hm := wave_joint
    unfold Function.uncurry macTest synthesis macWeight
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
    with p hp
  rcases p with ⟨v,t⟩
  have hv : 0 < v := hp
  have he := synthesis_bound hb0 hb h hv t
  change ‖macTest A y z v t‖ ≤ _
  rw [macTest,norm_div,norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg hv.le,
    Real.norm_of_nonneg (show 0 ≤ macWeight y z v by unfold macWeight; positivity),
    mul_div_assoc]
  apply (mul_le_mul (div_le_div_of_nonneg_right he (sqrt_nonneg _)) (mac_decay hy hz hv)
    (by unfold macWeight; positivity)
    (div_nonneg ((norm_nonneg _).trans he) (sqrt_nonneg _))).trans_eq
  dsimp only
  field_simp

lemma mac_inner {F : Profile} (hF : InversePair A F)
    (ht : 1 ≤ T) (hw : FastWindow w) (ha : Continuous A)
    (hs : ∀ t, A t^2 = w (t/T) / cosh (π*t)) (hy : 0 < y) (hz : 0 < z) :
    (∫ v in Ioi (0:ℝ), conj (F v) / (√v:ℂ) * ↑(macWeight y z v) / (v:ℂ)) =
      ∫ t, (↑(t*sinh (π*t)*A t/π^2):ℂ) * (2*waveK t y*waveK t z) := by
  have he := integral_integral_swap (macTest_int ht hw ha hs hy hz)
  refine Eq.trans ?_ (he.trans ?_)
  · refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    rw [hF.inverse _ hv]
    unfold macTest
    erw [integral_div,integral_mul_const,integral_div]
    rfl
  apply integral_congr_ae
  filter_upwards with t
  rw [← macdonald hy hz]
  erw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv' := show 0 < v from hv
  have hn : (↑(√v):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  unfold macTest synthesis
  field_simp


def macMix (A : ℝ → ℝ) (F : Profile) (z y t : ℝ) := 2*waveK t z * mixed A F (y,t)

lemma macMix_int {F : Profile} (hF : InversePair A F) (hz : 0 < z) :
    Integrable (Function.uncurry (macMix A F z)) ((volume.restrict (Ioi 0)).prod volume) := by
  apply (hF.integrable.norm.const_mul (2*‖waveK 0 z‖)).mono'
  · have hm : Measurable (fun p : ℝ × ℝ => waveK p.2 z) :=
      wave_joint.comp (f := fun p : ℝ × ℝ => (z,p.2)) (measurable_const.prodMk measurable_snd)
    exact ((measurable_const.mul hm).aestronglyMeasurable).mul hF.integrable.aestronglyMeasurable
  filter_upwards with p
  change ‖2 * waveK p.2 z * mixed A F p‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_ofNat]
  have h : ‖waveK p.2 z‖ ≤ ‖waveK 0 z‖ := by
    simpa using wave_bound p.2 hz le_rfl (show 0 < π/2 by positivity)
  gcongr

lemma macMix_spectral {F : Profile} (hF : InversePair A F)
    (hs : ∀ t, A t^2 = w (t/T) / cosh (π*t)) (z t : ℝ) :
    (∫ y in Ioi (0:ℝ), macMix A F z y t) =
      (2/(π:ℂ)^2) * (↑(integrand w T t) * waveK t z) := by
  let c := (↑(t*sinh (π*t)*A t/π^2):ℂ)
  have h (y : ℝ) : macMix A F z y t =
      (2*waveK t z*c) * (F y * (√y:ℂ) * waveK t y / (y:ℂ)^2) := by
    unfold macMix mixed synthesis c
    ring
  simp_rw [h]
  erw [integral_const_mul,← hat,hF.forward,integrand,← kernelDensity_eq hs]
  unfold kernelDensity c
  push_cast
  ring

theorem macPair_eq {F : Profile} (hF : InversePair A F)
    (ht : 1 ≤ T) (hw : FastWindow w) (ha : Continuous A)
    (hs : ∀ t, A t^2 = w (t/T) / cosh (π*t)) (hz : 0 < z) :
    macPair F z = heatSpectrum w T z := by
  have hi := integral_integral_swap (macMix_int hF hz)
  simp_rw [macMix_spectral hF hs] at hi
  erw [integral_const_mul] at hi
  refine Eq.trans ?_ hi
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [mac_inner hF ht hw ha hs hy hz]
  erw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold macMix mixed synthesis
  ring!

theorem gaussian_macPair {h g : ℂ → ℂ} {M : ℕ} (hw : PaleyWiener h M) (hm : 1 ≤ M)
    (hg : Differentiable ℂ g) (he : Function.Even g)
    (hr : ∀ x : ℝ, conj (g x) = g x) (hs : ∀ z, h z = g z ^ 2) :
    ∀ᶠ T : ℝ in atTop, ∀ d : ℝ, 0 < d →
      gaussianMean (cosineKernel (signedFactor g T)) d =
        ↑(heatScale d) * macPair (inverseKL (signedFactor g T)) (π/d) := by
  filter_upwards [gaussian_window hw hm,eventually_ge_atTop (1:ℝ)] with T hT ht
  intro d hd
  obtain ⟨F,hF,hi,_⟩ := window_pair hw hm hg he hr hs ht
  have hA := signed_factor_eq hw hm hg he hr hs T
  rw [funext (cosineKernel_eq hA),hT d hd,← hF,
    macPair_eq hi ht (hw.data.fast hm) (factor_smooth hg T).continuous hA (div_pos pi_pos hd)]

#print axioms macPair_eq
#print axioms gaussian_macPair

end Maass.Kuz
