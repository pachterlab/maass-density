import Maass.HeatOrbit
import Maass.MacPair

/-!
# Uniqueness of Gaussian means and the local orbital identity

After r = q², the Gaussian means become Laplace transforms. Continue
from the positive real line to the right half-plane and use Fourier
inversion on a vertical line to recover every positive radius.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set FourierTransform
open scoped ComplexConjugate ContDiff
namespace Maass.Kuz
open Maass.Density

def lapTerm (f : ℝ → ℂ) (z : ℂ) (r : ℝ) := f r * Complex.exp (-z*r)
def lap (f : ℝ → ℂ) (z : ℂ) := ∫ r in Ioi (0:ℝ), lapTerm f z r

variable {f g : ℝ → ℂ}

lemma LaplaceReady.sub (hf : LaplaceReady f) (hg : LaplaceReady g) :
    LaplaceReady (fun x => f x - g x) := by
  refine ⟨hf.1.sub hg.1,fun d hd => ?_⟩
  simp_rw [sub_mul]
  exact (hf.2 d hd).sub (hg.2 d hd)

lemma lapTerm_norm (f : ℝ → ℂ) (z : ℂ) (r : ℝ) :
    ‖lapTerm f z r‖ = ‖f r‖ * exp (-z.re*r) := by
  simp [lapTerm,Complex.norm_exp,Complex.mul_re]

lemma lap_analytic (hf : LaplaceReady f) : AnalyticOnNhd ℂ (lap f) {z | 0 < z.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro z hz
  change 0 < z.re at hz
  let d := z.re/4
  have hd : 0 < d := by unfold d; positivity
  have hn : {w : ℂ | 2*d < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 2*d < z.re by unfold d; linarith)
  let D := fun (w : ℂ) (r : ℝ) => lapTerm f w r * (-↑r)
  have hi := hf.2 d hd
  have hi' := hf.2 z.re hz
  unfold IntegrableOn at hi hi'
  have hm := hf.1.aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hm' (w : ℂ) : AEStronglyMeasurable (lapTerm f w) (volume.restrict (Ioi 0)) :=
    hm.mul (show AEStronglyMeasurable (fun r : ℝ => Complex.exp (-w*r))
      (volume.restrict (Ioi 0)) by fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := lapTerm f) (F' := D)
    hn (.of_forall hm') ?_ ?_ ?_ (hi.norm.div_const d) ?_).2.differentiableAt.differentiableWithinAt
  · refine hi'.norm.mono' (hm' _) (ae_of_all _ fun r => ?_)
    rw [lapTerm_norm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  · exact (hm' _).mul (show AEStronglyMeasurable (fun r : ℝ => -(r:ℂ))
      (volume.restrict (Ioi 0)) by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    intro w hw
    change 2*d < w.re at hw
    change 0 < r at hr
    have he : exp (-w.re*r) * r ≤ exp (-d*r)/d := by
      rw [le_div_iff₀ hd,mul_assoc]
      calc
        _ ≤ exp (-w.re*r) * exp (d*r) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (d*r)]) (exp_pos _).le
        _ ≤ _ := by rw [← exp_add,exp_le_exp]; nlinarith
    rw [show D w r = lapTerm f w r * (-↑r) by rfl,norm_mul,norm_neg,Complex.norm_real,
      Real.norm_of_nonneg hr.le,lapTerm_norm,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le,mul_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  filter_upwards with r
  intro w _
  convert (((hasDerivAt_id' w).neg.mul_const (r:ℂ)).cexp.const_mul (f r)) using 1
  simp only [D,lapTerm,Pi.neg_apply]
  ring

lemma lap_vanish (hf : LaplaceReady f) (h : ∀ d : ℝ, 0 < d → lap f d = 0) :
    ∀ z : ℂ, 0 < z.re → lap f z = 0 := by
  have hc : IsPreconnected {z : ℂ | 0 < z.re} :=
    (convex_halfSpace_gt (Complex.reLm.isLinear) 0).isPreconnected
  have hl : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using (ne_of_gt (show 1 < x from hx))
  have he : ∃ᶠ z in 𝓝[≠] (1:ℂ), lap f z = 0 := by
    apply hl.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with x hx using h x (zero_lt_one.trans hx)
  exact fun _ hz => (lap_analytic hf).eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => 0) analyticOnNhd_const hc (by simp) he hz



def lapLine (f : ℝ → ℂ) := (Ioi (0:ℝ)).indicator (fun r => f r * ↑(exp (-1*r)))

lemma lap_fourier (f : ℝ → ℂ) (t : ℝ) :
    𝓕 (lapLine f) t = lap f (1 + (2*π*t:ℂ)*Complex.I) := by
  rw [Real.fourier_eq',lap,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : r ∈ Ioi (0:ℝ)
  · rw [lapLine,indicator_of_mem hr,indicator_of_mem hr,lapTerm,smul_eq_mul,
      mul_left_comm,Complex.ofReal_exp,← Complex.exp_add,
      show inner ℝ r t = t*r by rfl]
    congr 2
    push_cast
    ring
  simp [lapLine,hr]

theorem lap_unique (hf : LaplaceReady f) (h : ∀ d : ℝ, 0 < d → lap f d = 0)
    {r : ℝ} (hr : 0 < r) : f r = 0 := by
  have hi : Integrable (lapLine f) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (hf.2 1 one_pos)
  have hz : 𝓕 (lapLine f) = (0 : ℝ → ℂ) := by
    ext t : 1
    rw [lap_fourier]
    exact lap_vanish hf h _ (by simp)
  have hc : ContinuousAt (lapLine f) r := by
    have h1 := (hf.1 r hr).continuousAt (Ioi_mem_nhds hr)
    apply (h1.mul (show ContinuousAt (fun r : ℝ => (↑(exp (-1*r)):ℂ)) r by fun_prop)).congr
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (indicator_of_mem hx _).symm
  have hi' : Integrable (𝓕 (lapLine f)) := by rw [hz]; exact integrable_zero _ _ _
  have he := hi.fourierInv_fourier_eq hi' hc
  rw [hz,Real.fourierInv_eq_fourier_neg,Real.fourier_eq',lapLine,indicator_of_mem
    (show r ∈ Ioi (0:ℝ) from hr)] at he
  simpa [(exp_pos (-r)).ne'] using he.symm

lemma lap_mean (B : ℝ → ℂ) (d : ℝ) :
    gaussianMean B d = lap (heatInput B) d := by
  refine (integral_sq_full (fun r => B r * ↑(exp (-d*r)))).trans ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [lapTerm,heatInput,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

theorem gaussian_unique (hf : LaplaceReady (heatInput f)) (hg : LaplaceReady (heatInput g))
    (h : ∀ d : ℝ, 0 < d → gaussianMean f d = gaussianMean g d) {r : ℝ} (hr : 0 < r) :
    f r = g r := by
  have he (d : ℝ) (hd : 0 < d) : lap (fun x => heatInput f x - heatInput g x) d = 0 := by
    have hh := h d hd
    rw [lap_mean,lap_mean] at hh
    apply Eq.trans _ (sub_eq_zero.mpr hh)
    have hi (B : ℝ → ℂ) (hb : LaplaceReady B) :
        Integrable (lapTerm B d) (volume.restrict (Ioi 0)) := by
      refine (hb.2 d hd).congr ?_
      filter_upwards with x
      simp [lapTerm]
    rw [lap,lap,lap,← integral_sub (hi _ hf) (hi _ hg)]
    exact integral_congr_ae (ae_of_all _ fun x => sub_mul _ _ _)
  have ha := sub_eq_zero.mp (lap_unique (hf.sub hg) he hr)
  exact (div_left_inj' (show (↑(√r):ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr
    (by positivity))).mp ha

#print axioms gaussian_unique


lemma local_ready {w : ℝ → ℝ} {T : ℝ} (hi : Integrable (transform w T)) :
    LaplaceReady (heatInput (localKernel w T)) := by
  let H := fun r v : ℝ => transform w T v * cos (4*π*√r*cosh v)
  have hb (r v : ℝ) : ‖H r v‖ ≤ ‖transform w T v‖ := by
    unfold H
    rw [norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  have hc : Continuous (localKernel w T) := by
    refine continuous_iff_continuousAt.mpr fun r => ?_
    have h : ContinuousAt (fun s => ∫ v, H s v) r := by
      refine tendsto_integral_filter_of_dominated_convergence (F := H) (f := H r)
        _ ?_ (.of_forall fun s => ae_of_all _ (hb s)) hi.norm ?_
      · exact .of_forall fun s => hi.aestronglyMeasurable.mul
          (show AEStronglyMeasurable (fun v => cos (4*π*√s*cosh v)) volume by fun_prop)
      filter_upwards with v
      exact (show Continuous (fun s => H s v) by unfold H; fun_prop).continuousAt
    exact Complex.continuous_ofReal.continuousAt.comp h
  constructor
  · intro r hr
    have h0 : 0 < r := hr
    exact ((hc.continuousAt.div (show ContinuousAt (fun x : ℝ => (√x:ℂ)) r by fun_prop)
      (Complex.ofReal_ne_zero.mpr (by positivity))).continuousWithinAt)
  intro d hd
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (show -1 < -(1/2:ℝ) by norm_num)
    (le_refl (1:ℝ)) hd
  simp only [rpow_one] at h
  unfold IntegrableOn at *
  refine (h.const_mul (∫ v, ‖transform w T v‖)).mono' ?_ ?_
  · unfold heatInput
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0 < r at hr
  rw [norm_mul,heatInput,norm_div,localKernel,osc,Complex.norm_real,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg (exp_pos _).le,
    rpow_neg hr.le,← sqrt_eq_rpow]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (norm_integral_le_of_norm_le hi.norm (ae_of_all _ (hb r))) (sqrt_nonneg _))
    (exp_pos _).le).trans_eq
  ring

lemma gaussian_pair (F : Profile) {d : ℝ} (hd : 0 < d) :
    conj (gaussianMean (pairF F F) d) = ↑(heatScale d) * macPair F (π/d) := by
  rw [orbitHeat_reduce F hd,macPair]
  erw [← integral_conj (𝕜 := ℂ) (μ := volume.restrict (Ioi (0:ℝ))),← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy' : 0 < y := hy
  erw [← integral_conj (𝕜 := ℂ) (μ := volume.restrict (Ioi (0:ℝ))),← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv' : 0 < v := hv
  simp only [map_mul,map_div₀,Complex.conj_ofReal,starRingEnd_self_apply,
    Real.sqrt_mul hy'.le,Complex.ofReal_mul]
  have hy0 := Complex.ofReal_ne_zero.mpr hy'.ne'
  have hv0 := Complex.ofReal_ne_zero.mpr hv'.ne'
  have hsq : (↑(√y):ℂ)^2 = ↑y := by rw [← Complex.ofReal_pow,sq_sqrt hy'.le]
  have hn : (↑(√y):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hn' : (↑(√v):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp
  rw [hsq]
  ring

lemma gaussian_cosine_real (A : ℝ → ℝ) (d : ℝ) :
    conj (gaussianMean (cosineKernel A) d) = gaussianMean (cosineKernel A) d := by
  unfold gaussianMean
  erw [← integral_conj (𝕜 := ℂ) (μ := (volume : Measure ℝ))]
  simp only [cosineKernel,map_mul,Complex.conj_ofReal]
  rfl


variable {h : ℂ → ℂ} {M : ℕ}

/-- The local orbital identity. All window and scale dependence is explicit.
Only the hypotheses on the test window are used here. -/
theorem orbital_window (hw : PaleyWiener h M) (hm : 1 ≤ M) : OrbitalFor h := by
  intro g hg he hr hs
  have ha := hw.data.admissible hm
  have hev := even_window hw.data.even
  obtain ⟨_,_,hg'⟩ := transform_moments ha hev (hw.data.vanishes hm)
    (transform_decay ha hev hw.strip_bounds)
  filter_upwards [gaussian_macPair hw hm hg he hr hs,hg',eventually_ge_atTop (1:ℝ)]
    with T hT hT' ht
  have hi := (hT'.1 0 (Nat.zero_le _)).1
  simp only [pow_zero,mul_one] at hi
  obtain ⟨F,hF⟩ := inverse_profile hw hm hg he hr hs ht
  let A := signedFactor g T
  have hK : LaplaceReady (heatInput (cosineKernel A)) := by
    rw [show cosineKernel A = localKernel (window h) T from funext
      (cosineKernel_eq (signed_factor_eq hw hm hg he hr hs T))]
    exact local_ready hi
  have hG (d : ℝ) (hd : 0 < d) :
      gaussianMean (pairF F F) d = gaussianMean (cosineKernel A) d := by
    apply (starRingEnd ℂ).injective
    rw [gaussian_pair F hd,gaussian_cosine_real,hF]
    exact (hT d hd).symm
  intro r hr'
  have hh := gaussian_unique (pair_ready F) hK hG hr'
  unfold pairF dualF at hh
  rw [hF] at hh
  exact hh

theorem window_transforms (hw : PaleyWiener h M) (hm : 1 ≤ M) :
    ∀ᶠ T : ℝ in atTop, Nonempty (Transforms (window h) T) :=
  transforms_of_inversion hw hm (inversion_of_identities hw hm
    (identities_of_orbital hw hm (orbital_window hw hm)))

/-- The trace formula for these windows now needs only the normalized
spectral decomposition of the surface and discreteness. -/
theorem Plancherel.window_kuznetsov {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {s : Spectrum} {b : HilbertBasis ℕ ℂ H} (d : Plancherel s b)
    (hu : ∀ u, s.normSq u = 1) (hd : Discrete s) (hw : PaleyWiener h M)
    (hm : 1 ≤ M) : PrimePowerKuznetsov s (window h) :=
  d.kuznetsov hu hd (window_transforms hw hm)

#print axioms orbital_window
#print axioms window_transforms
#print axioms Plancherel.window_kuznetsov

end Maass.Kuz

open scoped ContDiff
namespace Maass.Density.Cuspidal
open Maass.Kuz

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {R : H →L[ℂ] H} {T : ℕ → H →L[ℂ] H}

/-- The window transforms are now proved from the weight hypotheses.
The model, Plancherel and Mellin data must describe the same spectrum. -/
theorem KernelModel.spectral_density (m : KernelModel μ R T)
    (first : H → ℂ) (zeros : H → ℕ → ℂ)
    {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hp : ∀ b t a, Realizes R T b t a →
      Nonempty (Plancherel (spectrum b t a first zeros) b))
    (hl : ∀ b t a, Realizes R T b t a →
      Nonempty (Explicit.MellinData (spectrum b t a first zeros))) :
    ∃ (b : HilbertBasis ℕ ℂ H) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ),
      Realizes R T b t a ∧
      let s := spectrum b t a first zeros
      Discrete s ∧ (∀ᶠ Y : ℝ in atTop, trace s (window h) Y 1 ≠ 0) ∧
      Tendsto (average s (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
      Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
        atTop (𝓝 (F 0 + test F 0 / 2)) := by
  apply m.from_mellin first zeros hm hw hc he hs _ hl
  intro b t a hr
  obtain ⟨d⟩ := hp b t a hr
  apply d.window_kuznetsov _ (hr.discrete m.compact first zeros) hw (by omega)
  intro u
  simp [spectrum,b.orthonormal.1 u]

#print axioms KernelModel.spectral_density

end Maass.Density.Cuspidal
