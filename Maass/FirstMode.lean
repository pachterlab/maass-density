import Maass.ConstantTransform
import Maass.HeckeModes

/-!
# Kuznetsov from the first Fourier coefficient

The continuous part is proved. For a joint Hecke basis it suffices
to identify the first positive Fourier coefficient of each wave.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
namespace Maass.Kuz
open Maass.Density

def FirstModes (s : Spectrum) (b : HilbertBasis ℕ ℂ levelCusp) : Prop :=
  ∀ u, ∃ W : Wave, ⇑(b u).val =ᵐ[quotientArea] W.f ∧
    (∀ y : ℝ, 0 < y → W.coeff 1 y = conj (s.first u) * (√y:ℂ) * waveK (s.t u) y) ∧
    ∀ n : ℕ, 0 < n → n ≠ 1 → HeckeEigen W n (conj (s.hecke u n))

variable {s : Spectrum} {b : HilbertBasis ℕ ℂ levelCusp}

lemma FirstModes.probe_eq (hc : FirstModes s b) (F : Test) {n : ℕ} (hn : 0 < n) (u : ℕ) :
    ⟪b u,(packetVector F n).ofLp.1⟫_ℂ =
      conj (s.first u) * Maass.Kuz.eig s u n * modeIntegral F n (s.t u) := by
  obtain ⟨W,hw,h1,he⟩ := hc u
  have hm (y : ℝ) (hy : 0 < y) :
      W.coeff n y = conj (s.first u) * Maass.Kuz.eig s u n * (√y:ℂ) * waveK (s.t u) (n*y) := by
    by_cases h : n = 1
    · subst n
      simpa [Maass.Kuz.eig] using h1 y hy
    simpa only [Maass.Kuz.eig,if_neg h,starRingEnd_self_apply] using
      HeckeEigen.bessel W hn (he n hn h) h1 hy
  rw [packetVector_pos F hn]
  change ⟪b u,levelCusp.orthogonalProjection (vector F hn)⟫_ℂ = _
  rw [← Submodule.adjoint_subtypeL,ContinuousLinearMap.adjoint_inner_right,
    L2.inner_def,← Maass.Kuz.probe_eq F W hn _ _ hm]
  apply integral_congr_ae
  filter_upwards [hw] with z hz
  change ⟪(b u).val z,vector F hn z⟫_ℂ = _
  rw [RCLike.inner_apply,hz]

def firstResolution
    (hc : FirstModes s b) (hu : ∀ u, s.normSq u = 1) : Resolution s b where
  P := packetVector
  amp := eisAmp
  amp_sq := ae_of_all _ eisAmp_sq
  unit := hu
  unfold_one G F _ hn := packet_unfold incomplete_gram prime_pairings G F hn
  cuspidal F _ hn u := hc.probe_eq F hn u
  continuous_part F p hpr j := by
    rw [packetVector_pos F (pow_pos hpr.pos j)]
    exact (incomplete_gram.recover (prime_pairings F p hpr j)).1

theorem first_kuznetsov
    (hc : FirstModes s b) (hu : ∀ u, s.normSq u = 1) (hd : Discrete s)
    {g : ℂ → ℂ} {M : ℕ} (hw : PaleyWiener g M) (hm : 1 ≤ M) :
    PrimePowerKuznetsov s (window g) := by
  apply Maass.Kuz.kuznetsov (firstResolution hc hu) hd
  filter_upwards [window_transforms hw hm] with Y hY
  exact hY.map Transforms.localFormula

#print axioms first_kuznetsov

open Maass.Density.Cuspidal
open scoped Function

/-- The density limit on the concrete cusp space from a first Fourier
mode, the triangular Hecke eigenrelations and the operator and L-function inputs. -/
theorem first_density (K : SurfaceKernel) (T : ℕ → levelCusp →L[ℂ] levelCusp)
    (hp : (cuspOperator K).IsPositive) (hi : Function.Injective (cuspOperator K))
    (hg : ‖cuspOperator K‖ ≤ 4/5)
    (hs : ∀ i, (T i).IsSymmetric)
    (ht : Pairwise (Commute on (fun i => (T i).toLinearMap)))
    (hc : ∀ i, Commute (cuspOperator K).toLinearMap (T i).toLinearMap)
    (first : levelCusp → ℂ) (zeros : levelCusp → ℕ → ℂ)
    {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hcont : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hsupp : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hcusp : ∀ b t a, Realizes (cuspOperator K) T b t a →
      FirstModes (spectrum b t a first zeros) b)
    (hl : ∀ b t a, Realizes (cuspOperator K) T b t a →
      Nonempty (Explicit.MellinData (spectrum b t a first zeros))) :
    ∃ (b : HilbertBasis ℕ ℂ levelCusp) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ),
      Realizes (cuspOperator K) T b t a ∧
      let spec := spectrum b t a first zeros
      Discrete spec ∧ (∀ᶠ Y : ℝ in atTop, trace spec (window h) Y 1 ≠ 0) ∧
      Tendsto (average spec (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
      Tendsto (fun n : ℕ => average spec (window h) F ((2*n+1:ℕ):ℝ))
        atTop (𝓝 (F 0 + test F 0 / 2)) := by
  let m := cuspModel K T hp hi hg hs ht hc
  apply m.from_mellin first zeros hm hw hcont he hsupp _ hl
  intro B t a hr
  apply first_kuznetsov (hcusp B t a hr) _ (hr.discrete m.compact first zeros)
    hw (by omega)
  intro u
  change ‖B u‖ ^ 2 = (1 : ℝ)
  rw [B.orthonormal.1 u, one_pow]

#print axioms first_density

end Maass.Kuz
