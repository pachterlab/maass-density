import Maass.HeightTests
import Maass.OrbitalWindow

/-!
# From scalar Parseval on bounded-height tests to global Plancherel

The input is a norm formula for single functions of bounded height, the
embedding of the cusp space, and Fourier expansions. The continuous
transform on all of L² is constructed by extension. No trace identity,
unfolded coefficients, or global analysis map occurs in the input.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ComplexConjugate
namespace Maass.Kuz
open Maass.Density

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {s : Spectrum} {b : HilbertBasis ℕ ℂ H}

structure ScalarParseval (s : Spectrum) (b : HilbertBasis ℕ ℂ H) where
  inclusion : H →ₗᵢ[ℂ] Surface
  cusp : ℕ → Wave
  representative : ∀ n, ⇑(inclusion (b n)) =ᵐ[quotientArea] (cusp n).f
  cusp_modes : ∀ n, (cusp n).CuspExpansion s n
  eis : ℝ → Wave
  eis_modes : ∀ᵐ t : ℝ, (eis t).EisensteinExpansion t
  square : ∀ v : Surface, BoundedHeight v → MemLp (fun t => probe (eis t) v) 2 volume
  norm : ∀ v : Surface, BoundedHeight v →
    ‖v‖^2 = ‖inclusion.toContinuousLinearMap.adjoint v‖^2 +
      (∫ t, ‖probe (eis t) v‖^2) + ‖⟪constantVector,v⟫_ℂ‖^2

namespace ScalarParseval

variable (d : ScalarParseval s b)

def onTests : heightTests →ₗ[ℂ] Line where
  toFun v := (d.square v v.property).toLp _
  map_add' v w := by
    apply Lp.ext
    filter_upwards [(d.square _ (v+w).property).coeFn_toLp,Lp.coeFn_add
      ((d.square _ v.property).toLp _) ((d.square _ w.property).toLp _),
      (d.square _ v.property).coeFn_toLp,(d.square _ w.property).coeFn_toLp] with t h1 h2 h3 h4
    rw [h1,h2,Pi.add_apply,h3,h4]
    exact map_add (probeMap (d.eis t)) v w
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(d.square _ (c • v).property).coeFn_toLp,Lp.coeFn_smul c
      ((d.square _ v.property).toLp _),(d.square _ v.property).coeFn_toLp] with t h1 h2 h3
    rw [h1,RingHom.id_apply,h2,Pi.smul_apply,h3]
    exact map_smul (probeMap (d.eis t)) c v

theorem onTests_ae (v : heightTests) :
    ⇑(d.onTests v) =ᵐ[volume] fun t => probe (d.eis t) v :=
  (d.square _ v.property).coeFn_toLp

abbrev project := d.inclusion.toContinuousLinearMap.adjoint

theorem onTests_norm (v : heightTests) :
    ‖(v:Surface)‖^2 = ‖d.project v‖^2 + ‖d.onTests v‖^2 + ‖⟪constantVector,v.val⟫_ℂ‖^2 := by
  rw [d.norm v v.property,l2_square (d.onTests v)]
  have h : (∫ t, ‖d.onTests v t‖^2) = ∫ t, ‖probe (d.eis t) v‖^2 :=
    integral_congr_ae ((d.onTests_ae v).mono fun _ he => congrArg (fun x : ℂ => ‖x‖^2) he)
  rw [h]

theorem contraction (v : heightTests) : ‖d.onTests v‖ ≤ ‖(v:Surface)‖ := by
  have h := d.onTests_norm v
  nlinarith [sq_nonneg ‖d.project v‖,sq_nonneg ‖⟪constantVector,v.val⟫_ℂ‖,norm_nonneg (v:Surface)]

def transform : Surface →L[ℂ] Line := d.onTests.extendOfNorm heightTests.subtype

theorem transform_eq (v : heightTests) : d.transform v = d.onTests v :=
  LinearMap.extendOfNorm_eq heightTests_dense ⟨1,fun w => by
    rw [one_mul]; exact d.contraction w⟩ v

theorem full_norm (v : Surface) :
    ‖v‖^2 = ‖d.project v‖^2 + ‖d.transform v‖^2 + ‖⟪constantVector,v⟫_ℂ‖^2 := by
  refine heightTests_dense.induction_on (p := fun w =>
    ‖w‖^2 = ‖d.project w‖^2 + ‖d.transform w‖^2 + ‖⟪constantVector,w⟫_ℂ‖^2)
    v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro w
  rw [Submodule.subtype_apply,d.transform_eq]
  exact d.onTests_norm w

def analysis : Surface →ₗᵢ[ℂ] WithLp 2 (Space H × ℂ) where
  toFun v := WithLp.toLp 2 (WithLp.toLp 2 (d.project v,d.transform v),⟪constantVector,v⟫_ℂ)
  map_add' v w := by
    simp only [map_add,inner_add_right,← WithLp.toLp_add]
    rfl
  map_smul' c v := by
    simp only [map_smul,inner_smul_right,RingHom.id_apply,← WithLp.toLp_smul]
    rfl
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    exact (d.full_norm v).symm

def plancherel : Plancherel s b where
  analysis := d.analysis
  cusp := d.cusp
  eis := d.eis
  amp := eisAmp
  amp_sq := ae_of_all _ eisAmp_sq
  constant_coord v h := by
    change ⟪constantVector,v⟫_ℂ = _
    rw [constantVector_inner,h,mul_zero]
  cusp_coord v u := by
    change ⟪b u,d.project v⟫_ℂ = _
    rw [project,ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [d.representative u] with z hz
    exact (RCLike.inner_apply _ _).trans (by rw [← hz]; rfl)
  eis_coord v hv := by
    change ∀ᵐ t : ℝ, d.transform v t = _
    rw [show d.transform v = d.onTests ⟨v,hv⟩ from d.transform_eq ⟨v,hv⟩]
    exact d.onTests_ae ⟨v,hv⟩
  cusp_fourier u _ hn _ hy := (d.cusp_modes u).coeff hn hy
  eis_fourier p hp j := d.eis_modes.mono fun _ h _ hy => h.coeff hp j hy

#print axioms full_norm
#print axioms plancherel


/-- Only the scalar formula and Fourier expansions are needed for this step. -/
theorem window_kuznetsov (d : ScalarParseval s b) (hu : ∀ u, s.normSq u = 1) (hd : Discrete s)
    {h : ℂ → ℂ} {M : ℕ} (hw : PaleyWiener h M) (hm : 1 ≤ M) :
    PrimePowerKuznetsov s (window h) :=
  d.plancherel.window_kuznetsov hu hd hw hm

#print axioms window_kuznetsov

end ScalarParseval
end Maass.Kuz

open scoped ContDiff
namespace Maass.Density.Cuspidal
open Maass.Kuz

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {R : H →L[ℂ] H} {T : ℕ → H →L[ℂ] H}

/-- The bounded-height norm identity and Fourier expansions supply the global
analysis map. All data must refer to the same eigenbasis. -/
theorem KernelModel.scalar_density (m : KernelModel μ R T)
    (first : H → ℂ) (zeros : H → ℕ → ℂ)
    {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hp : ∀ b t a, Realizes R T b t a →
      Nonempty (ScalarParseval (spectrum b t a first zeros) b))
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

#print axioms KernelModel.scalar_density

end Maass.Density.Cuspidal
