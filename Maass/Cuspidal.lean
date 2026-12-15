import Maass.TracePowers
import Spectra.SpectralTheory.IntegralOperatorCompact

/-!
# From an integral operator to a discrete joint spectrum

Spectra supplies compactness for square-integrable kernels. On the intended
cuspidal subspace, R is to be a resolvent and T a commuting family including
the Hecke operators. The construction below is abstract. The kernel, positivity,
gap, commutation laws and infinite dimension must be verified in the application.
-/

noncomputable section
set_option autoImplicit false
open Filter Topology Metric Module Module.End
open scoped Function InnerProductSpace ContDiff
namespace Maass.Density.Cuspidal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Only finitely many vectors of an orthonormal eigenfamily can have
eigenvalues of modulus at least ε. Multiplicities count. -/
theorem finite_large {ι : Type} (R : H →L[ℂ] H) (hc : IsCompactOperator R)
    {v : ι → H} (hv : Orthonormal ℂ v) (z : ι → ℂ) (hz : ∀ i, R (v i) = z i • v i)
    (ε : ℝ) (hε : 0 < ε) : {i | ε ≤ ‖z i‖}.Finite := by
  obtain ⟨K,hK,hsub⟩ := hc.image_closedBall_subset_compact 1
  obtain ⟨s,_,hs,hcov⟩ := finite_approx_of_totallyBounded hK.totallyBounded (ε/2) (by positivity)
  have close (i : ι) : ∃ y : s, dist (R (v i)) y.val < ε/2 := by
    have h := hcov (show R (v i) ∈ K from hsub ⟨v i, by simp [hv.1 i],rfl⟩)
    simp only [Set.mem_iUnion,mem_ball] at h
    obtain ⟨y,hy,hd⟩ := h
    exact ⟨⟨y,hy⟩,hd⟩
  haveI : Finite s := hs
  choose f hf using close
  apply Set.Finite.of_finite_image (f := f) (Set.toFinite _)
  intro i hi j _ heq
  by_contra hij
  have hdist : dist (R (v i)) (R (v j)) < ε := by
    have h := hf i
    rw [heq] at h
    linarith [dist_triangle_right (R (v i)) (R (v j)) (f j).val, hf j]
  rw [dist_eq_norm,hz,hz] at hdist
  have bound := norm_inner_le_norm (𝕜 := ℂ) (v i) (R (v i) - R (v j))
  rw [inner_sub_right,hz,hz,inner_smul_right,inner_smul_right,hv.2 hij,
    inner_self_eq_norm_sq_to_K, hv.1 i] at bound
  simp only [one_pow, RCLike.ofReal_one, mul_one, mul_zero, sub_zero, one_mul] at bound
  exact (not_lt_of_ge hi) (lt_of_le_of_lt bound hdist)

/-- A compact injective operator has only countably many orthonormal
eigenvectors in any one family, even without a separability assumption. -/
theorem countable_indices {ι : Type} (R : H →L[ℂ] H) (hc : IsCompactOperator R)
    (hinj : Function.Injective R) {v : ι → H} (hv : Orthonormal ℂ v)
    (z : ι → ℂ) (hz : ∀ i, R (v i) = z i • v i) : Countable ι := by
  apply Set.countable_univ_iff.mp
  have h : (⋃ n : ℕ, {i | 1 / (n + 1 : ℝ) ≤ ‖z i‖}).Countable :=
    Set.countable_iUnion fun n => (finite_large R hc hv z hz _ (by positivity)).countable
  apply h.mono
  intro i _
  have hp : 0 < ‖z i‖ := by
    apply norm_pos_iff.mpr
    intro he
    exact hv.ne_zero i (hinj (by rw [hz,he,zero_smul,map_zero]))
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hp
  exact Set.mem_iUnion.mpr ⟨n,hn.le⟩

/-- Convert the compactness estimate into escape of the spectral parameters
when the operator represents the resolvent at −1. -/
theorem escapes (R : H →L[ℂ] H) (hc : IsCompactOperator R)
    {v : ℕ → H} (hv : Orthonormal ℂ v) (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hz : ∀ i, R (v i) = (((5/4 + t i ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • v i) :
    Tendsto t atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  have h := finite_large R hc hv _ hz (5/4+a^2)⁻¹ (by positivity)
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [h.eventually_cofinite_notMem] with i hi
  by_contra! hil
  apply hi
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity :
    0 < (5/4 + t i ^ 2 : ℝ)⁻¹)]
  exact inv_anti₀ (by positivity) (add_le_add_right (pow_le_pow_left₀ (ht i) hil.le 2) _)

variable [CompleteSpace H]

/-- Assemble a joint basis, including a separate vector for each occurrence
of a repeated system of eigenvalues. Compactness provides countability. -/
theorem enumerate {A : Type} (E : A → Submodule ℂ H)
    (hfinite : ∀ a, FiniteDimensional ℂ (E a))
    (ho : OrthogonalFamily ℂ (fun a => E a) (fun a => (E a).subtypeₗᵢ))
    (hd : (⨆ a, E a)ᗮ = ⊥) (hinf : ¬ FiniteDimensional ℂ H)
    (R : H →L[ℂ] H) (hc : IsCompactOperator R) (hinj : Function.Injective R)
    (z : A → ℂ) (hz : ∀ a, E a ≤ eigenspace R.toLinearMap (z a)) :
    ∃ (b : HilbertBasis ℕ ℂ H) (a : ℕ → A), ∀ n, b n ∈ E (a n) := by
  classical
  letI := hfinite
  let B := fun a => stdOrthonormalBasis ℂ (E a)
  let I := Σ a, Fin (finrank ℂ (E a))
  let v : I → H := fun i => (B i.1 i.2 : H)
  have hv : Orthonormal ℂ v :=
    ho.orthonormal_sigma_orthonormal (fun a => (B a).orthonormal)
  have hspan : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    refine le_bot_iff.mp (le_trans (Submodule.orthogonal_le ?_) hd.le)
    refine iSup_le fun a => ?_
    have hA := (B a).toBasis.span_eq
    rw [OrthonormalBasis.coe_toBasis] at hA
    have hm := congrArg (Submodule.map (E a).subtype) hA
    rw [Submodule.map_span,Submodule.map_subtype_top] at hm
    refine hm.ge.trans (Submodule.span_mono ?_)
    rintro x ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨⟨a,j⟩,rfl⟩
  haveI : Countable I := countable_indices R hc hinj hv (fun i => z i.1)
    (fun i => mem_eigenspace_iff.mp (hz _ (B i.1 i.2).property))
  haveI : Infinite I := by
    refine ⟨fun h => hinf ?_⟩
    letI := Fintype.ofFinite I
    exact Module.Finite.of_basis (HilbertBasis.mkOfOrthogonalEqBot hv hspan).toOrthonormalBasis.toBasis
  let e : ℕ ≃ I := nonempty_equiv_of_countable.some
  have hs : (Submodule.span ℂ (Set.range (v ∘ e)))ᗮ = ⊥ := by
    rwa [e.surjective.range_comp]
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot (hv.comp e e.injective) hs, fun n => (e n).1, ?_⟩
  intro n
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (B (e n).1 (e n).2).property

/-- Completeness and finite multiplicities give an enumerated simultaneous
eigenbasis. The labels here are still the raw eigenvalues of R and T. -/
theorem joint_basis (R : H →L[ℂ] H) (T : ℕ → H →L[ℂ] H)
    (hr : IsCompactOperator R) (hs : R.IsSymmetric) (hinj : Function.Injective R)
    (ht : ∀ i, (T i).IsSymmetric) (hinf : ¬ FiniteDimensional ℂ H)
    (hd : (⨆ (z : ℂ) (χ : ℕ → ℂ), eigenspace R.toLinearMap z ⊓
      ⨅ i, eigenspace (T i).toLinearMap (χ i))ᗮ = ⊥) :
    ∃ (b : HilbertBasis ℕ ℂ H) (z : ℕ → ℂ) (a : ℕ → ℕ → ℂ),
      (∀ n, R (b n) = z n • b n) ∧ ∀ n i, T i (b n) = a n i • b n := by
  let E := fun p : ℂ × (ℕ → ℂ) => eigenspace R.toLinearMap p.1 ⊓
    ⨅ i, eigenspace (T i).toLinearMap (p.2 i)
  have hdim (p : ℂ × (ℕ → ℂ)) : FiniteDimensional ℂ (E p) := by
    haveI : FiniteDimensional ℂ (eigenspace R.toLinearMap p.1) := by
      by_cases hp : p.1 = 0
      · rw [hp,eigenspace_zero,LinearMap.ker_eq_bot.mpr hinj]
        infer_instance
      exact ContinuousLinearMap.finite_dimensional_eigenspace hr _ hp
    exact Submodule.finiteDimensional_of_le (show E p ≤ eigenspace R.toLinearMap p.1 from inf_le_left)
  have ho : OrthogonalFamily ℂ (fun a => E a) (fun a => (E a).subtypeₗᵢ) := by
    apply OrthogonalFamily.of_pairwise
    intro i j hij v hv w hw
    rcases (not_and_or.mp (mt Prod.ext_iff.mpr hij)) with h|h
    · exact hs.orthogonalFamily_eigenspaces.pairwise h hv.1 w hw.1
    · exact (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces
        (T := fun i => (T i).toLinearMap) ht).pairwise h hv.2 w hw.2
  have hf : (⨆ p, E p)ᗮ = ⊥ := by rw [iSup_prod]; exact hd
  obtain ⟨b,p,hp⟩ := enumerate E hdim ho hf hinf R hr hinj Prod.fst (fun _ => inf_le_left)
  exact ⟨b,fun n => (p n).1,fun n => (p n).2,
    fun n => mem_eigenspace_iff.mp (hp n).1, fun n i =>
      mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (hp n).2 i)⟩

omit [CompleteSpace H] in
/-- Each Hecke index has a uniform bound without any growth hypothesis
in the index. -/
theorem eigenvalue_bound (A : H →L[ℂ] H) {v : H} (hv : ‖v‖ = 1)
    {z : ℂ} (hz : A v = z • v) : ‖z‖ ≤ ‖A‖ := by
  simpa only [hz,norm_smul,hv,mul_one] using A.le_opNorm v

omit [CompleteSpace H] in
/-- For R = (1 + Δ)⁻¹, the hypothesis ‖R‖ ≤ 4/5 encodes the lower bound
Δ ≥ 1/4. This proof does not establish the gap on the modular surface. -/
theorem parameter (R : H →L[ℂ] H) (hp : R.IsPositive) (hinj : Function.Injective R)
    (hgap : ‖R‖ ≤ 4/5) {v : H} (hv : ‖v‖ = 1) {z : ℂ} (hz : R v = z • v) :
    ∃ t : ℝ, 0 ≤ t ∧ z = (((5/4 + t ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
  have h := hp.inner_nonneg_right v
  rw [hz,inner_smul_right,inner_self_eq_norm_sq_to_K,hv,RCLike.ofReal_one,one_pow,mul_one] at h
  obtain ⟨h0,him⟩ := Complex.nonneg_iff.mp h
  have hre : (z.re : ℂ) = z := Complex.ext rfl him
  have hpos : 0 < z.re := by
    refine lt_of_le_of_ne h0 fun he => ?_
    have hzero : z = 0 := by rw [← hre,← he,Complex.ofReal_zero]
    have : v = 0 := hinj (by rw [hz,hzero,zero_smul,map_zero])
    simp [this] at hv
  have hbound : z.re ≤ (5/4 : ℝ)⁻¹ :=
    (Complex.re_le_norm z).trans ((eigenvalue_bound R hv hz).trans (hgap.trans (by norm_num)))
  have hl : 0 ≤ z.re⁻¹ - 5/4 := sub_nonneg.mpr ((le_inv_comm₀ hpos (by norm_num)).mp hbound)
  refine ⟨_, Real.sqrt_nonneg (z.re⁻¹ - 5/4), ?_⟩
  rw [Real.sq_sqrt hl,add_sub_cancel,inv_inv,hre]

/-- The coefficient and zero maps still need their automorphic interpretation.
The basis itself determines the norms and the Hecke eigenvalues. -/
def spectrum (b : HilbertBasis ℕ ℂ H) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ)
    (first : H → ℂ) (zeros : H → ℕ → ℂ) : Spectrum where
  t := t
  first := first ∘ b
  normSq := fun n => ‖b n‖ ^ 2
  hecke := a
  rho := zeros ∘ b

/-- An orthonormal simultaneous eigenbasis with the resolvent parameterization. -/
structure Realizes (R : H →L[ℂ] H) (T : ℕ → H →L[ℂ] H)
    (b : HilbertBasis ℕ ℂ H) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ) : Prop where
  nonneg : ∀ n, 0 ≤ t n
  resolvent : ∀ n, R (b n) = (((5/4 + t n ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • b n
  hecke : ∀ n i, T i (b n) = a n i • b n

omit [CompleteSpace H] in
theorem Realizes.discrete {R : H →L[ℂ] H} {T : ℕ → H →L[ℂ] H}
    {b : HilbertBasis ℕ ℂ H} {t : ℕ → ℝ} {a : ℕ → ℕ → ℂ} (hb : Realizes R T b t a)
    (hc : IsCompactOperator R) (first : H → ℂ) (zeros : H → ℕ → ℂ) :
    Discrete (spectrum b t a first zeros) := by
  refine ⟨hb.nonneg,escapes R hc b.orthonormal t hb.nonneg hb.resolvent,?_,?_⟩
  · intro n
    simp [spectrum,b.orthonormal.1 n]
  · exact fun i => ⟨‖T i‖,fun n => eigenvalue_bound (T i) (b.orthonormal.1 n) (hb.hecke n i)⟩

open MeasureTheory Spectra.CompactOperator

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- A square-integrable kernel can act on an ambient space. The maps U and V
allow restriction to a closed subspace and projection back to it. -/
theorem compressed_kernel (K : Lp ℂ 2 (μ.prod μ))
    (U : H →L[ℂ] Lp ℂ 2 μ) (V : Lp ℂ 2 μ →L[ℂ] H)
    (R : H →L[ℂ] H) (hR : R = V.comp ((integralOperator K).comp U))
    (hs : R.IsSymmetric) :
    IsCompactOperator R ∧
    (⨆ z : ℂ, eigenspace R.toLinearMap z)ᗮ = ⊥ ∧
    (∀ z : ℂ, z ≠ 0 → FiniteDimensional ℂ (eigenspace R.toLinearMap z)) := by
  have hc : IsCompactOperator R := by
    rw [hR]
    exact ((isCompactOperator_integralOperator K).comp_clm U).clm_comp V
  exact ⟨hc, ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs,
    fun z hz => ContinuousLinearMap.finite_dimensional_eigenspace hc z hz⟩

theorem joint_eigen (R : H →L[ℂ] H) (hR : IsCompactOperator R) (z : ℂ) (hz : z ≠ 0)
    (T : ℕ → Module.End ℂ (eigenspace R.toLinearMap z))
    (hs : ∀ n, (T n).IsSymmetric) (hc : Pairwise (Commute on T)) :
    (⨆ χ : ℕ → ℂ, ⨅ n, eigenspace (T n) (χ n)) = ⊤ := by
  letI := ContinuousLinearMap.finite_dimensional_eigenspace hR z hz
  exact LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs hc

/-- The joint eigenspaces have dense span. Injectivity removes the zero eigenspace. -/
theorem joint_dense (K : Lp ℂ 2 (μ.prod μ))
    (U : H →L[ℂ] Lp ℂ 2 μ) (V : Lp ℂ 2 μ →L[ℂ] H)
    (R : H →L[ℂ] H) (hR : R = V.comp ((integralOperator K).comp U))
    (hs : R.IsSymmetric) (hinj : Function.Injective R)
    (T : ℕ → Module.End ℂ H) (ht : ∀ n, (T n).IsSymmetric)
    (hc : Pairwise (Commute on T)) (hr : ∀ n, Commute R.toLinearMap (T n)) :
    (⨆ (z : ℂ) (χ : ℕ → ℂ), eigenspace R.toLinearMap z ⊓
      ⨅ n, eigenspace (T n) (χ n))ᗮ = ⊥ := by
  obtain ⟨hcomp,hfull,_⟩ := compressed_kernel K U V R hR hs
  refine le_bot_iff.mp (le_trans (Submodule.orthogonal_le ?_) hfull.le)
  refine iSup_le fun z => ?_
  by_cases hz : z = 0
  · rw [hz,eigenspace_zero,LinearMap.ker_eq_bot.mpr hinj]
    exact bot_le
  refine le_trans ?_ (le_iSup _ z)
  let E := eigenspace R.toLinearMap z
  have stable (n : ℕ) (x : H) (hx : x ∈ E) : T n x ∈ E := by
    apply mem_eigenspace_iff.mpr
    have hh : R.toLinearMap (T n x) = T n (R.toLinearMap x) :=
      DFunLike.congr_fun (hr n).eq x
    rw [hh,mem_eigenspace_iff.mp hx,map_smul]
  let S := fun n => (T n).restrict (stable n)
  have commute : Pairwise (Commute on S) := by
    intro i j hij
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (hc hij).eq x.val)
  have h := joint_eigen R hcomp z hz S (fun n => (ht n).restrict_invariant (stable n)) commute
  intro x hx
  have hle : (⨆ χ : ℕ → ℂ, ⨅ n, eigenspace (S n) (χ n)) ≤
      Submodule.comap E.subtype
        (⨆ χ : ℕ → ℂ, E ⊓ ⨅ n, eigenspace (T n) (χ n)) := by
    refine iSup_le fun χ y hy => Submodule.mem_comap.mpr ?_
    refine Submodule.mem_iSup_of_mem χ ⟨y.property, (Submodule.mem_iInf _).mpr (fun n => ?_)⟩
    exact mem_eigenspace_iff.mpr (congrArg Subtype.val
      (mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hy n)))
  rw [h] at hle
  exact hle (show (⟨x,hx⟩ : E) ∈ (⊤ : Submodule ℂ E) from Submodule.mem_top)

/-- Operator hypotheses for the intended cuspidal resolvent and Hecke family.
No enumeration or asymptotic hypothesis is part of this input. -/
structure KernelModel (μ : Measure X) [SigmaFinite μ]
    (R : H →L[ℂ] H) (T : ℕ → H →L[ℂ] H) where
  kernel : Lp ℂ 2 (μ.prod μ)
  U : H →L[ℂ] Lp ℂ 2 μ
  V : Lp ℂ 2 μ →L[ℂ] H
  factor : R = V.comp ((integralOperator kernel).comp U)
  infinite : ¬ FiniteDimensional ℂ H
  positive : R.IsPositive
  injective : Function.Injective R
  gap : ‖R‖ ≤ 4/5
  symmetric : ∀ i, (T i).IsSymmetric
  pairwise : Pairwise (Commute on (fun i => (T i).toLinearMap))
  commute : ∀ i, Commute R.toLinearMap (T i).toLinearMap

variable {R : H →L[ℂ] H} {T : ℕ → H →L[ℂ] H}

theorem KernelModel.compact (m : KernelModel μ R T) : IsCompactOperator R :=
  (compressed_kernel m.kernel m.U m.V R m.factor m.positive.isSymmetric).1

/-- Construct a full joint basis and verify all four conditions in Discrete. -/
theorem KernelModel.basis (m : KernelModel μ R T) :
    ∃ (b : HilbertBasis ℕ ℂ H) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ),
      Realizes R T b t a ∧ ∀ first zeros, Discrete (spectrum b t a first zeros) := by
  have hd := joint_dense m.kernel m.U m.V R m.factor m.positive.isSymmetric
    m.injective (fun i => (T i).toLinearMap) m.symmetric m.pairwise m.commute
  obtain ⟨b,z,a,hz,ha⟩ := joint_basis R T m.compact m.positive.isSymmetric
    m.injective m.symmetric m.infinite hd
  choose t ht he using fun n =>
    parameter R m.positive m.injective m.gap (b.orthonormal.1 n) (hz n)
  have hb : Realizes R T b t a := ⟨ht, fun n => by rw [hz,he], ha⟩
  exact ⟨b,t,a,hb,hb.discrete m.compact⟩

/-- Transfer the density result to a system of operators. In applications
index 0 can include reflection, so that each vector has definite parity.
Both remaining identities concern the very same eigenbasis and data. -/
theorem KernelModel.harmonic (m : KernelModel μ R T)
    (first : H → ℂ) (zeros : H → ℕ → ℂ)
    {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (htr : ∀ b t a, Realizes R T b t a →
      PrimePowerKuznetsov (spectrum b t a first zeros) (window h))
    (hf : ∀ b t a, Realizes R T b t a → ∀ d : ℝ, 0 < d → d < radius M →
      tsupport F ⊆ Set.Icc (-d) d → HeckeFormula (spectrum b t a first zeros) F d) :
    ∃ (b : HilbertBasis ℕ ℂ H) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ),
      Realizes R T b t a ∧
      let s := spectrum b t a first zeros
      Discrete s ∧ (∀ᶠ Y : ℝ in atTop, trace s (window h) Y 1 ≠ 0) ∧
      Tendsto (average s (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
      Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
        atTop (𝓝 (F 0 + test F 0 / 2)) := by
  obtain ⟨b,t,a,hb,hd⟩ := m.basis
  exact ⟨b,t,a,hb,hd first zeros,harmonic_one_level hm hw hc he hs (hd first zeros)
    (htr b t a hb) (hf b t a hb)⟩

#print axioms compressed_kernel
#print axioms joint_dense
#print axioms KernelModel.basis
#print axioms KernelModel.harmonic

end Maass.Density.Cuspidal
