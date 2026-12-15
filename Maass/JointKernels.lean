import Maass.BasisDensity

/-!
# A separating family of compact operators on the cusp space

One can use smoothing operators at several scales. The operators may
have individual kernels and signs. It suffices that a countable
subfamily of compact operators has trivial common kernel. Auxiliary
operators such as reflection need only be bounded and symmetric.
-/
noncomputable section
set_option autoImplicit false
open Module Module.End Maass.Density.Cuspidal
open scoped Function InnerProductSpace
namespace Maass.Kuz
namespace Joint

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Family (ι H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  op : ι → H →L[ℂ] H
  symmetric : ∀ i, (op i).IsSymmetric
  commute : ∀ i j, Commute (op i).toLinearMap (op j).toLinearMap
  probe : ℕ → ι
  compact : ∀ n, IsCompactOperator (op (probe n))
  separates : ∀ x, (∀ n, op (probe n) x = 0) → x = 0

namespace Family

variable (f : Family ι H)

def space (χ : ι → ℂ) := ⨅ i, eigenspace (f.op i).toLinearMap (χ i)

omit [CompleteSpace H] in
lemma mem {χ : ι → ℂ} {x : H} : x ∈ f.space χ ↔ ∀ i, f.op i x = χ i • x := by
  simp only [space,Submodule.mem_iInf,mem_eigenspace_iff,ContinuousLinearMap.coe_coe]

lemma finite (χ : ι → ℂ) : FiniteDimensional ℂ (f.space χ) := by
  by_cases hz : ∀ n, χ (f.probe n) = 0
  · have hbot : f.space χ = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      simpa only [Submodule.mem_bot] using f.separates x (fun n => by rw [f.mem.mp hx,hz,zero_smul])
    rw [hbot]
    infer_instance
  push Not at hz
  obtain ⟨n,hn⟩ := hz
  letI := ContinuousLinearMap.finite_dimensional_eigenspace (f.compact n) _ hn
  exact Submodule.finiteDimensional_of_le
    (show f.space χ ≤ eigenspace (f.op (f.probe n)).toLinearMap (χ (f.probe n))
      from iInf_le _ _)

/-- Diagonalize all operators inside any nonzero smoothing eigenspace. -/
lemma contains (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    eigenspace (f.op (f.probe n)).toLinearMap z ≤ ⨆ χ, f.space χ := by
  let E := eigenspace (f.op (f.probe n)).toLinearMap z
  letI : FiniteDimensional ℂ E :=
    ContinuousLinearMap.finite_dimensional_eigenspace (f.compact n) _ hz
  have stable (i : ι) (x : H) (hx : x ∈ E) : f.op i x ∈ E := by
    apply mem_eigenspace_iff.mpr
    have hh : f.op (f.probe n) (f.op i x) = f.op i (f.op (f.probe n) x) :=
      DFunLike.congr_fun (f.commute _ _).eq x
    have hx' : f.op (f.probe n) x = z • x := mem_eigenspace_iff.mp hx
    change f.op (f.probe n) (f.op i x) = _
    rw [hh,hx',map_smul]
  let S := fun i => (f.op i).toLinearMap.restrict (stable i)
  have comm : Pairwise (Commute on S) := by
    intro i j _
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (f.commute i j).eq x.val)
  have he := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute
    (fun i => (f.symmetric i).restrict_invariant (stable i)) comm
  have hle : (⨆ χ : ι → ℂ, ⨅ i, eigenspace (S i) (χ i)) ≤
      Submodule.comap E.subtype (⨆ χ, f.space χ) := by
    refine iSup_le fun χ y hy => Submodule.mem_comap.mpr ?_
    refine Submodule.mem_iSup_of_mem χ (f.mem.mpr (fun i => ?_))
    exact congrArg Subtype.val (mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hy i))
  rw [he] at hle
  exact fun x hx => hle (show (⟨x,hx⟩ : E) ∈ (⊤ : Submodule ℂ E) from Submodule.mem_top)




theorem dense : (⨆ χ, f.space χ)ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  apply f.separates x
  intro n
  have h := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (f.compact n) (f.symmetric (f.probe n))
  rw [← Submodule.mem_bot ℂ,← h,← Submodule.iInf_orthogonal]
  refine (Submodule.mem_iInf _).mpr fun z => (Submodule.mem_orthogonal _ _).mpr ?_
  intro y hy
  refine (f.symmetric (f.probe n) y x).symm.trans ?_
  change ⟪f.op (f.probe n) y,x⟫_ℂ = 0
  have hz : f.op (f.probe n) y = z • y := mem_eigenspace_iff.mp hy
  rw [hz,inner_smul_left]
  by_cases h0 : z = 0
  · simp [h0]
  rw [(Submodule.mem_orthogonal _ _).mp hx _ (f.contains n h0 hy),mul_zero]

omit [CompleteSpace H] in
lemma countable {A : Type} {v : A → H} (hv : Orthonormal ℂ v)
    (χ : A → ι → ℂ) (hχ : ∀ a, v a ∈ f.space (χ a)) : Countable A := by
  apply Set.countable_univ_iff.mp
  have h (n : ℕ) : {a | 0 < ‖χ a (f.probe n)‖}.Countable := by
    refine (Set.countable_iUnion (fun k : ℕ => (finite_large (f.op (f.probe n))
      (f.compact n) hv (fun a => χ a (f.probe n)) (fun a => f.mem.mp (hχ a) _)
      (1/(k+1:ℝ)) (by positivity)).countable)).mono ?_
    intro a ha
    change 0 < ‖χ a (f.probe n)‖ at ha
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt ha
    exact Set.mem_iUnion.mpr ⟨k,hk.le⟩
  apply (Set.countable_iUnion h).mono
  intro a _
  by_contra h0
  apply hv.ne_zero a
  refine f.separates _ fun n => ?_
  have hn : χ a (f.probe n) = 0 := by
    by_contra hn
    exact h0 (Set.mem_iUnion.mpr ⟨n,norm_pos_iff.mpr hn⟩)
  rw [f.mem.mp (hχ a),hn,zero_smul]

#print axioms dense



theorem basis (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ (b : HilbertBasis ℕ ℂ H) (χ : ℕ → ι → ℂ),
      ∀ u i, f.op i (b u) = χ u i • b u := by
  classical
  letI := f.finite
  let B := fun a => stdOrthonormalBasis ℂ (f.space a)
  let I := Σ a, Fin (finrank ℂ (f.space a))
  let v : I → H := fun i => (B i.1 i.2 : H)
  have ho : OrthogonalFamily ℂ (fun χ => f.space χ) (fun χ => (f.space χ).subtypeₗᵢ) :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces
      (T:=fun i => (f.op i).toLinearMap) f.symmetric
  have hv : Orthonormal ℂ v :=
    ho.orthonormal_sigma_orthonormal (fun a => (B a).orthonormal)
  have hspan : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    refine le_bot_iff.mp (le_trans (Submodule.orthogonal_le ?_) f.dense.le)
    refine iSup_le fun a => ?_
    have hA := (B a).toBasis.span_eq
    rw [OrthonormalBasis.coe_toBasis] at hA
    have hm := congrArg (Submodule.map (f.space a).subtype) hA
    rw [Submodule.map_span,Submodule.map_subtype_top] at hm
    refine hm.ge.trans (Submodule.span_mono ?_)
    rintro x ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨⟨a,j⟩,rfl⟩
  haveI : Countable I := f.countable hv (fun i => i.1) fun i => (B i.1 i.2).property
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
  exact f.mem.mp (B (e n).1 (e n).2).property

#print axioms basis

end Family
end Joint


namespace Joint

variable {ι : Type}

/-- A sequence of square-integrable kernels can supply the compact
subfamily. Neither positivity nor invertibility of a probe is needed. -/
def of_kernels (T : ι → levelCusp →L[ℂ] levelCusp)
    (hs : ∀ i, (T i).IsSymmetric)
    (hc : ∀ i j, Commute (T i).toLinearMap (T j).toLinearMap)
    (p : ℕ → ι) (K : ℕ → SurfaceKernel) (hk : ∀ n, T (p n) = cuspOperator (K n))
    (hd : ∀ x, (∀ n, T (p n) x = 0) → x = 0) : Family ι levelCusp where
  op := T
  symmetric := hs
  commute := hc
  probe := p
  compact n := by
    rw [hk n]
    exact ((Spectra.CompactOperator.isCompactOperator_integralOperator
      (K n)).comp_clm levelCusp.subtypeL).clm_comp levelCusp.subtypeL.adjoint
  separates := hd

/-- Interpret the common eigenvectors pointwise on the surface. -/
def RealizesModes (f : Family ι levelCusp) : Prop :=
  ∀ (v : levelCusp) (χ : ι → ℂ), v ≠ 0 → (∀ i, f.op i v = χ i • v) →
    ∃ (t : ℝ) (a : ℕ → ℂ), 0 ≤ t ∧ Nonempty (GeometricMode v t a)

theorem mode_basis (f : Family ι levelCusp) (h : RealizesModes f) :
    Nonempty ModeBasis := by
  obtain ⟨b,χ,hb⟩ := f.basis levelCusp_infinite
  choose t a ht hm using fun n => h (b n) (χ n) (b.orthonormal.ne_zero n) (hb n)
  exact ⟨⟨b,t,a,ht,fun n => Classical.choice (hm n)⟩⟩

#print axioms of_kernels
#print axioms mode_basis

end Joint

end Maass.Kuz
