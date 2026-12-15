import Maass.OddCusp

/-!
# Transfer by matching Gram matrices

Pairing two families with identical Gram matrices identifies the closed
spans. Projection onto the closed span of the pairs implements this
identification without choosing coordinates or assuming totality in
either ambient Hilbert space.
-/
noncomputable section
set_option autoImplicit false
open Set
open scoped InnerProductSpace
namespace Maass.Kuz

namespace Gram

variable {ι E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    {a : ι → E} {b : ι → D}

abbrev SumSpace (E D : Type) := WithLp 2 (E × D)
def pair (x : E) (y : D) : SumSpace E D := WithLp.toLp 2 (x,y)

def nullSpace (a : ι → E) : Submodule ℂ E := (Submodule.span ℂ (range a))ᗮ

lemma null_iff {x : E} : x ∈ nullSpace a ↔ ∀ i, ⟪x,a i⟫_ℂ = 0 := by
  rw [nullSpace,Submodule.mem_orthogonal']
  constructor
  · exact fun h i => h _ (Submodule.subset_span ⟨i,rfl⟩)
  intro h w hw
  apply (show Submodule.span ℂ (range a) ≤ LinearMap.ker (innerSL ℂ x).toLinearMap
    from Submodule.span_le.mpr ?_) hw
  rintro _ ⟨i,rfl⟩
  exact h i

def graph (a : ι → E) (b : ι → D) : Submodule ℂ (SumSpace E D) :=
  (nullSpace (fun i => pair (a i) (b i)))ᗮ

lemma generator (a : ι → E) (b : ι → D) (i : ι) : pair (a i) (b i) ∈ graph a b :=
  fun _ hz => (null_iff.mp hz) i

lemma transfer {z : SumSpace E D} (hz : z ∈ graph a b) {x : E} {y : D}
    (h : ∀ i, ⟪x,a i⟫_ℂ = ⟪y,b i⟫_ℂ) :
    ⟪x,z.ofLp.1⟫_ℂ = ⟪y,z.ofLp.2⟫_ℂ := by
  have hp : pair x (-y) ∈ nullSpace (fun i => pair (a i) (b i)) := by
    apply null_iff.mpr
    intro i
    rw [WithLp.prod_inner_apply]
    change ⟪x,a i⟫_ℂ + ⟪-y,b i⟫_ℂ = 0
    rw [inner_neg_left,h,add_neg_cancel]
  have he := (Submodule.mem_orthogonal _ _).mp hz _ hp
  rw [WithLp.prod_inner_apply] at he
  change ⟪x,z.ofLp.1⟫_ℂ + ⟪-y,z.ofLp.2⟫_ℂ = 0 at he
  rwa [inner_neg_left,← sub_eq_add_neg,sub_eq_zero] at he

lemma left_mem {z : SumSpace E D} (hz : z ∈ graph a b) :
    z.ofLp.1 ∈ (nullSpace a)ᗮ := by
  intro x hx
  rw [transfer hz (y := 0) (fun i => by rw [null_iff.mp hx i,inner_zero_left]),inner_zero_left]

lemma right_mem {z : SumSpace E D} (hz : z ∈ graph a b) :
    z.ofLp.2 ∈ (nullSpace b)ᗮ := by
  intro y hy
  rw [← transfer hz (x := 0) (fun i => by rw [null_iff.mp hy i,inner_zero_left]),inner_zero_left]

def Matches (a : ι → E) (b : ι → D) : Prop :=
  ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ

lemma Matches.inner (h : Matches a b) {z w : SumSpace E D}
    (hz : z ∈ graph a b) (hw : w ∈ graph a b) :
    ⟪z.ofLp.1,w.ofLp.1⟫_ℂ = ⟪z.ofLp.2,w.ofLp.2⟫_ℂ := by
  apply transfer hw
  intro i
  rw [← inner_conj_symm,transfer hz (h i),inner_conj_symm]

variable [CompleteSpace E] [CompleteSpace D]

instance graph_complete (a : ι → E) (b : ι → D) : CompleteSpace (graph a b) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

instance null_complete (a : ι → E) : CompleteSpace (nullSpace a) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

def lift (a : ι → E) (b : ι → D) (v : E) : SumSpace E D :=
  (graph a b).starProjection (pair v 0) + (graph a b).starProjection (pair v 0)

lemma lift_mem (a : ι → E) (b : ι → D) (v : E) : lift a b v ∈ graph a b :=
  (graph a b).add_mem (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)

def image (a : ι → E) (b : ι → D) (v : E) : D := (lift a b v).ofLp.2

lemma Matches.residual (h : Matches a b) (v : E) :
    v - (lift a b v).ofLp.1 ∈ nullSpace a := by
  apply null_iff.mpr
  intro i
  let p := (graph a b).starProjection (pair v 0)
  have hm : p ∈ graph a b := Submodule.starProjection_apply_mem _ _
  have hp := Submodule.starProjection_inner_eq_zero (K := graph a b) (pair v 0) _ (generator a b i)
  rw [inner_sub_left,WithLp.prod_inner_apply,WithLp.prod_inner_apply,
    h.inner hm (generator a b i)] at hp
  change ⟪v,a i⟫_ℂ + ⟪(0:D),b i⟫_ℂ - (⟪p.ofLp.2,b i⟫_ℂ + ⟪p.ofLp.2,b i⟫_ℂ) = 0 at hp
  change ⟪v - (p.ofLp.1 + p.ofLp.1),a i⟫_ℂ = 0
  have he : ⟪p.ofLp.1,a i⟫_ℂ = ⟪p.ofLp.2,b i⟫_ℂ := h.inner hm (generator _ _ _)
  rw [inner_sub_left,inner_add_left,he]
  simpa only [inner_zero_left,add_zero] using hp

theorem Matches.image_inner (h : Matches a b) (v : E) (i : ι) :
    ⟪image a b v,b i⟫_ℂ = ⟪v,a i⟫_ℂ := by
  have he := null_iff.mp (h.residual v) i
  rw [inner_sub_left,sub_eq_zero] at he
  exact ((h.inner (lift_mem a b v) (generator a b i)).symm.trans he.symm)

omit [CompleteSpace D] in
lemma unique_span {x y : D} (hx : x ∈ (nullSpace b)ᗮ) (hy : y ∈ (nullSpace b)ᗮ)
    (he : ∀ i, ⟪x,b i⟫_ℂ = ⟪y,b i⟫_ℂ) : x = y := by
  have hd : x - y ∈ nullSpace b := by
    apply null_iff.mpr
    intro i
    rw [inner_sub_left,he,sub_self]
  have hz : x - y ∈ nullSpace b ⊓ (nullSpace b)ᗮ := ⟨hd,(nullSpace b)ᗮ.sub_mem hx hy⟩
  rw [Submodule.inf_orthogonal_eq_bot,Submodule.mem_bot] at hz
  exact sub_eq_zero.mp hz

theorem Matches.unique (h : Matches a b) {v : E} {w : D}
    (hw : w ∈ (nullSpace b)ᗮ) (he : ∀ i, ⟪v,a i⟫_ℂ = ⟪w,b i⟫_ℂ) :
    image a b v = w := by
  have hm : image a b v ∈ (nullSpace b)ᗮ := right_mem (lift_mem a b v)
  exact unique_span hm hw (fun i => (h.image_inner v i).trans (he i))

theorem Matches.project (h : Matches a b) (v : E) :
    (nullSpace a).starProjection v = v - (lift a b v).ofLp.1 := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (h.residual v)
  rw [sub_sub_cancel]
  exact left_mem (lift_mem a b v)

/-- Parseval for the complementary projections, including vectors outside
the closed span of the input family. -/
theorem Matches.decompose (h : Matches a b) (v w : E) :
    ⟪(nullSpace a).orthogonalProjection v,(nullSpace a).orthogonalProjection w⟫_ℂ +
      ⟪image a b v,image a b w⟫_ℂ = ⟪v,w⟫_ℂ := by
  let x := (lift a b v).ofLp.1
  let y := (lift a b w).ofLp.1
  have hx : x ∈ (nullSpace a)ᗮ := left_mem (lift_mem a b v)
  have hy : y ∈ (nullSpace a)ᗮ := left_mem (lift_mem a b w)
  have h1 : ⟪v-x,y⟫_ℂ = 0 := hy _ (h.residual v)
  have h2 : ⟪x,w-y⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).mp hx _ (h.residual w)
  have h3 : ⟪image a b v,image a b w⟫_ℂ = ⟪x,y⟫_ℂ :=
    (h.inner (lift_mem a b v) (lift_mem a b w)).symm
  change ⟪(nullSpace a).starProjection v,(nullSpace a).starProjection w⟫_ℂ + _ = _
  rw [h.project v,h.project w,h3]
  change ⟪v-x,w-y⟫_ℂ + ⟪x,y⟫_ℂ = _
  rw [inner_sub_left,h2,sub_zero,inner_sub_right]
  rw [inner_sub_left] at h1
  rw [sub_eq_zero.mp h1]
  ring

#print axioms Matches.decompose
#print axioms Matches.unique

end Gram

end Maass.Kuz
