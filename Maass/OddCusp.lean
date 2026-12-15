import Maass.Incomplete

/-!
# Odd vectors and infinite dimensionality of the level-one cusp space

The reflection x ↦ -x preserves the fundamental domain. Incomplete
Eisenstein series are even, so every odd square-integrable vector belongs
to the cusp space. Disjoint horizontal bands yield infinitely many such
vectors, independently of any spectral construction.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real ModularGroup
open scoped InnerProductSpace ComplexConjugate UpperHalfPlane
namespace Maass.Kuz
open UpperHalfPlane

def mirror : Plane ≃ᵐ Plane where
  toFun z := (z.1,-z.2)
  invFun z := (z.1,-z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := measurable_fst.prodMk measurable_snd.neg
  measurable_invFun := measurable_fst.prodMk measurable_snd.neg

lemma mirror_xy (z : ℍ) : mirror (xy z) = xy (J • z) := by
  change (z.im,-z.re) = ((↑(J • z):ℂ).im,(↑(J • z):ℂ).re)
  rw [coe_J_smul]
  simp

theorem mirror_preserving : MeasurePreserving mirror quotientArea quotientArea := by
  have hf : (fun z : ℍ => J • z) ⁻¹' fdo = fdo := by
    ext z
    change (1 < Complex.normSq (↑(J • z):ℂ) ∧ |(↑(J • z):ℂ).re| < 1/2) ↔ _
    simp [coe_J_smul,fdo]
  have hp := (measurePreserving_smul J (volume : Measure ℍ)).restrict_preimage
    isOpen_fdo.measurableSet
  rw [hf] at hp
  refine ⟨mirror.measurable,?_⟩
  rw [quotientArea,Measure.map_map mirror.measurable xy_meas,
    show mirror ∘ xy = xy ∘ (fun z : ℍ => J • z) from funext mirror_xy,
    ← Measure.map_map xy_meas hp.measurable,hp.map_eq]

def reflectMatrix (g : Gamma) : Gamma :=
  ⟨!![g 0 0,-g 0 1; -g 1 0,g 1 1],by
    simp [Matrix.det_fin_two,det_one]⟩

lemma reflect_rel {g h : Gamma} (he : Rel g h) : Rel (reflectMatrix g) (reflectMatrix h) := by
  simp [Rel,Matrix.mul_apply,Fin.sum_univ_two,reflectMatrix]
  rcases he.rows with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> ring

lemma reflect_cancel (i : Cell) : index (reflectMatrix (mat (index (reflectMatrix (mat i))))) = i := by
  apply mat_unique
  apply (index_rel _).symm.trans
  have h := (reflect_rel (index_rel (reflectMatrix (mat i)))).symm
  have he (g : Gamma) : reflectMatrix (reflectMatrix g) = g := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reflectMatrix]
  rwa [he] at h

def mirrorCells : Equiv.Perm Cell where
  toFun i := index (reflectMatrix (mat i))
  invFun i := index (reflectMatrix (mat i))
  left_inv := reflect_cancel
  right_inv := reflect_cancel

lemma reflect_im (g : Gamma) (z : ℍ) :
    (reflectMatrix g • z).im = (g • (J • z)).im := by
  have he : frac (reflectMatrix g) z = -conj (frac g ↑(J • z)) := by
    simp [reflectMatrix,frac,coe_J_smul,map_div₀]
    ring_nf
  rw [frac_eq,frac_eq] at he
  simpa using congrArg Complex.im he

lemma rel_im {g h : Gamma} (he : Rel g h) (z : ℍ) : (g • z).im = (h • z).im := by
  obtain ⟨k,hk⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero he
  have ha := hk (h • z)
  rw [← SemigroupAction.mul_smul,inv_mul_cancel_right] at ha
  rw [ha]
  change (↑(ModularGroup.T^k • (h • z)):ℂ).im = _
  rw [frac_T]
  simp

theorem incomplete_even (F : Test) :
    ∀ᵐ z ∂quotientArea, incomplete F (mirror z) = incomplete F z := by
  have ha : ⇑(incomplete F) =ᵐ[quotientArea] incompleteFn F :=
    (incomplete_mem F).coeFn_toLp
  filter_upwards [ha,mirror_preserving.quasiMeasurePreserving.ae ha,fundamental.upper] with z hz hm hy
  rw [hz,hm]
  let w : ℍ := ⟨point z.2 z.1,by simpa using hy⟩
  have hw : xy w = z := Prod.ext (im_point _ _) (re_point _ _)
  rw [← hw,mirror_xy,incompleteFn,incompleteFn,← mirrorCells.tsum_eq (incompleteTerm F (xy w))]
  refine tsum_congr fun i => ?_
  change F (frac (mat i) (point _ _)).im = F (frac (mat (index (reflectMatrix (mat i)))) (point _ _)).im
  rw [point_xy,point_xy,frac_eq,frac_eq]
  exact congrArg F ((reflect_im _ _).symm.trans (rel_im (index_rel _) _))


theorem odd_mem_levelCusp {v : Surface} (h : ∀ᵐ z ∂quotientArea, v (mirror z) = -v z) :
    v ∈ levelCusp := by
  rw [levelCusp_iff]
  intro F
  let g (z : Plane) := ⟪v z,incomplete F z⟫_ℂ
  have he : (∫ z, g z ∂quotientArea) = -(∫ z, g z ∂quotientArea) := by
    rw [← integral_neg,← mirror_preserving.integral_comp' g]
    apply integral_congr_ae
    filter_upwards [h,incomplete_even F] with z hv hf
    simp only [g,hv,hf,inner_neg_left]
  rw [L2.inner_def]
  change (∫ z, g z ∂quotientArea) = 0
  linear_combination he / 2

def halfBand (n : ℕ) : Set Plane :=
  Ioo ((n:ℝ)+2) (n+3) ×ˢ Ioo (0:ℝ) (1/2)

lemma halfBand_open (n : ℕ) : IsOpen (halfBand n) := isOpen_Ioo.prod isOpen_Ioo

lemma halfBand_pos (n : ℕ) : 0 < quotientArea (halfBand n) := by
  let U := xy ⁻¹' halfBand n ∩ fdo
  have hc : Continuous xy := by unfold xy; fun_prop
  have hu : IsOpen U := ((halfBand_open n).preimage hc).inter isOpen_fdo
  have hn : U.Nonempty := by
    let z : ℍ := ⟨point (1/4) (n + 5/2),by rw [im_point]; positivity⟩
    refine ⟨z,?_⟩
    have he : z.re = 1/4 := re_point _ _
    have hi : z.im = (n:ℝ) + 5/2 := im_point _ _
    change (z.im ∈ Ioo ((n:ℝ)+2) (n+3) ∧ z.re ∈ Ioo (0:ℝ) (1/2)) ∧
      1 < Complex.normSq (z:ℂ) ∧ |z.re| < 1/2
    rw [Complex.normSq_apply]
    change _ ∧ 1 < z.re*z.re + z.im*z.im ∧ _
    rw [he,hi]
    simp only [mem_Ioo]
    refine ⟨⟨⟨by linarith,by linarith⟩,by norm_num⟩,?_,by norm_num⟩
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have ho := isOpenEmbedding_coe.isOpenMap _ hu
  have hp := ho.measure_pos (volume : Measure ℂ) (hn.image _)
  rw [quotientArea,Measure.map_apply xy_meas (halfBand_open n).measurableSet,
    Measure.restrict_apply (xy_meas (halfBand_open n).measurableSet),volume_eq_lintegral]
  apply (lintegral_pos_iff_support (by fun_prop)).mpr
  rw [Measure.restrict_apply (measurableSet_support (by fun_prop))]
  apply hp.trans_le
  apply measure_mono
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨?_,⟨z,hz,rfl⟩⟩
  have h : (0:NNReal) < ‖(↑z:ℂ).im‖₊ := nnnorm_pos.mpr z.im_pos.ne'
  apply ne_of_gt
  positivity

def oddBandFn (n : ℕ) (z : Plane) : ℂ :=
  (halfBand n).indicator (fun _ => (1:ℂ)) z -
  (halfBand n).indicator (fun _ => (1:ℂ)) (mirror z)

lemma oddBand_mem (n : ℕ) : MemLp (oddBandFn n) 2 quotientArea := by
  have h := (memLp_const (μ := quotientArea) (p := 2) (1:ℂ)).indicator
    (halfBand_open n).measurableSet
  exact h.sub (h.comp_measurePreserving mirror_preserving)

def oddBand (n : ℕ) : Surface := (oddBand_mem n).toLp _

lemma oddBand_ae (n : ℕ) : ⇑(oddBand n) =ᵐ[quotientArea] oddBandFn n :=
  (oddBand_mem n).coeFn_toLp

lemma oddBand_cuspidal (n : ℕ) : oddBand n ∈ levelCusp := by
  apply odd_mem_levelCusp
  filter_upwards [oddBand_ae n,mirror_preserving.quasiMeasurePreserving.ae (oddBand_ae n)]
    with z hz hm
  have he : mirror (mirror z) = z := by simp [mirror]
  rw [hz,hm,oddBandFn,he,oddBandFn,neg_sub]

#print axioms oddBand_cuspidal


lemma oddBand_ne_zero (n : ℕ) : oddBand n ≠ 0 := by
  intro h
  have he : ∀ᵐ z ∂quotientArea, z ∉ halfBand n := by
    filter_upwards [oddBand_ae n,Lp.coeFn_zero ℂ 2 quotientArea] with z hz hz0
    intro hm
    have hx : mirror z ∉ halfBand n := fun ht =>
      (neg_lt_zero.mpr hm.2.1).not_ge ht.2.1.le
    rw [h,hz0,oddBandFn,indicator_of_mem hm,indicator_of_notMem hx] at hz
    simp at hz
  exact (halfBand_pos n).ne' (by simpa [ae_iff] using he)

lemma oddBand_orthogonal {m n : ℕ} (hmn : m ≠ n) : ⟪oddBand m,oddBand n⟫_ℂ = 0 := by
  have hzero (z : Plane) (j : ℕ) (h : z.1 ∉ Ioo ((j:ℝ)+2) (j+3)) : oddBandFn j z = 0 := by
    have h1 : z ∉ halfBand j := fun hz => h hz.1
    have h2 : mirror z ∉ halfBand j := fun hz => h hz.1
    simp [oddBandFn,h1,h2]
  rw [L2.inner_def]
  refine (integral_congr_ae (g := fun _ => (0:ℂ)) ?_).trans (integral_zero _ _)
  filter_upwards [oddBand_ae m,oddBand_ae n] with z hm hn
  rw [hm,hn]
  by_cases h : z.1 ∈ Ioo ((m:ℝ)+2) (m+3)
  · have h' : z.1 ∉ Ioo ((n:ℝ)+2) (n+3) := by
      intro he
      rcases lt_or_gt_of_ne hmn with hl|hl
      · linarith [h.2,he.1,show (m:ℝ)+1 ≤ n by exact_mod_cast hl]
      · linarith [h.1,he.2,show (n:ℝ)+1 ≤ m by exact_mod_cast hl]
    rw [hzero _ _ h',inner_zero_right]
  rw [hzero _ _ h,inner_zero_left]

def cuspBand (n : ℕ) : levelCusp := ⟨oddBand n,oddBand_cuspidal n⟩

theorem cuspBand_independent : LinearIndependent ℂ cuspBand := by
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · exact fun i hi => oddBand_ne_zero i (congrArg Subtype.val hi)
  · exact fun _ _ hij => oddBand_orthogonal hij

/-- The infinite-dimensionality hypothesis of the operator construction
holds for the concrete cusp subspace. This does not supply the resolvent. -/
theorem levelCusp_infinite : ¬ FiniteDimensional ℂ levelCusp := by
  intro h
  haveI : Finite ℕ := cuspBand_independent.finite
  exact _root_.not_finite ℕ

#print axioms levelCusp_infinite


instance levelCusp_complete : CompleteSpace levelCusp :=
  (Submodule.isClosed_orthogonal (Submodule.span ℂ (Set.range incomplete))).completeSpace_coe

open Maass.Density Maass.Density.Cuspidal Spectra.CompactOperator
open scoped Function

abbrev SurfaceKernel := Lp ℂ 2 (quotientArea.prod quotientArea)

/-- Compress an integral operator to the actual level-one cuspidal subspace. -/
def cuspOperator (K : SurfaceKernel) : levelCusp →L[ℂ] levelCusp :=
  levelCusp.subtypeL.adjoint.comp ((integralOperator K).comp levelCusp.subtypeL)

/-- Specialization of the operator construction. The kernel must still
give the desired resolvent, and the commuting operators must be realized. -/
def cuspModel (K : SurfaceKernel) (T : ℕ → levelCusp →L[ℂ] levelCusp)
    (hp : (cuspOperator K).IsPositive) (hi : Function.Injective (cuspOperator K))
    (hg : ‖cuspOperator K‖ ≤ 4/5)
    (hs : ∀ i, (T i).IsSymmetric)
    (ht : Pairwise (Commute on (fun i => (T i).toLinearMap)))
    (hc : ∀ i, Commute (cuspOperator K).toLinearMap (T i).toLinearMap) :
    KernelModel quotientArea (cuspOperator K) T where
  kernel := K
  U := levelCusp.subtypeL
  V := levelCusp.subtypeL.adjoint
  factor := rfl
  infinite := levelCusp_infinite
  positive := hp
  injective := hi
  gap := hg
  symmetric := hs
  pairwise := ht
  commute := hc

theorem cuspOperator_basis (K : SurfaceKernel) (T : ℕ → levelCusp →L[ℂ] levelCusp)
    (hp : (cuspOperator K).IsPositive) (hi : Function.Injective (cuspOperator K))
    (hg : ‖cuspOperator K‖ ≤ 4/5)
    (hs : ∀ i, (T i).IsSymmetric)
    (ht : Pairwise (Commute on (fun i => (T i).toLinearMap)))
    (hc : ∀ i, Commute (cuspOperator K).toLinearMap (T i).toLinearMap) :
    ∃ (b : HilbertBasis ℕ ℂ levelCusp) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ),
      Realizes (cuspOperator K) T b t a ∧
      ∀ first zeros, Discrete (spectrum b t a first zeros) :=
  (cuspModel K T hp hi hg hs ht hc).basis

#print axioms cuspOperator_basis

end Maass.Kuz
