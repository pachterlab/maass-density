import Maass.ModularLift

/-!
# The modular fundamental region tiles the strip

Transfer the invariant upper half-plane measure to height-first
coordinates. Two open tiles cannot intersect, and the part of the
closed region missing from its interior has zero area.
-/
noncomputable section
set_option autoImplicit false
open Matrix UpperHalfPlane ModularGroup MeasureTheory Set
open scoped UpperHalfPlane
namespace Maass.Kuz

def planeEquiv : ℂ ≃ᵐ Plane :=
  Complex.measurableEquivRealProd.trans MeasurableEquiv.prodComm

lemma plane_preserving : MeasurePreserving planeEquiv :=
  Measure.measurePreserving_swap.comp Complex.volume_preserving_equiv_real_prod

lemma xy_meas : Measurable xy := planeEquiv.measurable.comp measurable_coe

lemma preserves (g : Gamma) : MeasurePreserving (fun z : ℍ => g • z) :=
  measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ g) volume

def band : Set Plane := Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1

lemma strip_measure (s : Set Plane) (hs : MeasurableSet s) :
    area s = volume (xy ⁻¹' (s ∩ band)) := by
  let A := UpperHalfPlane.coe '' (xy ⁻¹' (s ∩ band))
  have he : planeEquiv '' A = s ∩ band := by
    ext p
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact hz
    · intro hp
      let z : ℍ := ⟨point p.2 p.1,by simpa using (show 0 < p.1 from hp.2.1)⟩
      have hz : xy z = p := Prod.ext (im_point _ _) (re_point _ _)
      exact ⟨↑z,⟨z,show xy z ∈ s ∩ band by rw [hz]; exact hp,rfl⟩,hz⟩
  have h := plane_preserving.setLIntegral_comp_emb planeEquiv.measurableEmbedding jac A
  rw [he] at h
  rw [area,withDensity_apply _ hs,flat,Measure.prod_restrict,Measure.restrict_restrict hs,
    UpperHalfPlane.volume_eq_lintegral]
  erw [← h]
  apply lintegral_congr
  intro z
  change ENNReal.ofReal (1/z.im^2) = _
  rw [← ENNReal.ofReal_coe_nnreal]
  simp [Real.norm_eq_abs]

lemma line_null (c : ℝ) : volume {z : ℂ | z.re = c} = 0 := by
  have h := plane_preserving.measure_preimage
    ((MeasurableSet.univ : MeasurableSet (univ : Set ℝ)).prod (measurableSet_singleton c)).nullMeasurableSet
  have he : planeEquiv ⁻¹' (univ ×ˢ ({c} : Set ℝ)) = {z : ℂ | z.re = c} := by
    ext z
    change (z.im ∈ (univ : Set ℝ) ∧ z.re ∈ ({c} : Set ℝ)) ↔ _
    simp
  rw [← he,h]
  change (volume.prod volume) _ = _
  simp

lemma boundary_null : volume (fd \ fdo) = 0 := by
  have hs : UpperHalfPlane.coe '' (fd \ fdo) ⊆
      Metric.sphere (0:ℂ) 1 ∪ {z : ℂ | z.re = 1/2} ∪ {z : ℂ | z.re = -(1/2)} := by
    rintro _ ⟨z,⟨⟨ha,hb⟩,he⟩,rfl⟩
    by_cases hu : ‖(z:ℂ)‖ = 1
    · exact Or.inl (Or.inl (by simpa [Metric.mem_sphere] using hu))
    have hu : Complex.normSq (z:ℂ) ≠ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      intro hx
      exact hu (by nlinarith [norm_nonneg (z:ℂ)])
    have hz : |z.re| = 1/2 := hb.eq_or_lt.resolve_right fun hl => he ⟨lt_of_le_of_ne ha
      (Ne.symm hu),hl⟩
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp hz with h|h
    · exact Or.inl (Or.inr h)
    exact Or.inr h
  have hn := measure_mono_null hs (measure_union_null
    (measure_union_null (volume.addHaar_sphere _ _) (line_null _)) (line_null _))
  rw [UpperHalfPlane.volume_eq_lintegral,Measure.restrict_eq_zero.mpr hn]
  simp


def deck (q : Cell × ℤ) : Gamma := T^q.2 * mat q.1
def tile (q : Cell × ℤ) := (fun z : ℍ => (deck q)⁻¹ • z) ⁻¹' fdo

lemma tile_meas (q : Cell × ℤ) : MeasurableSet (tile q) :=
  isOpen_fdo.measurableSet.preimage (preserves (deck q)⁻¹).measurable

lemma deck_rel (q : Cell × ℤ) : Rel (deck q) (mat q.1) := by
  simp [deck,Rel,coe_T_zpow]

lemma deck_xy (i : Cell) (k : ℤ) (z : ℍ) :
    xy (deck (i,k) • z) = ((mat i • z).im,(mat i • z).re + k) := by
  change xy ((T^k * mat i) • z) = _
  rw [SemigroupAction.mul_smul]
  change ((↑(T^k • (mat i • z)):ℂ).im,(↑(T^k • (mat i • z)):ℂ).re) = _
  rw [frac_T]
  simp

lemma tile_disjoint : Pairwise (Function.onFun Disjoint tile) := by
  intro q p hn
  apply Set.disjoint_left.mpr
  intro z hq hp
  have he : ((deck q)⁻¹ * deck p) • ((deck p)⁻¹ • z) ∈ fdo := by
    rwa [SemigroupAction.mul_smul,smul_inv_smul]
  have h := eq_one_or_neg_one_of_mem_fdo_mem_fdo hp he
  have hh : deck p = deck q ∨ deck p = -(deck q) := by
    rcases h with h|h
    · exact Or.inl (inv_mul_eq_one.mp h).symm
    right
    have ht := congrArg (fun g => deck q * g) h
    simpa using ht
  have hr : Rel (deck p) (deck q) := by
    rcases hh with h|h <;> simp [Rel,h]
  have hi : p.1 = q.1 :=
    mat_unique ((deck_rel p).symm.trans (hr.trans (deck_rel q)))
  have ha : deck p • z = deck q • z := by
    rcases hh with h|h
    · rw [h]
    rw [h,SL_neg_smul]
  have hk := congrArg xy ha
  rcases q with ⟨i,k⟩
  rcases p with ⟨j,l⟩
  change j = i at hi
  subst j
  rw [deck_xy,deck_xy] at hk
  simp only [Prod.mk.injEq,add_right_inj,Int.cast_inj,true_and] at hk
  exact hn (by rw [hk])

lemma deck_exists (z : ℍ) : ∃ q, (deck q)⁻¹ • z ∈ fd := by
  obtain ⟨g,hg⟩ := exists_smul_mem_fd z
  obtain ⟨i,hi⟩ := mat_exists g⁻¹
  obtain ⟨k,hk⟩ := exists_eq_T_zpow_of_c_eq_zero hi
  have he (w : ℍ) : g⁻¹ • w = deck (i,k) • w := by
    have h := hk (mat i • w)
    rw [← SemigroupAction.mul_smul,inv_mul_cancel_right] at h
    rw [h,deck,SemigroupAction.mul_smul]
  refine ⟨(i,k),?_⟩
  have ht := he (g • z)
  rw [inv_smul_smul] at ht
  exact (show (deck (i,k))⁻¹ • z = g • z by
    exact inv_smul_eq_iff.mpr ht) ▸ hg

lemma tiles_ae : ∀ᵐ z : ℍ, ∃ q, z ∈ tile q := by
  have hn (q : Cell × ℤ) : ∀ᵐ z : ℍ, (deck q)⁻¹ • z ∉ fd \ fdo := by
    exact ae_iff.mpr (by
      simp only [not_not]
      exact (preserves (deck q)⁻¹).quasiMeasurePreserving.preimage_null boundary_null)
  filter_upwards [ae_all_iff.mpr hn] with z hz
  obtain ⟨q,hq⟩ := deck_exists z
  exact ⟨q,show (deck q)⁻¹ • z ∈ fdo from by_contra fun he => hz q ⟨hq,he⟩⟩

lemma tile_sum (S : Set ℍ) (hs : MeasurableSet S) :
    volume S = ∑' q, volume ((fun z : ℍ => deck q • z) ⁻¹' S ∩ fdo) := by
  have he : S =ᵐ[volume] ⋃ q, (S ∩ tile q) := by
    filter_upwards [tiles_ae] with z h
    exact propext ⟨fun hz => mem_iUnion.mpr ⟨h.choose,hz,h.choose_spec⟩,
      fun hz => (mem_iUnion.mp hz).choose_spec.1⟩
  rw [measure_congr he,measure_iUnion
    (fun i j hij => (tile_disjoint hij).mono inter_subset_right inter_subset_right)
    (fun i => hs.inter (tile_meas i))]
  refine tsum_congr fun q => ?_
  rw [← (preserves (deck q)).measure_preimage (hs.inter (tile_meas q)).nullMeasurableSet]
  congr 1
  ext z
  simp [tile]


lemma translate_band (i : Cell) (k : ℤ) (z : ℍ) :
    xy (deck (i,k) • z) ∈ band ↔ k = 1 - ⌈(mat i • z).re⌉ := by
  rw [deck_xy]
  let x := (mat i • z).re
  change (0 < (mat i • z).im ∧ 0 < x + k ∧ x + k ≤ 1) ↔ k = 1 - ⌈x⌉
  rw [and_iff_right (mat i • z).im_pos,show k = 1 - ⌈x⌉ ↔ ⌈x⌉ = 1 - k by omega,Int.ceil_eq_iff]
  push_cast
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

lemma chart_xy (i : Cell) (z : ℍ) :
    chart i (xy z) = xy (deck (i,1 - ⌈(mat i • z).re⌉) • z) := by
  rw [deck_xy,chart,point_xy,frac_eq]
  rfl

def quotientArea : Measure Plane := (volume.restrict fdo).map xy

lemma sum_translate (s : Set Plane) (hs : MeasurableSet s) (i : Cell) :
    (∑' k : ℤ, volume ((fun z : ℍ => deck (i,k) • z) ⁻¹' (xy ⁻¹' (s ∩ band)) ∩ fdo)) =
    quotientArea.map (chart i) s := by
  let S := xy ⁻¹' (s ∩ band)
  have hm : MeasurableSet S := xy_meas
    (hs.inter (measurableSet_Ioi.prod measurableSet_Ioc))
  let A := fun k : ℤ => (fun z : ℍ => deck (i,k) • z) ⁻¹' S ∩ fdo
  have ha (k : ℤ) : MeasurableSet (A k) :=
    (hm.preimage (preserves _).measurable).inter isOpen_fdo.measurableSet
  have he (z : ℍ) (k : ℤ) : z ∈ A k ↔
      (chart i (xy z) ∈ s ∧ z ∈ fdo) ∧ k = 1 - ⌈(mat i • z).re⌉ := by
    change ((xy (deck (i,k) • z) ∈ s ∧ xy (deck (i,k) • z) ∈ band) ∧ z ∈ fdo) ↔ _
    rw [translate_band,chart_xy]
    constructor
    · rintro ⟨⟨hz,rfl⟩,hf⟩
      exact ⟨⟨hz,hf⟩,rfl⟩
    rintro ⟨⟨hz,hf⟩,rfl⟩
    exact ⟨⟨hz,rfl⟩,hf⟩
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro k l h
    exact Set.disjoint_left.mpr fun z hk hl =>
      h (((he z k).mp hk).2.trans ((he z l).mp hl).2.symm)
  rw [← measure_iUnion hd ha,Measure.map_apply (chart_meas i) hs,quotientArea,
    Measure.map_apply xy_meas (hs.preimage (chart_meas i)),
    Measure.restrict_apply ((hs.preimage (chart_meas i)).preimage xy_meas)]
  congr 1
  ext z
  simp [he]

theorem fundamental : Tiling quotientArea where
  upper := by
    rw [quotientArea]
    exact ae_map_iff (xy_meas.aemeasurable) (by measurability) |>.mpr
      (ae_of_all _ fun z => z.im_pos)
  covers := by
    ext s hs
    have hm : MeasurableSet (xy ⁻¹' (s ∩ band)) := xy_meas (hs.inter (measurableSet_Ioi.prod measurableSet_Ioc))
    rw [Measure.sum_apply _ hs,strip_measure s hs,tile_sum _ hm]
    rw [ENNReal.tsum_prod']
    exact (tsum_congr (sum_translate s hs)).symm

theorem quotient_pair (G F : Test) (n : ℕ) :
    (∫ z, lift F n z * star (lift G 1 z) ∂quotientArea) = strip G F n :=
  unfold_quotient G F fundamental n (chart_invariant fundamental F n)

#print axioms fundamental
#print axioms quotient_pair

end Maass.Kuz
