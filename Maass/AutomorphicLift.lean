import Maass.HeckeMeasure

/-!
# Lifting quotient functions to the upper half-plane

The representative is unique on every orbit meeting the open
fundamental domain. The remaining orbits form a null set, on which
we choose a fixed value. The lifted function is invariant everywhere.
-/
noncomputable section
set_option autoImplicit false
open UpperHalfPlane ModularGroup MeasureTheory Filter Set
open scoped UpperHalfPlane ENNReal
namespace Maass.Kuz
namespace Automorphic

abbrev domain : Measure ℍ := volume.restrict fdo

def regular (z : ℍ) := ∃ g : Gamma, g • z ∈ fdo

open Classical in
def rep (z : ℍ) : ℍ := if h : regular z then h.choose • z else default

lemma orbit_unique {z : ℍ} {g k : Gamma} (hg : g • z ∈ fdo) (hk : k • z ∈ fdo) :
    g • z = k • z := by
  have he : (g * k⁻¹) • (k • z) = g • z := by rw [SemigroupAction.mul_smul,inv_smul_smul]
  have h := eq_one_or_neg_one_of_mem_fdo_mem_fdo hk (he.symm ▸ hg)
  rw [← he]
  rcases h with h|h <;> rw [h] <;> simp only [SL_neg_smul,one_smul]

lemma rep_of_mem {z : ℍ} {g : Gamma} (hg : g • z ∈ fdo) : rep z = g • z := by
  have h : regular z := ⟨g,hg⟩
  rw [rep,dif_pos h]
  exact orbit_unique h.choose_spec hg

lemma rep_mem {z : ℍ} (hz : z ∈ fdo) : rep z = z := by
  simpa using rep_of_mem (z:=z) (g:=1) (by simpa using hz)

lemma regular_smul (z : ℍ) (g : Gamma) : regular (g • z) ↔ regular z := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k*g,by rwa [SemigroupAction.mul_smul]⟩
  rintro ⟨k,hk⟩
  exact ⟨k*g⁻¹,by rwa [SemigroupAction.mul_smul,inv_smul_smul]⟩

lemma rep_smul (g : Gamma) (z : ℍ) : rep (g • z) = rep z := by
  by_cases h : regular z
  · obtain ⟨k,hk⟩ := h
    rw [rep_of_mem hk,rep_of_mem (g:=k*g⁻¹) (by rwa [SemigroupAction.mul_smul,inv_smul_smul]),
      SemigroupAction.mul_smul,inv_smul_smul]
  rw [rep,dif_neg (mt (regular_smul z g).mp h),rep,dif_neg h]

lemma regular_ae : ∀ᵐ z : ℍ, regular z := by
  filter_upwards [tiles_ae] with z hz
  obtain ⟨q,hq⟩ := hz
  exact ⟨(deck q)⁻¹,hq⟩



lemma regular_meas : MeasurableSet {z | regular z} := by
  rw [show {z | regular z} = ⋃ g : Gamma, (fun z : ℍ => g • z) ⁻¹' fdo by
    ext z; simp only [mem_setOf_eq,regular,mem_iUnion,mem_preimage]]
  exact MeasurableSet.iUnion (fun g => isOpen_fdo.measurableSet.preimage (preserves g).measurable)

lemma rep_meas : Measurable rep := by
  intro S hS
  have he : rep ⁻¹' S =
      (({z | regular z}ᶜ ∩ (fun _ : ℍ => (default:ℍ)) ⁻¹' S) ∪
      ⋃ g : Gamma, (fun z : ℍ => g • z) ⁻¹' (fdo ∩ S)) := by
    ext z
    simp only [mem_preimage,mem_union,mem_iUnion,mem_inter_iff,mem_compl_iff,mem_setOf_eq]
    constructor
    · intro hz
      by_cases h : regular z
      · obtain ⟨g,hg⟩ := h
        exact Or.inr ⟨g,hg,rep_of_mem hg ▸ hz⟩
      exact Or.inl ⟨h,by simpa only [rep,dif_neg h] using hz⟩
    rintro (⟨h,hz⟩|⟨g,hg,hz⟩)
    · rwa [rep,dif_neg h]
    rwa [rep_of_mem hg]
  rw [he]
  exact (regular_meas.compl.inter (hS.preimage measurable_const)).union
    (MeasurableSet.iUnion fun g =>
      (isOpen_fdo.measurableSet.inter hS).preimage (preserves g).measurable)

def proj (z : ℍ) := xy (rep z)

lemma proj_meas : Measurable proj := xy_meas.comp rep_meas

lemma proj_smul (g : Gamma) (z : ℍ) : proj (g • z) = proj z := by rw [proj,rep_smul]; rfl

lemma proj_domain : proj =ᵐ[domain] xy := by
  filter_upwards [ae_restrict_mem isOpen_fdo.measurableSet] with z hz
  rw [proj,rep_mem hz]

lemma proj_preserving : MeasurePreserving proj domain quotientArea :=
  ⟨proj_meas,Measure.map_congr proj_domain⟩

lemma on_orbit {P : ℍ → Prop} (h : ∀ᵐ z ∂domain, P z)
    (hp : ∀ (g : Gamma) (z : ℍ), P (g • z) → P z) : ∀ᵐ z, P z := by
  have hi := (ae_restrict_iff' isOpen_fdo.measurableSet).mp h
  filter_upwards [regular_ae,ae_all_iff.mpr (fun g => (preserves g).quasiMeasurePreserving.ae hi)]
    with z hz ha
  obtain ⟨g,hg⟩ := hz
  exact hp g z (ha g hg)

lemma proj_quasi : Measure.QuasiMeasurePreserving proj volume quotientArea := by
  refine ⟨proj_meas,?_⟩
  intro S hS
  apply measure_mono_null (subset_toMeasurable quotientArea S)
  rw [Measure.map_apply proj_meas (measurableSet_toMeasurable _ S)]
  have hv : ∀ᵐ z ∂domain, proj z ∉ toMeasurable quotientArea S :=
    proj_preserving.quasiMeasurePreserving.ae (p:=fun y => y ∉ toMeasurable quotientArea S)
      (ae_iff.mpr (by simpa [measure_toMeasurable] using hS))
  have ht := on_orbit hv (fun g z => by simp only [proj_smul,imp_self])
  simpa [preimage] using ae_iff.mp ht



def up (v : Surface) (z : ℍ) := v (proj z)

lemma up_meas (v : Surface) : Measurable (up v) :=
  (Lp.stronglyMeasurable v).measurable.comp proj_meas

lemma up_smul (v : Surface) (g : Gamma) (z : ℍ) : up v (g • z) = up v z := by
  rw [up,proj_smul]; rfl

lemma up_wave {v : Surface} {W : Wave} (hw : ⇑v =ᵐ[quotientArea] W.f) :
    up v =ᵐ[volume] W.f ∘ xy := by
  filter_upwards [proj_quasi.ae hw,regular_ae] with z he hz
  obtain ⟨g,hg⟩ := hz
  refine he.trans ?_
  rw [proj,rep_of_mem hg,W.automorphic]; rfl

#print axioms proj_quasi
#print axioms up_wave



lemma count_orbit : ∀ᵐ z : ℍ,
    ∑' g : Gamma, fdo.indicator (fun _ => (1:ℝ≥0∞)) (g • z) = 2 := by
  filter_upwards [regular_ae] with z hz
  obtain ⟨g,hg⟩ := hz
  exact Tri.two_signs z g hg

theorem unfold_nonneg {F : ℍ → ℝ≥0∞} (hF : Measurable F) :
    (2:ℝ≥0∞) * (∫⁻ z, F z) = ∑' g : Gamma, ∫⁻ z, F (g • z) ∂domain := by
  let f := fun (g : Gamma) (z : ℍ) => fdo.indicator (fun _ => (1:ℝ≥0∞)) (g • z) * F z
  have hm (g : Gamma) : Measurable (f g) :=
    ((measurable_const.indicator isOpen_fdo.measurableSet).comp (preserves g).measurable).mul hF
  have hh : (fun z => ∑' g, f g z) =ᵐ[volume] fun z => 2 * F z := by
    filter_upwards [count_orbit] with z hz
    simp only [f,ENNReal.tsum_mul_right,hz]
  rw [← lintegral_const_mul _ hF,← lintegral_congr_ae hh,lintegral_tsum (fun g => (hm g).aemeasurable),
    ← (Equiv.inv Gamma).tsum_eq (fun g => ∫⁻ z, F (g • z) ∂domain)]
  apply tsum_congr
  intro g
  have hi : f g = fun z => fdo.indicator (fun t => F (g⁻¹ • t)) (g • z) := by
    funext z
    by_cases he : g • z ∈ fdo
    · simp only [f,indicator_of_mem he,inv_smul_smul,one_mul]
    simp only [f,indicator_of_notMem he,zero_mul]
  erw [hi,(preserves g).lintegral_comp
    ((hF.comp (preserves g⁻¹).measurable).indicator isOpen_fdo.measurableSet),
    lintegral_indicator isOpen_fdo.measurableSet]
  rfl

#print axioms unfold_nonneg



variable {F : ℍ → ℍ → ℝ≥0∞}

lemma twice (h : Measurable (Function.uncurry F)) :
    2 * (∫⁻ z, ∫⁻ w, F z w ∂volume ∂domain) =
      ∑' g : Gamma, ∫⁻ z, ∫⁻ w, F z (g • w) ∂domain ∂domain := by
  have hm (g : Gamma) : Measurable (Function.uncurry (fun z w => F z (g • w))) :=
    h.comp (measurable_fst.prodMk ((preserves g).measurable.comp measurable_snd))
  rw [← lintegral_const_mul _ h.lintegral_prod_right,
    ← lintegral_tsum (fun g => (hm g).lintegral_prod_right.aemeasurable)]
  apply lintegral_congr
  intro z
  exact unfold_nonneg (h.comp (measurable_const.prodMk measurable_id))

theorem swap (h : Measurable (Function.uncurry F))
    (ha : ∀ (g : Gamma) z w, F (g • z) (g • w) = F z w) :
    (∫⁻ z, ∫⁻ w, F z w ∂volume ∂domain) = ∫⁻ z, ∫⁻ w, F w z ∂volume ∂domain := by
  have hm : Measurable (Function.uncurry (fun z w => F w z)) := h.comp measurable_swap
  apply (ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0) (by finiteness)).mp
  rw [twice h,twice hm,← (Equiv.inv Gamma).tsum_eq
    (fun g => ∫⁻ z, ∫⁻ w, F (g • w) z ∂domain ∂domain)]
  apply tsum_congr
  intro g
  have hi : Measurable (Function.uncurry (fun z w => F z (g • w))) :=
    h.comp (measurable_fst.prodMk ((preserves g).measurable.comp measurable_snd))
  rw [lintegral_lintegral_swap hi.aemeasurable]
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro z
  simpa only [inv_smul_smul,Equiv.inv_apply] using (ha g⁻¹ z (g • w)).symm

#print axioms swap

end Automorphic

end Maass.Kuz
