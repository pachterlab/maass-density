import Maass.JointKernels

/-!
# Reflection as a symmetric involution on the level-one cusp space

The quotient action is defined on L² classes. Equality between
continuous waves on the quotient extends pointwise to the upper
half-plane, so a reflection eigenvector has genuine parity.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set UpperHalfPlane ModularGroup
open scoped InnerProductSpace UpperHalfPlane ComplexConjugate
namespace Maass.Kuz

def reflection : Surface →ₗᵢ[ℂ] Surface :=
  Lp.compMeasurePreservingₗᵢ ℂ mirror mirror_preserving

lemma reflection_ae (v : Surface) :
    ⇑(reflection v) =ᵐ[quotientArea] ⇑v ∘ mirror :=
  Lp.coeFn_compMeasurePreserving v mirror_preserving

theorem reflection_sq (v : Surface) : reflection (reflection v) = v := by
  apply Lp.ext
  filter_upwards [reflection_ae (reflection v),
    mirror_preserving.quasiMeasurePreserving.ae (reflection_ae v)] with z hz hh
  exact hz.trans (hh.trans (congrArg (⇑v) (show mirror (mirror z) = z by simp [mirror])))

theorem reflection_symmetric (v w : Surface) :
    ⟪reflection v,w⟫_ℂ = ⟪v,reflection w⟫_ℂ := by
  simpa only [reflection_sq] using reflection.inner_map_map v (reflection w)

lemma reflection_incomplete (F : Test) : reflection (incomplete F) = incomplete F := by
  apply Lp.ext
  exact (reflection_ae _).trans (incomplete_even F)

lemma reflection_mem {v : Surface} (hv : v ∈ levelCusp) : reflection v ∈ levelCusp := by
  rw [levelCusp_iff] at hv ⊢
  intro F
  rw [reflection_symmetric,reflection_incomplete,hv]

def cuspReflection : levelCusp →L[ℂ] levelCusp :=
  (reflection.toContinuousLinearMap.comp levelCusp.subtypeL).codRestrict
    levelCusp (fun v => reflection_mem v.property)

theorem cuspReflection_sq (v : levelCusp) : cuspReflection (cuspReflection v) = v :=
  Subtype.ext (reflection_sq v.val)

theorem cuspReflection_symmetric : cuspReflection.IsSymmetric :=
  fun v w => reflection_symmetric v.val w.val

lemma Wave.automorphic (W : Wave) (g : Gamma) (z : ℍ) :
    W (xy (g • z)) = W (xy z) := by
  obtain ⟨i,hi⟩ := mat_exists g
  obtain ⟨k,hk⟩ := exists_eq_T_zpow_of_c_eq_zero hi
  have he : g • z = deck (i,k) • z := by
    have h := hk (mat i • z)
    rw [← SemigroupAction.mul_smul,inv_mul_cancel_right] at h
    rw [h,deck,SemigroupAction.mul_smul]
  rw [he,W.deck_eq]

lemma Wave.mirror_automorphic (W : Wave) (g : Gamma) (z : ℍ) :
    W (mirror (xy (g • z))) = W (mirror (xy z)) := by
  have he : J • (g • z) = reflectMatrix g • (J • z) := by
    apply UpperHalfPlane.ext
    rw [coe_J_smul,← frac_eq,← frac_eq]
    simp [reflectMatrix,frac,coe_J_smul,map_div₀]
    ring_nf
  rw [mirror_xy,mirror_xy,he,W.automorphic]

#print axioms cuspReflection_symmetric



theorem upper_open_pos : (volume : Measure ℍ).IsOpenPosMeasure := by
  constructor
  intro U hu hn
  have ho := isOpenEmbedding_coe.isOpenMap _ hu
  have hp := ho.measure_pos (volume : Measure ℂ) (hn.image _)
  suffices he : 0 < volume U by exact he.ne'
  rw [volume_eq_lintegral]
  apply (lintegral_pos_iff_support (by fun_prop)).mpr
  rw [Measure.restrict_apply (measurableSet_support (by fun_prop))]
  apply hp.trans_le
  apply measure_mono
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨?_,⟨z,hz,rfl⟩⟩
  have h : (0:NNReal) < ‖(↑z:ℂ).im‖₊ := nnnorm_pos.mpr z.im_pos.ne'
  apply ne_of_gt
  positivity

/-- An equality of invariant continuous representatives on the quotient
holds everywhere. The null boundaries of the tiles cause no ambiguity. -/
lemma quotient_ext {f g : Plane → ℂ} (hf : Continuous (f ∘ xy)) (hg : Continuous (g ∘ xy))
    (hf' : ∀ (γ : Gamma) (z : ℍ), f (xy (γ • z)) = f (xy z))
    (hg' : ∀ (γ : Gamma) (z : ℍ), g (xy (γ • z)) = g (xy z))
    (h : f =ᵐ[quotientArea] g) (z : Plane) (hz : 0 < z.1) : f z = g z := by
  have hd : ∀ᵐ w : ℍ, w ∈ fdo → f (xy w) = g (xy w) :=
    (ae_restrict_iff' isOpen_fdo.measurableSet).mp (ae_of_ae_map xy_meas.aemeasurable h)
  have he (q : Cell × ℤ) : ∀ᵐ w : ℍ, w ∈ tile q → f (xy w) = g (xy w) := by
    filter_upwards [(preserves (deck q)⁻¹).quasiMeasurePreserving.ae hd] with w hw
    intro hq
    rw [← hf' (deck q)⁻¹ w,← hg' (deck q)⁻¹ w]
    exact hw hq
  have hh : f ∘ xy =ᵐ[volume] g ∘ xy := by
    filter_upwards [ae_all_iff.mpr he,tiles_ae] with w hw ht
    obtain ⟨q,hq⟩ := ht
    exact hw q hq
  let w : ℍ := ⟨point z.2 z.1,by simpa using hz⟩
  have heq : xy w = z := Prod.ext (im_point _ _) (re_point _ _)
  rw [← heq]
  letI := upper_open_pos
  exact congrFun (Measure.eq_of_ae_eq hh hf hg) w

lemma Wave.cont_xy (W : Wave) : Continuous (W.f ∘ xy) :=
  W.cont.comp_continuous (by unfold xy; fun_prop) (fun z => ⟨z.im_pos,mem_univ _⟩)

theorem Wave.reflection_parity {v : levelCusp} {W : Wave} {ε : ℂ}
    (hw : ⇑v.val =ᵐ[quotientArea] W.f) (he : cuspReflection v = ε • v) :
    W.parity ε := by
  have hh : (W.f ∘ mirror) =ᵐ[quotientArea] fun z => ε * W z := by
    have he' : reflection v.val = ε • v.val := congrArg Subtype.val he
    have hm := reflection_ae v.val
    rw [he'] at hm
    filter_upwards [hw,mirror_preserving.quasiMeasurePreserving.ae hw,hm,
      Lp.coeFn_smul ε v.val] with z hz hz' h₁ h₂
    exact hz'.symm.trans (h₁.symm.trans (h₂.trans (congrArg (ε * ·) hz)))
  intro y hy x
  refine quotient_ext (f:=W.f ∘ mirror) (g:=fun z => ε * W z) ?_ ?_
    W.mirror_automorphic (fun γ z => by simp only [W.automorphic]) hh (y,x) hy
  · exact W.cont.comp_continuous (by change Continuous (fun z : ℍ => (z.im,-z.re)); fun_prop)
      fun z => ⟨z.im_pos,mem_univ _⟩
  · exact continuous_const.mul W.cont_xy

#print axioms Wave.reflection_parity


namespace Joint

/-- For a family containing the concrete reflection, parity follows from
the simultaneous eigenvector identity on the Hilbert space. -/
theorem with_reflection {ι : Type} (f : Family ι levelCusp) (j : ι)
    (hj : f.op j = cuspReflection)
    (hm : ∀ (v : levelCusp) (χ : ι → ℂ), v ≠ 0 → (∀ i, f.op i v = χ i • v) →
      ∃ (W : Wave) (t : ℝ) (a : ℕ → ℂ) (A : ℂ), ⇑v.val =ᵐ[quotientArea] W.f ∧
        0 ≤ t ∧ JointHecke W (normalized a) ∧
        ∀ y : ℝ, 0 < y → W.coeff 1 y = conj A * (√y:ℂ) * waveK t y) :
    Nonempty ModeBasis := by
  apply mode_basis f
  intro v χ hv he
  obtain ⟨W,t,a,A,hw,ht,ha,hA⟩ := hm v χ hv he
  have href : cuspReflection v = χ j • v := by rw [← hj,he]
  exact ⟨t,a,ht,⟨⟨W,hw,⟨χ j,Wave.reflection_parity hw href⟩,ha,A,hA⟩⟩⟩

#print axioms with_reflection
end Joint

end Maass.Kuz
