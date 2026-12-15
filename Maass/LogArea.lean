import Maass.Domain

/-!
# Logarithmic coordinates on the upper half-plane

At horizontal centre b the coordinates (s,d) denote height exp s and
abscissa b+d. The density for hyperbolic area is exp(-s).
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory UpperHalfPlane Set Filter Topology
open scoped UpperHalfPlane ENNReal
namespace Maass.Kuz
namespace LogArea

def chart (b : ℝ) (p : Plane) : ℍ :=
  ⟨point (b+p.2) (exp p.1),by simpa using exp_pos p.1⟩

lemma coords (b : ℝ) (p : Plane) : xy (chart b p) = (exp p.1,b+p.2) :=
  Prod.ext (im_point _ _) (re_point _ _)

lemma embed : MeasurableEmbedding xy :=
  planeEquiv.measurableEmbedding.comp measurableEmbedding_coe

lemma meas (b : ℝ) : Measurable (chart b) := by
  rw [← embed.measurable_comp_iff]
  rw [show xy ∘ chart b = fun p => (exp p.1,b+p.2) from funext (coords b)]
  fun_prop

def half : Measure Plane :=
  ((volume.restrict (Ioi (0:ℝ))).prod volume).withDensity jac

lemma xy_area : Measure.map xy volume = half := by
  ext s hs
  let A := UpperHalfPlane.coe '' (xy ⁻¹' s)
  let S := Ioi (0:ℝ) ×ˢ (univ : Set ℝ)
  have he : planeEquiv '' A = s ∩ S := by
    ext p
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨hz,z.im_pos,mem_univ _⟩
    · intro hp
      let z : ℍ := ⟨point p.2 p.1,by simpa using (show 0 < p.1 from hp.2.1)⟩
      have hz : xy z = p := Prod.ext (im_point _ _) (re_point _ _)
      exact ⟨↑z,⟨z,show xy z ∈ s by rw [hz]; exact hp.1,rfl⟩,hz⟩
  have h := plane_preserving.setLIntegral_comp_emb planeEquiv.measurableEmbedding jac A
  rw [he] at h
  rw [Measure.map_apply xy_meas hs,UpperHalfPlane.volume_eq_lintegral,half,withDensity_apply _ hs,
    Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict hs,← Measure.volume_eq_prod]
  erw [← h]
  apply lintegral_congr
  intro z
  change _ = ENNReal.ofReal (1/z.im^2)
  rw [← ENNReal.ofReal_coe_nnreal]
  simp [Real.norm_eq_abs]



def jacLog (p : Plane) := ENNReal.ofReal (exp (-p.1))
def logArea : Measure Plane := volume.withDensity jacLog

lemma jacLog_meas : Measurable jacLog := by unfold jacLog; fun_prop
lemma jacLog_lt : ∀ᵐ p, jacLog p < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top

lemma log_image (b : ℝ) : Measure.map (xy ∘ chart b) logArea = half := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm := hf.comp (xy_meas.comp (meas b))
  erw [lintegral_map hf (xy_meas.comp (meas b)),logArea,
    lintegral_withDensity_eq_lintegral_mul _ jacLog_meas hm,half,
    lintegral_withDensity_eq_lintegral_mul _ jac_meas hf,Measure.volume_eq_prod,
    lintegral_prod _ (jacLog_meas.mul hm).aemeasurable,
    lintegral_prod _ (jac_meas.mul hf).aemeasurable]
  let g := fun y => ∫⁻ x, (jac * f) (y,x)
  have he := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (f:=exp) (f':=exp) (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [image_univ,Real.range_exp,setLIntegral_univ] at he
  refine Eq.trans ?_ he.symm
  apply lintegral_congr
  intro w
  have hh : Measurable (fun x => (jac * f) (exp w,x)) :=
    (jac_meas.mul hf).comp (measurable_const.prodMk measurable_id)
  unfold g
  erw [← (measurePreserving_add_left volume b).lintegral_comp hh,
    ← lintegral_const_mul _ (hh.comp (measurePreserving_add_left volume b).measurable)]
  apply lintegral_congr
  intro d
  simp only [Pi.mul_apply,Function.comp_apply,coords,jac,jacLog,abs_of_pos (exp_pos w)]
  rw [← mul_assoc,← ENNReal.ofReal_mul (exp_pos w).le,exp_neg]
  field_simp

theorem preserving (b : ℝ) : MeasurePreserving (chart b) logArea volume := by
  refine ⟨meas b,embed.map_injective ?_⟩
  rw [Measure.map_map xy_meas (meas b),log_image,xy_area]

#print axioms preserving



def equiv (b : ℝ) : Plane ≃ᵐ ℍ where
  toFun := chart b
  invFun z := (log z.im,z.re-b)
  left_inv p := by
    change (log (xy (chart b p)).1,(xy (chart b p)).2-b) = p
    rw [coords,log_exp,add_sub_cancel_left]
  right_inv z := by
    apply embed.injective
    rw [coords,exp_log z.im_pos,add_sub_cancel]
    rfl
  measurable_toFun := meas b
  measurable_invFun := (measurable_log.comp continuous_im.measurable).prodMk
    (continuous_re.measurable.sub_const _)

theorem integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) (f : ℍ → E) :
    (∫ z, f z) = ∫ p : Plane, exp (-p.1) • f (chart b p) := by
  rw [← (preserving b).integral_comp (equiv b).measurableEmbedding f,logArea,
    integral_withDensity_eq_integral_toReal_smul jacLog_meas jacLog_lt]
  simp only [jacLog,ENNReal.toReal_ofReal (exp_pos _).le]

theorem integrable_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) (f : ℍ → E) :
    Integrable f ↔ Integrable (fun p : Plane => exp (-p.1) • f (chart b p)) := by
  rw [← (preserving b).integrable_comp_emb (equiv b).measurableEmbedding,
    logArea,integrable_withDensity_iff_integrable_smul' jacLog_meas jacLog_lt]
  simp only [jacLog,ENNReal.toReal_ofReal (exp_pos _).le,Function.comp_def]

#print axioms integral

end LogArea

end Maass.Kuz
