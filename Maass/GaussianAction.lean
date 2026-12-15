import Maass.GaussianLaw

/-!
# Integral formula for the bounded Gaussian operators

Compute the pairing against an arbitrary square-integrable test
function. Indicator tests identify the continuous-space convolution as
a representative of the Hilbert-space operator.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Set Filter Topology
open scoped UpperHalfPlane ENNReal InnerProductSpace ComplexConjugate
namespace Maass.Kuz
namespace Hyperbolic
open Automorphic

def kernelTerm (u : ℝ) (v : Surface) (z w : ℍ) := (K u z w:ℂ) * up v w

def smooth (u : ℝ) (v : Surface) (z : ℍ) := ∫ w, kernelTerm u v z w

lemma term_meas (u : ℝ) (v : Surface) :
    Measurable (Function.uncurry (kernelTerm u v)) :=
  (Complex.continuous_ofReal.measurable.comp (K_cont u).measurable).mul
    ((up_meas v).comp measurable_snd)

lemma surface_int (v : Surface) : Integrable (⇑v) quotientArea :=
  (Lp.memLp v).integrable (by norm_num)

lemma up_int (v : Surface) : Integrable (up v) domain :=
  (proj_preserving.integrable_comp (Lp.aestronglyMeasurable v)).mpr (surface_int v)

lemma raw_int (u : ℝ) {f : ℍ × ℍ → ℂ} (h : Integrable f (raw u)) :
    Integrable (fun p => (K u p.1 p.2:ℂ) * f p) (domain.prod volume) := by
  rw [raw,integrable_withDensity_iff_integrable_smul' (D_meas u) (ae_of_all _ (D_lt u))] at h
  apply (h.const_mul (mass u:ℂ)).congr
  filter_upwards with p
  erw [D_real,Complex.real_smul,Complex.ofReal_div]
  have hn := Complex.ofReal_ne_zero.mpr (mass_pos u).ne'
  field_simp

lemma term_int (u : ℝ) (v : Surface) :
    Integrable (Function.uncurry (kernelTerm u v)) (domain.prod volume) :=
  raw_int u (((second_preserving u).integrable_comp (Lp.aestronglyMeasurable v)).mpr (surface_int v))

lemma smooth_int (u : ℝ) (v : Surface) : Integrable (smooth u v) domain :=
  (term_int u v).integral_prod_left

lemma weighted_integral (u : ℝ) (f : ℍ × ℍ → ℂ) :
    (mass u:ℂ) * (∫ p, f p ∂raw u) =
      ∫ p, (K u p.1 p.2:ℂ) * f p ∂domain.prod volume := by
  rw [raw,integral_withDensity_eq_integral_toReal_smul (D_meas u) (ae_of_all _ (D_lt u))]
  erw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  erw [D_real,Complex.real_smul,Complex.ofReal_div]
  have hn := Complex.ofReal_ne_zero.mpr (mass_pos u).ne'
  field_simp



theorem pairing (u : ℝ) (v w : Surface) :
    ⟪w,operator u v⟫_ℂ = ∫ z, smooth u v z * conj (up w z) ∂domain := by
  let f := fun p : Plane × Plane => v p.2 * conj (w p.1)
  have hm : Measurable f := ((Lp.stronglyMeasurable v).measurable.comp measurable_snd).mul
    (Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable w).measurable.comp measurable_fst))
  have he : (fun p => ⟪left u w p,right u v p⟫_ℂ) =ᵐ[law u] f := by
    filter_upwards [left_ae u w,right_ae u v] with p hp hq
    rw [RCLike.inner_apply,hp,hq]
  have hi : Integrable f (law u) :=
    (L2.integrable_inner (𝕜:=ℂ) (left u w) (right u v)).congr he
  have hr := raw_int u (((project_preserving u).integrable_comp hm.aestronglyMeasurable).mpr hi)
  rw [operator,ContinuousLinearMap.smul_apply,inner_smul_right,average,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  change (mass u:ℂ) * ⟪left u w,right u v⟫_ℂ = _
  erw [L2.inner_def,integral_congr_ae he,law,integral_map project_meas.aemeasurable
    hm.aestronglyMeasurable,weighted_integral,integral_prod _ hr]
  apply integral_congr_ae
  filter_upwards with z
  erw [smooth,← integral_mul_const]
  simp only [Function.comp_apply,project,f,up,kernelTerm,mul_assoc]
  rfl

lemma test (v w : Surface) :
    ⟪w,v⟫_ℂ = ∫ z, up v z * conj (up w z) ∂domain := by
  rw [L2.inner_def]
  have h := integral_map (μ:=domain) proj_meas.aemeasurable
    (show AEStronglyMeasurable (fun p => ⟪w p,v p⟫_ℂ) (domain.map proj) by
      rw [proj_preserving.map_eq]
      exact (L2.integrable_inner (𝕜:=ℂ) w v).aestronglyMeasurable)
  rw [proj_preserving.map_eq] at h
  exact h

#print axioms pairing



lemma indicator_test {s : Set ℍ} (hs : MeasurableSet s) :
    ∃ w : Surface, up w =ᵐ[domain] s.indicator (fun _ => (1:ℂ)) := by
  have hm := LogArea.embed.measurableSet_image.mpr hs
  let w : Surface := indicatorConstLp 2 hm (measure_ne_top _ _) (1:ℂ)
  have hw : ⇑w =ᵐ[quotientArea] (xy '' s).indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  refine ⟨w,?_⟩
  filter_upwards [proj_preserving.quasiMeasurePreserving.ae hw,proj_domain] with z hz he
  rw [up,hz,he]
  have hj : xy z ∈ xy '' s ↔ z ∈ s := LogArea.embed.injective.mem_set_image
  by_cases hh : z ∈ s
  · rw [indicator_of_mem hh,indicator_of_mem (hj.mpr hh)]
  rw [indicator_of_notMem hh,indicator_of_notMem (mt hj.mp hh)]

lemma indicator_integral {s : Set ℍ} (hs : MeasurableSet s) {w : Surface}
    (hw : up w =ᵐ[domain] s.indicator (fun _ => (1:ℂ))) (g : ℍ → ℂ) :
    (∫ z, g z * conj (up w z) ∂domain) = ∫ z in s, g z ∂domain := by
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [hw] with z hz
  by_cases h : z ∈ s <;> simp [hz,h]

lemma represents (u : ℝ) (v : Surface) :
    up (operator u v) =ᵐ[domain] smooth u v := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => (up_int _).integrableOn) (fun _ _ _ => (smooth_int _ _).integrableOn)
  intro s hs _
  obtain ⟨w,hw⟩ := indicator_test hs
  rw [← indicator_integral hs hw,← indicator_integral hs hw,
    ← test,← pairing]

#print axioms represents



lemma term_change (u : ℝ) (v : Surface) (g : Gamma) (z : ℍ) :
    kernelTerm u v (g • z) ∘ (fun w => g • w) = kernelTerm u v z := by
  funext w
  rw [Function.comp_apply,kernelTerm,kernelTerm,K_auto,up_smul]

lemma smul_embed (g : Gamma) : MeasurableEmbedding (fun z : ℍ => g • z) :=
  (isometry_smul ℍ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g)).isClosedEmbedding.measurableEmbedding

lemma smooth_auto (u : ℝ) (v : Surface) (g : Gamma) (z : ℍ) : smooth u v (g • z) = smooth u v z := by
  rw [smooth,← (preserves g).integral_comp (smul_embed g)]
  exact congrArg (fun f : ℍ → ℂ => ∫ w, f w) (term_change u v g z)

lemma term_ae (u : ℝ) (v : Surface) : ∀ᵐ z, Integrable (kernelTerm u v z) := by
  let P : ℍ → Prop := fun z => Integrable (kernelTerm u v z) volume
  have hh : ∀ᵐ z ∂domain, P z := by
    have hi := (term_int u v).prod_right_ae
    simp only [Function.uncurry] at hi
    exact hi
  refine Automorphic.on_orbit (P:=P) hh ?_
  intro g z h
  unfold P at h ⊢
  rw [← term_change u v g z]
  exact ((preserves g).integrable_comp_emb (smul_embed g)).mpr h

lemma smooth_rep (u : ℝ) (v : Surface) :
    up (operator u v) =ᵐ[volume] smooth u v := by
  apply on_orbit (P:=fun z => up (operator u v) z = smooth u v z) (represents u v)
  intro g z h
  rwa [up_smul,smooth_auto] at h

#print axioms smooth_rep

end Hyperbolic

end Maass.Kuz
