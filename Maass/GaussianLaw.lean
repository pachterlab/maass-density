import Maass.UpperGaussian
import Maass.AutomorphicLift

/-!
# The measure on pairs of points induced by the Gaussian

Choose a point with hyperbolic area in the open modular domain. At the
second point use Gaussian-weighted hyperbolic area divided by the mass.
The projections to the quotient have equal marginals and the measure on
the pair of quotient points is symmetric.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Set Filter Topology
open scoped UpperHalfPlane ENNReal
namespace Maass.Kuz
namespace Hyperbolic
open Automorphic

def D (u : ℝ) (p : ℍ × ℍ) := ENNReal.ofReal (K u p.1 p.2 / mass u)

lemma D_meas (u : ℝ) : Measurable (D u) :=
  ((K_cont u).measurable.div_const _).ennreal_ofReal

lemma D_lt (u : ℝ) (p : ℍ × ℍ) : D u p < ⊤ := ENNReal.ofReal_lt_top

lemma D_real (u : ℝ) (p : ℍ × ℍ) :
    (D u p).toReal = K u p.1 p.2 / mass u :=
  ENNReal.toReal_ofReal (div_pos (K_pos _ _ _) (mass_pos _)).le

lemma D_mass (u : ℝ) (z : ℍ) : (∫⁻ w, D u (z,w)) = 1 := by
  have hi := (K_integrable u z).div_const (mass u)
  have hp : 0 ≤ᵐ[volume] fun w => K u z w / mass u :=
    ae_of_all _ fun _ => (div_pos (K_pos _ _ _) (mass_pos _)).le
  unfold D
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,integral_div,K_mass,
    div_self (mass_pos u).ne',ENNReal.ofReal_one]

def raw (u : ℝ) := (domain.prod volume).withDensity (D u)

def project (p : ℍ × ℍ) := (proj p.1,proj p.2)

lemma project_meas : Measurable project :=
  (proj_meas.comp measurable_fst).prodMk (proj_meas.comp measurable_snd)

def law (u : ℝ) : Measure (Plane × Plane) := (raw u).map project

lemma project_preserving (u : ℝ) : MeasurePreserving project (raw u) (law u) :=
  ⟨project_meas,rfl⟩

lemma lintegral_law (u : ℝ) {f : Plane × Plane → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂law u) = ∫⁻ z, ∫⁻ w, D u (z,w) * f (proj z,proj w) ∂volume ∂domain := by
  have hm := hf.comp project_meas
  erw [law,lintegral_map hf project_meas,raw,
    lintegral_withDensity_eq_lintegral_mul _ (D_meas _) hm,
    lintegral_prod _ ((D_meas _).mul hm).aemeasurable]
  rfl



theorem swap_preserving (u : ℝ) : MeasurePreserving Prod.swap (law u) (law u) := by
  refine ⟨measurable_swap,Measure.ext_of_lintegral _ (fun f hf => ?_)⟩
  have h : Measurable (Function.uncurry (fun z w =>
      D u (z,w) * f (proj z,proj w))) := (D_meas _).mul (hf.comp project_meas)
  have he := Automorphic.swap h (by
    intro g z w
    simp only [D,K_auto,proj_smul])
  erw [lintegral_map hf measurable_swap,lintegral_law _ (hf.comp measurable_swap),
    lintegral_law _ hf,he]
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro w
  simp only [D,Function.comp_apply,Prod.swap_prod_mk,K_symm u z w]

theorem fst_preserving (u : ℝ) : MeasurePreserving Prod.fst (law u) quotientArea := by
  refine ⟨measurable_fst,Measure.ext_of_lintegral _ (fun f hf => ?_)⟩
  erw [lintegral_map hf measurable_fst,lintegral_law _ (hf.comp measurable_fst),
    ← proj_preserving.lintegral_comp hf]
  apply lintegral_congr
  intro z
  have hm : Measurable (fun w => D u (z,w)) := (D_meas u).comp (measurable_const.prodMk measurable_id)
  erw [lintegral_mul_const (f (proj z)) hm,D_mass,one_mul]

theorem snd_preserving (u : ℝ) : MeasurePreserving Prod.snd (law u) quotientArea :=
  (fst_preserving u).comp (swap_preserving u)

theorem first_preserving (u : ℝ) :
    MeasurePreserving (fun p => proj p.1) (raw u) quotientArea :=
  (fst_preserving u).comp (project_preserving u)

theorem second_preserving (u : ℝ) :
    MeasurePreserving (fun p => proj p.2) (raw u) quotientArea :=
  (snd_preserving u).comp (project_preserving u)

#print axioms swap_preserving
#print axioms fst_preserving
#print axioms second_preserving



open scoped InnerProductSpace

abbrev PairSpace (u : ℝ) := Lp ℂ 2 (law u)

def left (u : ℝ) : Surface →ₗᵢ[ℂ] PairSpace u :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.fst (fst_preserving u)

def right (u : ℝ) : Surface →ₗᵢ[ℂ] PairSpace u :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.snd (snd_preserving u)

def flip (u : ℝ) : PairSpace u →ₗᵢ[ℂ] PairSpace u :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.swap (swap_preserving u)

lemma left_ae (u : ℝ) (v : Surface) :
    ⇑(left u v) =ᵐ[law u] fun p => v p.1 :=
  Lp.coeFn_compMeasurePreserving v (fst_preserving u)

lemma right_ae (u : ℝ) (v : Surface) :
    ⇑(right u v) =ᵐ[law u] fun p => v p.2 :=
  Lp.coeFn_compMeasurePreserving v (snd_preserving u)

lemma flip_left (u : ℝ) (v : Surface) : flip u (left u v) = right u v := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (left u v) (swap_preserving u)).trans ?_
  refine EventuallyEq.trans ?_ (right_ae u v).symm
  exact (swap_preserving u).quasiMeasurePreserving.ae (left_ae u v)

lemma flip_right (u : ℝ) (v : Surface) : flip u (right u v) = left u v := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (right u v) (swap_preserving u)).trans ?_
  refine EventuallyEq.trans ?_ (left_ae u v).symm
  exact (swap_preserving u).quasiMeasurePreserving.ae (right_ae u v)

def average (u : ℝ) : Surface →L[ℂ] Surface :=
  (left u).toContinuousLinearMap.adjoint.comp (right u).toContinuousLinearMap

theorem average_symmetric (u : ℝ) : (average u).IsSymmetric := by
  intro v w
  change ⟪average u v,w⟫_ℂ = ⟪v,average u w⟫_ℂ
  rw [average,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  change ⟪right u v,left u w⟫_ℂ = ⟪left u v,right u w⟫_ℂ
  rw [← (flip u).inner_map_map (right u v) (left u w),flip_right,flip_left]

def operator (u : ℝ) : Surface →L[ℂ] Surface := (mass u:ℂ) • average u

theorem symmetric (u : ℝ) : (operator u).IsSymmetric := by
  intro v w
  change ⟪operator u v,w⟫_ℂ = ⟪v,operator u w⟫_ℂ
  have hs : ⟪average u v,w⟫_ℂ = ⟪v,average u w⟫_ℂ := average_symmetric u v w
  rw [operator,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,hs]

#print axioms symmetric

end Hyperbolic

end Maass.Kuz
