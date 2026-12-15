import Maass.HeckeMeasure

/-!
# Bounded self-adjoint Hecke operators on the modular quotient

Both projections from the normalized correspondence are measure
preserving. The pullback in the second coordinate followed by the
adjoint of the first pullback gives the averaging operator. Its
compression to the cusp space is symmetric as well.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace Maass.Kuz
namespace Tri

variable {n : ℕ}

abbrev Space (n : ℕ) := Lp ℂ 2 (law n)
def left (hn : 0 < n) : Surface →ₗᵢ[ℂ] Space n :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.fst (fst_preserving hn)
def right (hn : 0 < n) : Surface →ₗᵢ[ℂ] Space n :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.snd (snd_preserving hn)
def swap (n : ℕ) : Space n →ₗᵢ[ℂ] Space n :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.swap (swap_preserving n)

lemma swap_left (hn : 0 < n) (v : Surface) : swap n (left hn v) = right hn v := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (left hn v) (swap_preserving n)).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving v (snd_preserving hn)).symm
  filter_upwards [(swap_preserving n).quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving v (fst_preserving hn))] with z hz
  exact hz

lemma swap_right (hn : 0 < n) (v : Surface) : swap n (right hn v) = left hn v := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (right hn v) (swap_preserving n)).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving v (fst_preserving hn)).symm
  filter_upwards [(swap_preserving n).quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving v (snd_preserving hn))] with z hz
  exact hz

def average (hn : 0 < n) : Surface →L[ℂ] Surface :=
  (left hn).toContinuousLinearMap.adjoint.comp (right hn).toContinuousLinearMap

theorem average_symmetric (hn : 0 < n) : (average hn).IsSymmetric := by
  intro v w
  change ⟪average hn v,w⟫_ℂ = ⟪v,average hn w⟫_ℂ
  rw [average,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  change ⟪right hn v,left hn w⟫_ℂ = ⟪left hn v,right hn w⟫_ℂ
  rw [← (swap n).inner_map_map (right hn v) (left hn w),swap_right,swap_left]

def operator (n : ℕ) : Surface →L[ℂ] Surface :=
  if hn : 0 < n then ((↑(√n):ℂ)⁻¹ * (Fintype.card (Rep n):ℂ)) • average hn
  else 0

theorem symmetric (n : ℕ) : (operator n).IsSymmetric := by
  intro v w
  change ⟪operator n v,w⟫_ℂ = ⟪v,operator n w⟫_ℂ
  unfold operator
  split
  · next hn =>
      rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,inner_smul_left,
        inner_smul_right]
      have he : ⟪average hn v,w⟫_ℂ = ⟪v,average hn w⟫_ℂ := average_symmetric hn v w
      rw [he]
      simp
  · simp

def cuspHecke (n : ℕ) : levelCusp →L[ℂ] levelCusp :=
  levelCusp.subtypeL.adjoint.comp ((operator n).comp levelCusp.subtypeL)

theorem cuspHecke_symmetric (n : ℕ) : (cuspHecke n).IsSymmetric := by
  intro v w
  change ⟪cuspHecke n v,w⟫_ℂ = ⟪v,cuspHecke n w⟫_ℂ
  simp only [cuspHecke,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  exact symmetric n v.val w.val

#print axioms symmetric
#print axioms cuspHecke_symmetric
end Tri

end Maass.Kuz
