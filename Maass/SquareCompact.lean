import Maass.JointKernels

/-!
# Compactness from a square-integrable evaluation bound

Approximate an operator by its restriction to finite subsets of a
Hilbert basis. Square summability of the images bounds the error in
operator norm.
-/
noncomputable section
set_option autoImplicit false
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace Maass.Kuz
namespace SquareCompact

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)

def piece (i : ι) : H →L[ℂ] H := (innerSL ℂ (b i)).smulRight (A (b i))

lemma piece_apply (i : ι) (x : H) : piece b A i x = ⟪b i,x⟫_ℂ • A (b i) := rfl

lemma compact_piece (i : ι) : IsCompactOperator (piece b A i) := by
  let g := (ContinuousLinearMap.id ℂ ℂ).smulRight (A (b i))
  exact (isCompactOperator_of_locallyCompactSpace_rng g).comp_clm (innerSL ℂ (b i))

lemma compact_sum (s : Finset ι) : IsCompactOperator (⇑(∑ i ∈ s, piece b A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompactOperator_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (compact_piece b A i).add ih

lemma norm_sum (s : Finset ι) :
    ‖∑ i ∈ s, piece b A i‖ ≤ √(∑ i ∈ s, ‖A (b i)‖^2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
  intro x
  rw [ContinuousLinearMap.sum_apply,mul_comm]
  apply (norm_sum_le _ _).trans
  simp only [piece_apply,norm_smul]
  apply (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖⟪b i,x⟫_ℂ‖) (fun i => ‖A (b i)‖)).trans
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  exact (sqrt_le_sqrt (b.orthonormal.sum_inner_products_le x)).trans (by rw [sqrt_sq (norm_nonneg _)])



variable [CompleteSpace H]

theorem compact_of_summable (h : Summable (fun i => ‖A (b i)‖^2)) :
    IsCompactOperator A := by
  have hi : Summable (piece b A) := by
    apply summable_iff_vanishing_norm.mpr
    intro ε hε
    obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp h (ε^2) (by positivity)
    refine ⟨s,fun t ht => (norm_sum b A t).trans_lt ?_⟩
    exact (Real.sqrt_lt_sqrt (by positivity) ((le_abs_self _).trans_lt (hs t ht))).trans_eq
      (sqrt_sq hε.le)
  have he : (∑' i, piece b A i) = A := by
    ext x
    have hx := (b.hasSum_repr x).mapL A
    have ha := hi.hasSum.mapL (ContinuousLinearMap.apply ℂ H x)
    refine ha.unique ?_
    simpa only [piece_apply,HilbertBasis.repr_apply_apply,map_smul] using hx
  have hsum := hi.hasSum
  rw [he] at hsum
  exact isCompactOperator_of_tendsto hsum (Eventually.of_forall (compact_sum b A))

#print axioms compact_of_summable



lemma eval_bound (L : H →L[ℂ] ℂ) (s : Finset ι) :
    ∑ i ∈ s, ‖L (b i)‖^2 ≤ ‖L‖^2 := by
  have he := b.orthonormal.sum_inner_products_le (s:=s) ((InnerProductSpace.toDual ℂ H).symm L)
  rw [LinearIsometryEquiv.norm_map] at he
  apply le_trans _ he
  apply Finset.sum_le_sum
  intro i _
  rw [← inner_conj_symm,Complex.norm_conj,InnerProductSpace.toDual_symm_apply]

lemma surface_norm (x : Surface) :
    ‖x‖^2 = ∫ z, ‖x z‖^2 ∂quotientArea := by
  apply Complex.ofReal_injective
  have hx : ⟪x,x⟫_ℂ = (↑‖x‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [← integral_complex_ofReal,Complex.ofReal_pow,← hx,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with z
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem compact_of_eval (T : levelCusp →L[ℂ] levelCusp)
    (K : Plane → levelCusp →L[ℂ] ℂ) (hK : ∀ x, ⇑(T x).val =ᵐ[quotientArea] fun z => K z x)
    {g : Plane → ℝ} (hg : Integrable g quotientArea)
    (hb : ∀ᵐ z ∂quotientArea, ‖K z‖^2 ≤ g z) : IsCompactOperator T := by
  obtain ⟨w,c,_⟩ := exists_hilbertBasis ℂ levelCusp
  apply compact_of_summable c T
  refine summable_of_sum_le (c := ∫ z, g z ∂quotientArea) (fun i => sq_nonneg _) ?_
  intro s
  let v := fun i => (T (c i)).val
  have hi (i) (_ : i ∈ s) : Integrable (fun z => ‖v i z‖^2) quotientArea :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v i))).mp (Lp.memLp (v i))
  change ∑ i ∈ s, ‖v i‖^2 ≤ _
  simp_rw [surface_norm]
  rw [← integral_finset_sum s hi]
  apply integral_mono_ae (integrable_finset_sum s hi) hg
  have he : ∀ᵐ z ∂quotientArea, ∀ i ∈ s, v i z = K z (c i) :=
    (ae_ball_iff s.countable_toSet).mpr (fun i _ => hK (c i))
  filter_upwards [he,hb] with z hz hz'
  exact (Finset.sum_congr rfl (fun i hi => by rw [hz i hi])).le.trans
    ((eval_bound c (K z) s).trans hz')

#print axioms compact_of_eval

end SquareCompact

end Maass.Kuz
