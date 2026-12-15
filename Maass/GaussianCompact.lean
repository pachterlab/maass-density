import Maass.CuspAverage

/-!
# Compactness of Gaussian smoothing on the cusp space

For a symmetric operator producing continuous waves and acting on them by
Gaussian convolution, two applications give bounded point evaluations.
Thus the square is compact. Symmetry transfers compactness to the original
operator by the Cauchy–Schwarz inequality.
-/
noncomputable section
set_option autoImplicit false
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace Maass.Kuz
namespace Cancellation

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma compact_of_square {A : H →L[ℂ] H} (hs : A.IsSymmetric)
    (hc : IsCompactOperator (A.comp A)) : IsCompactOperator A := by
  let B := Metric.closedBall (0:H) 1
  have ht : TotallyBounded ((A.comp A) '' B) := by
    obtain ⟨K,hK,h⟩ := hc.image_closedBall_subset_compact 1
    exact hK.totallyBounded.subset h
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall A.toLinearMap zero_lt_one).mpr
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨TotallyBounded.closure ?_,isClosed_closure.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨s,hsb,hsf,hcov⟩ := Metric.finite_approx_of_totallyBounded ht (ε^2/2) (by positivity)
  obtain ⟨t,htb,htf,rfl⟩ := hsf.exists_subset_finite_image_eq hsb
  refine ⟨A '' t,htf.image _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨_,⟨y,hy,rfl⟩,hd⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem _ hx))
  refine mem_iUnion₂.mpr ⟨A y,mem_image_of_mem _ hy,?_⟩
  have hb : ‖x-y‖ ≤ 2 := (norm_sub_le x y).trans (by
    linarith [mem_closedBall_zero_iff.mp hx,mem_closedBall_zero_iff.mp (htb hy)])
  rw [Metric.mem_ball,dist_eq_norm,← map_sub] at hd
  change ‖A (A (x-y))‖ < _ at hd
  change A x ∈ Metric.ball (A y) ε
  rw [Metric.mem_ball,dist_eq_norm,← map_sub]
  have hh : ‖A (x-y)‖^2 = ‖⟪A (A (x-y)),x-y⟫_ℂ‖ := by
    erw [hs (A (x-y)) (x-y),inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
  have hl := (norm_inner_le_norm (𝕜:=ℂ) (A (A (x-y))) (x-y)).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  nlinarith

#print axioms compact_of_square


variable (T : levelCusp →L[ℂ] levelCusp) (V : levelCusp → Wave)
  (hV : ∀ x, ⇑(T x).val =ᵐ[quotientArea] (V x).f)

include hV in
lemma wave_add (x y : levelCusp) (z : Plane) (hz : 0 < z.1) :
    V (x+y) z = V x z + V y z := by
  apply quotient_ext (V (x+y)).cont_xy (g:=fun p => V x p + V y p)
    ((V x).cont_xy.add (V y).cont_xy) (V (x+y)).automorphic
    (fun _ _ => by simp only [(V x).automorphic,(V y).automorphic]) _ z hz
  have hi := hV (x+y)
  rw [map_add] at hi
  filter_upwards [hV x,hV y,hi,Lp.coeFn_add (T x).val (T y).val] with p hx hy h₁ h₂
  exact h₁.symm.trans (h₂.trans (congrArg₂ (· + ·) hx hy))

include hV in
lemma wave_smul (a : ℂ) (x : levelCusp) (z : Plane) (hz : 0 < z.1) :
    V (a • x) z = a • V x z := by
  apply quotient_ext (V (a • x)).cont_xy (g:=fun p => a * V x p)
    (continuous_const.mul (V x).cont_xy) (V (a • x)).automorphic
    (fun _ _ => by simp only [(V x).automorphic]) _ z hz
  have hi := hV (a • x)
  rw [map_smul] at hi
  filter_upwards [hV x,hi,Lp.coeFn_smul a (T x).val] with p hx h₁ h₂
  exact h₁.symm.trans (h₂.trans (congrArg (a * ·) hx))

lemma linear_bound (L : levelCusp →ₗ[ℂ] ℂ) {B : ℝ}
    (h : ∀ x, ‖x‖ ≤ 1 → ‖L x‖ ≤ B) (x : levelCusp) : ‖L x‖ ≤ B * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  have hl : ‖(‖x‖:ℂ)⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hn.le,inv_mul_cancel₀ hn.ne']
  have he := h _ hl
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hn.le,
    inv_mul_le_iff₀ hn,mul_comm] at he
  exact he



include hV in
theorem compact_of_wave {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, ‖x‖ ≤ 1 → ∀ z : Plane, 1/2 ≤ z.1 → ‖V x z‖ ≤ B) :
    IsCompactOperator T := by
  have hL (z : Plane) : ∃ L : levelCusp →L[ℂ] ℂ, ‖L‖ ≤ B ∧
      (1/2 ≤ z.1 → ∀ x, L x = V x z) := by
    by_cases hz : 1/2 ≤ z.1
    · have hp : 0 < z.1 := by linarith
      let l : levelCusp →ₗ[ℂ] ℂ :=
        { toFun := fun x => V x z
          map_add' := fun x y => wave_add T V hV x y z hp
          map_smul' := fun a x => wave_smul T V hV a x z hp }
      have hl := linear_bound l (B:=B) (fun x hx => hb x hx z hz)
      exact ⟨l.mkContinuous B hl,ContinuousLinearMap.opNorm_le_bound _ hB hl,fun _ _ => rfl⟩
    exact ⟨0,by simpa using hB,fun h => (hz h).elim⟩
  choose K hK he using hL
  refine SquareCompact.compact_of_eval T K ?_
    (integrable_const (B^2)) (ae_of_all _ fun z => pow_le_pow_left₀ (norm_nonneg _) (hK z) 2)
  intro x
  filter_upwards [hV x,StripWeight.region] with z hz hr
  exact hz.trans (he z hr.1 x).symm

#print axioms compact_of_wave



open HorizontalL2

def Acts (u : ℝ) (A : levelCusp →L[ℂ] levelCusp) : Prop :=
  ∀ (v : levelCusp) (W : Wave), ⇑v.val =ᵐ[quotientArea] W.f →
    ∃ V : Wave, ⇑(A v).val =ᵐ[quotientArea] V.f ∧
      ∀ t, ∀ᵐ x ∂μ, Radial.convolution u W.f t x = V (exp t,x)

theorem compact {A : levelCusp →L[ℂ] levelCusp} (hs : A.IsSymmetric)
    (hr : ∀ v, Tri.HasWave (A v)) {u : ℝ} (ha : Acts u A) : IsCompactOperator A := by
  apply compact_of_square hs
  have h (v : levelCusp) : ∃ V : Wave, ⇑(A (A v)).val =ᵐ[quotientArea] V.f ∧
      (‖v‖ ≤ 1 → ∀ z : Plane, 1/2 ≤ z.1 → ‖V z‖ ≤ bound u ‖A‖) := by
    obtain ⟨W,hw⟩ := hr v
    obtain ⟨V,hV,hc⟩ := ha (A v) W hw
    refine ⟨V,hV,fun hv z hz => (wave_bound hw hc z hz).trans ?_⟩
    exact bound_mono u (norm_nonneg _) ((A.le_opNorm v).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv))
  choose F hF hb using h
  exact compact_of_wave (A.comp A) F hF (B:=bound u ‖A‖)
    (mul_nonneg (factor_pos u).le (add_nonneg base_nn
      (mul_nonneg stripConstant_nn (sq_nonneg _)))) hb

#print axioms compact

end Cancellation


namespace Joint

/-- Enough operator data to construct the geometric basis. Compactness
is a consequence of the action on continuous cusp representatives. -/
structure GaussianFamily where
  op : ℝ → levelCusp →L[ℂ] levelCusp
  symmetric : ∀ u, (op u).IsSymmetric
  commute : ∀ u v, Commute (op u).toLinearMap (op v).toLinearMap
  probe : ℕ → ℝ
  separates : ∀ x, (∀ n, op (probe n) x = 0) → x = 0
  regular : ∀ j v, Tri.HasWave (op (probe j) v)
  reflect : ∀ u v, op u (cuspReflection v) = cuspReflection (op u v)
  hecke : ∀ u n, 0 < n → ∀ v, op u (Tri.cuspHecke n v) = Tri.cuspHecke n (op u v)
  action : ∀ u, Cancellation.Acts u (op u)

def GaussianFamily.smoothing (g : GaussianFamily) : Smoothing ℝ where
  op := g.op
  symmetric := g.symmetric
  commute := g.commute
  probe := g.probe
  separates := g.separates
  regular := g.regular
  reflect := g.reflect
  hecke := g.hecke
  compact j := Cancellation.compact (g.symmetric _) (g.regular j) (g.action _)

theorem GaussianFamily.basis (g : GaussianFamily) : Nonempty ModeBasis :=
  g.smoothing.of_gaussian g.action

#print axioms GaussianFamily.basis
end Joint

end Maass.Kuz
