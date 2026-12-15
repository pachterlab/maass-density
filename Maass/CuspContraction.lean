import Maass.JointSmoothing

/-!
# A geometric obstruction to rapid decay of all cusp modes

At height y ≥ 1/2, compare the Fourier series with the horizontal
supremum at height y/2. A bound by √2 exp(-π |n| y) for every
nonconstant mode would contract that supremum strictly. Modularity
then forces a cusp form with this bound to vanish.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate
namespace Maass.Kuz
namespace Gap

def weight (k : ℤ) : ℝ := if k = 0 then 0 else (1/4:ℝ)^k.natAbs

lemma weight_sum : HasSum weight (1/3+1/3:ℝ) := by
  have h : HasSum (fun n : ℕ => (1/4:ℝ)^(n+1)) (1/3) := by
    simp only [pow_succ]
    convert (hasSum_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)).mul_right
      (1/4) using 1
    norm_num
  apply HasSum.of_nat_of_neg_add_one
  · have he : HasSum (fun n : ℕ => weight ↑(n+1:ℕ)) (1/3) := by simpa [weight] using h
    simpa [weight] using (hasSum_nat_add_iff (f:=fun i : ℕ => weight i) 1).mp he
  · have he (n : ℕ) : weight (-(↑n+1)) = (1/4:ℝ)^(n+1) := by
      rw [weight,if_neg (by omega),Int.natAbs_neg]
      congr 1
    simp_rw [he]
    exact h

lemma numerical {y : ℝ} (hy : 1/2 ≤ y) (k : ℤ) (hk : k ≠ 0) :
    √2 * exp (-π * k.natAbs * y) ≤ (10/7:ℝ) * weight k := by
  have h1 : √2 ≤ 10/7 := Real.sqrt_le_iff.mpr (by norm_num)
  have h2 : 4 ≤ exp (π*y) := by
    have ht : 3/4 ≤ π*y/2 := by nlinarith [Real.pi_gt_three]
    have hb : 2 ≤ exp (π*y/2) := by
      have hx := Real.quadratic_le_exp_of_nonneg (show 0 ≤ π*y/2 by linarith)
      nlinarith
    rw [show π*y = π*y/2 + π*y/2 by ring,exp_add]
    nlinarith
  rw [weight,if_neg hk,show -π * (k.natAbs:ℝ) * y = k.natAbs * (-(π*y)) by ring,
    Real.exp_nat_mul,Real.exp_neg]
  have h3 : (exp (π*y))⁻¹ ≤ 1/4 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
  gcongr

variable {W : Wave} {y B : ℝ}

lemma coeff_bound (W : Wave) (hy : 0 < y) (hb : ∀ x, ‖W (y,x)‖ ≤ B) (k : ℤ) :
    ‖_root_.fourierCoeff (W.circle hy) k‖ ≤ B := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,one_div,inv_one,one_smul,zero_add]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B) ?_)
  · simp
  intro x _
  rw [W.circle_coe,norm_smul,fourier_coe_apply,Complex.norm_exp]
  simpa using hb x



def Fast (W : Wave) : Prop :=
  ∀ (y : ℝ) (hy : 0 < y) (k : ℤ), k ≠ 0 →
    ‖_root_.fourierCoeff (W.circle hy) k‖ ≤
      √2 * exp (-π*k.natAbs*y) * ‖_root_.fourierCoeff (W.circle (half_pos hy)) k‖

lemma contraction (h : Fast W) (h0 : ∀ y : ℝ, 0 < y → W.coeff 0 y = 0)
    (hy : 1/2 ≤ y) (hb : ∀ x, ‖W (y/2,x)‖ ≤ B) (x : ℝ) :
    ‖W (y,x)‖ ≤ 20/21 * B := by
  have hy' : 0 < y := by linarith
  have hB := (norm_nonneg _).trans (hb 0)
  have hm := weight_sum.mul_left (10/7*B)
  have hk (k : ℤ) : ‖_root_.fourierCoeff (W.circle hy') k‖ ≤ 10/7*B * weight k := by
    by_cases he : k = 0
    · subst k
      have hc := W.circle_coeff hy' 0
      simp [h0 y hy'] at hc
      simp [hc,weight]
    refine (h _ hy' k he).trans ?_
    rw [mul_right_comm (10/7:ℝ) B]
    exact mul_le_mul (numerical hy k he) (coeff_bound W _ hb k)
      (norm_nonneg _) (by unfold weight; split <;> positivity)
  have hs := Summable.of_norm_bounded hm.summable hk
  have he := has_pointwise_sum_fourier_series_of_summable hs (x : AddCircle (1:ℝ))
  rw [← W.circle_coe hy',← he.tsum_eq,show (20:ℝ)/21 * B = 10/7*B * (1/3+1/3) by ring,
    ← hm.tsum_eq]
  refine (norm_tsum_le_tsum_norm he.summable.norm).trans
    (he.summable.norm.tsum_le_tsum ?_ hm.summable)
  intro k
  rw [norm_smul,fourier_coe_apply,Complex.norm_exp]
  simpa using hk k

lemma compact_bound (W : Wave) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Icc (1/4:ℝ) (1/2), ∀ x, ‖W (y,x)‖ ≤ B := by
  let A : Set Plane := Icc (1/4:ℝ) (1/2) ×ˢ Icc (0:ℝ) 1
  have h : ContinuousOn W.f A := W.cont.mono fun z hz =>
    ⟨lt_of_lt_of_le (by norm_num) hz.1.1,mem_univ _⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h
  refine ⟨max B 0,le_max_right _ _,fun y hy x => ?_⟩
  have hy' : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  have hh : x + ↑(-⌊x⌋:ℤ) ∈ Icc (0:ℝ) 1 := by
    rw [Int.cast_neg,← sub_eq_add_neg]
    exact ⟨sub_nonneg.mpr (Int.floor_le x),by linarith [Int.lt_floor_add_one x]⟩
  rw [← W.translate hy' x (-⌊x⌋)]
  exact (hB (y,_) ⟨hy,hh⟩).trans (le_max_left _ _)

#print axioms contraction



lemma bounded (h : Fast W) (h0 : ∀ y : ℝ, 0 < y → W.coeff 0 y = 0) :
    ∃ B : ℝ, ∀ y : ℝ, 0 < y → ∀ x, ‖W (y,x)‖ ≤ B := by
  obtain ⟨B,hB,hc⟩ := compact_bound W
  have aux (n : ℕ) : ∀ y : ℝ, 1/4 ≤ y → y ≤ (n+1:ℝ)/2 → ∀ x, ‖W (y,x)‖ ≤ B := by
    induction n with
    | zero =>
      intro y hy ht
      exact hc y ⟨hy,by simpa using ht⟩
    | succ n ih =>
      intro y hy ht x
      by_cases he : y ≤ 1/2
      · exact hc y ⟨hy,he⟩ x
      push_cast at ht
      have hb := ih (y/2) (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      exact (contraction h h0 (le_of_not_ge he) hb x).trans (by linarith)
  refine ⟨B,fun y hy x => ?_⟩
  obtain ⟨Y,hY,X,hx⟩ := W.reduce hy x
  obtain ⟨n,hn⟩ := exists_nat_gt (2*Y)
  rw [hx]
  exact aux n Y (by linarith) (by linarith) X

theorem vanishes (h : Fast W) (h0 : ∀ y : ℝ, 0 < y → W.coeff 0 y = 0)
    (hy : 0 < y) (x : ℝ) : W (y,x) = 0 := by
  let S := {b : ℝ | ∃ (v : ℝ), 0 < v ∧ ∃ t : ℝ, ‖W (v,t)‖ = b}
  obtain ⟨B,hB⟩ := bounded h h0
  have hb : BddAbove S := ⟨B,by rintro _ ⟨v,hv,t,rfl⟩; exact hB v hv t⟩
  have hs : ‖W (y,x)‖ ∈ S := ⟨y,hy,x,rfl⟩
  have hh : sSup S ≤ 20/21 * sSup S := by
    refine csSup_le ⟨_,hs⟩ ?_
    rintro _ ⟨v,hv,t,rfl⟩
    obtain ⟨Y,hY,X,hx⟩ := W.reduce hv t
    rw [hx]
    exact contraction h h0 hY (fun a => le_csSup hb ⟨Y/2,by linarith,a,rfl⟩) X
  exact norm_le_zero_iff.mp ((le_csSup hb hs).trans (by linarith))

theorem not_fast {v : levelCusp} (hv : v ≠ 0) (hw : ⇑v.val =ᵐ[quotientArea] W.f) :
    ¬ Fast W := by
  intro h
  apply hv
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hw,fundamental.upper,Lp.coeFn_zero ℂ 2 quotientArea] with z hz hp hzero
  exact hz.trans ((vanishes h ((levelCusp_iff_zero hw).mp v.property) hp z.2).trans hzero.symm)

#print axioms vanishes
#print axioms not_fast

end Gap

end Maass.Kuz
