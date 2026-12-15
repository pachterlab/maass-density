import Maass.RadialIntegral

/-!
# The radial eigenvalue equation implies the Bessel equation

Symmetry of the transform determines its second derivatives in both
arguments. A single nonzero eigenvalue fixes the same ODE parameter
for every entry in the eigenspace, even when some entries vanish.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate
namespace Maass.Kuz
namespace Radial

structure Twice (F : ℝ → ℂ) : Prop where
  d : ∀ x, HasDerivAt F (deriv F x) x
  d' : ∀ x, HasDerivAt (deriv F) (deriv (deriv F) x) x

variable {F χ : ℝ → ℂ}

lemma Twice.scale (h : Twice F) (c : ℂ) :
    Twice (fun t => c * F t) ∧
      ∀ x, L (fun t => c * F t) x = c * L F x := by
  have hd : deriv (fun t => c * F t) = fun t => c * deriv F t :=
    funext fun t => ((h.d t).const_mul c).deriv
  have he : deriv (deriv (fun t => c * F t)) = fun t => c * deriv (deriv F) t := by
    rw [hd]
    exact funext fun t => ((h.d' t).const_mul c).deriv
  refine ⟨⟨fun x => by rw [hd]; exact (h.d x).const_mul c,fun x => ?_⟩,fun x => ?_⟩
  · rw [he,hd]
    exact (h.d' x).const_mul c
  · rw [L,L,he]
    ring

lemma conj_deriv (h : ∀ x, HasDerivAt F (deriv F x) x)
    (hr : ∀ x, conj (F x) = F x) (x : ℝ) : conj (deriv F x) = deriv F x := by
  have he : Complex.conjCLE ∘ F = F := funext hr
  have hh := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (h x)
  rw [he] at hh
  exact hh.unique (h x)

lemma Twice.real (h : Twice F) (hr : ∀ x, conj (F x) = F x) (x : ℝ) :
    conj (L F x) = L F x := by
  rw [L,map_sub,map_mul,Complex.conj_ofReal,hr,conj_deriv h.d' (conj_deriv h.d hr)]

lemma twice_transform (h : Admissible F) (v : ℝ) : Twice (transform F v) :=
  ⟨fun x => (d1 h v x).2.differentiableAt.hasDerivAt,
    fun x => (d2 h v x).2.differentiableAt.hasDerivAt⟩

def Eigen (χ F : ℝ → ℂ) := ∀ v u, transform F v u = χ v * F u

lemma Eigen.left (he : Eigen χ F) (v : ℝ) :
    transform F v = fun u => χ v * F u := funext (he v)

lemma Eigen.right (he : Eigen χ F) (v : ℝ) :
    transform F v = fun u => F v * χ u := by
  funext u
  rw [transform_swap,he u v,mul_comm]

lemma Eigen.regular (he : Eigen χ F) (h : Admissible F) {v : ℝ} (hv : χ v ≠ 0) :
    Twice F ∧ Tendsto F atTop (𝓝 0) := by
  have hh : (fun t => (χ v)⁻¹ * transform F v t) = F := by
    funext t
    rw [he v t,inv_mul_cancel_left₀ hv]
  rw [← hh]
  exact ⟨((twice_transform h v).scale _).1,by simpa using (transform_limit h v).const_mul (χ v)⁻¹⟩

def parameter (χ : ℝ → ℂ) (v : ℝ) : ℝ := (L χ v / χ v).re

lemma Eigen.equation (he : Eigen χ F) (h : Admissible F) (hr : ∀ x, conj (χ x) = χ x)
    {v : ℝ} (hv : χ v ≠ 0) (u : ℝ) : L F u = (parameter χ v:ℂ) * F u := by
  have hF := (he.regular h hv).1
  have hh := L_swap h v u
  rw [he.left v,(hF.scale _).2] at hh
  by_cases hz : F u = 0
  · have heq : transform F u = 0 := by rw [he.right]; funext; simp [hz]
    rw [heq] at hh
    simp [L] at hh
    simp [L,hz,hv] at hh ⊢
    exact hh
  have hχ : Twice χ := by
    have e := ((twice_transform h u).scale (F u)⁻¹).1
    rw [he.right u] at e
    simpa only [inv_mul_cancel_left₀ hz] using e
  rw [he.right u,(hχ.scale _).2] at hh
  have hp : (parameter χ v:ℂ) = L χ v / χ v :=
    Complex.conj_eq_iff_re.mp (by rw [map_div₀,hχ.real hr,hr])
  rw [hp]
  field_simp
  linear_combination hh

#print axioms Eigen.equation


theorem Eigen.decaying (he : Eigen χ F) (h : Admissible F) (hr : ∀ x, conj (χ x) = χ x)
    {v : ℝ} (hv : χ v ≠ 0) : Gap.Decaying F (2*π) (parameter χ v) := by
  obtain ⟨hf,ht⟩ := he.regular h hv
  refine ⟨ht,hf.d,fun u => ?_⟩
  have heq := he.equation h hr hv u
  rw [L,sub_eq_iff_eq_add] at heq
  convert hf.d' u using 1
  erw [heq,Complex.real_smul]
  rw [potential,Complex.ofReal_add]
  ring

lemma zero_mode {W : Wave} (h : ⇑(0:Surface) =ᵐ[quotientArea] W.f) :
    Gap.mode W 1 = 0 := by
  have hh : W.f =ᵐ[quotientArea] fun _ => 0 := h.symm.trans (Lp.coeFn_zero ℂ 2 quotientArea)
  have hz (y : ℝ) (hy : 0 < y) (x : ℝ) : W (y,x) = 0 :=
    quotient_ext (g:=fun _ => 0) W.cont_xy continuous_const W.automorphic (fun _ _ => rfl)
      hh (y,x) hy
  funext u
  have hc := W.circle_coeff (exp_pos u) 1
  rw [Nat.cast_one] at hc
  simp [Gap.mode,hc,Wave.coeff,hz _ (exp_pos u)]

lemma zero_decays (q : ℝ) : Gap.Decaying 0 (2*π) q := by
  refine ⟨tendsto_const_nhds,?_,?_⟩
  · intro t; simp; exact hasDerivAt_const t (0:ℂ)
  · intro t; simp; exact hasDerivAt_const t (0:ℂ)

#print axioms Eigen.decaying

end Radial


namespace Joint.Smoothing
open scoped InnerProductSpace

variable (s : Smoothing ℝ)

/-- The transform formula is required only on nonzero joint eigenvectors.
The normalization of the operators is the one in Radial.weight. -/
def RadialAction : Prop :=
  ∀ (v : levelCusp) (χ : ℝ → ℂ), v ≠ 0 → (∀ i, s.op i v = χ i • v) →
    ∀ W : Wave, ⇑v.val =ᵐ[quotientArea] W.f →
      Radial.Admissible (Gap.mode W 1) ∧ Radial.Eigen χ (Gap.mode W 1)

lemma real_eigen {v : levelCusp} {χ : ℝ → ℂ} (hv : v ≠ 0)
    (he : ∀ i, s.op i v = χ i • v) (i : ℝ) : conj (χ i) = χ i := by
  have h : ⟪s.op i v,v⟫_ℂ = ⟪v,s.op i v⟫_ℂ := s.symmetric i v v
  rw [he,inner_smul_left,inner_smul_right] at h
  exact mul_right_cancel₀ (mt inner_self_eq_zero.mp hv) h

theorem first_of_radial (h : s.RadialAction) : s.FirstEquation := by
  intro χ
  by_cases hz : ∀ i, χ i = 0
  · refine ⟨0,fun v he W hw => ?_⟩
    have hv := s.separates v fun j => by rw [he,hz,zero_smul]
    subst v
    rw [Radial.zero_mode hw]
    exact Radial.zero_decays _
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  refine ⟨Radial.parameter χ i,fun v he W hw => ?_⟩
  by_cases hv : v = 0
  · subst v
    rw [Radial.zero_mode hw]
    exact Radial.zero_decays _
  obtain ⟨ha,hχ⟩ := h v χ hv he W hw
  exact hχ.decaying ha (s.real_eigen hv he) hi

theorem of_radial (h : s.RadialAction) : Nonempty ModeBasis :=
  s.of_first (s.first_of_radial h)

#print axioms first_of_radial
#print axioms of_radial
end Joint.Smoothing
end Maass.Kuz
