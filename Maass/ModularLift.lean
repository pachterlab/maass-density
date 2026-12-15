import Maass.Tiling

/-!
# The modular invariance of the Poincaré series

Two matrices are equivalent if their quotient fixes infinity. Right
multiplication permutes the chosen representatives up to this relation.
-/
noncomputable section
set_option autoImplicit false
open Matrix UpperHalfPlane
open scoped UpperHalfPlane
namespace Maass.Kuz

def Rel (g h : Gamma) := (g*h⁻¹ : Gamma) 1 0 = 0

lemma Rel.refl (g : Gamma) : Rel g g := by simp [Rel]

lemma Rel.symm {g h : Gamma} (he : Rel g h) : Rel h g := by
  change (h*g⁻¹ : Gamma) 1 0 = 0
  rw [show h*g⁻¹ = (g*h⁻¹)⁻¹ by group]
  unfold Rel at he
  erw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  simp only [he,neg_zero]
  rfl

lemma Rel.trans {g h k : Gamma} (ha : Rel g h) (hb : Rel h k) : Rel g k := by
  unfold Rel at *
  erw [show g*k⁻¹ = (g*h⁻¹)*(h*k⁻¹) by group,Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply,Fin.sum_univ_two,ha,hb]
  ring

lemma Rel.right {g h : Gamma} (he : Rel g h) (k : Gamma) : Rel (g*k) (h*k) := by
  unfold Rel
  rw [show g*k*(h*k)⁻¹ = g*h⁻¹ by group]
  exact he

lemma Rel.rows {g h : Gamma} (he : Rel g h) :
    (g 1 0 = h 1 0 ∧ g 1 1 = h 1 1) ∨ (g 1 0 = -h 1 0 ∧ g 1 1 = -h 1 1) := by
  let v := g*h⁻¹
  have hc : v 1 0 = 0 := he
  have hh := det_one v
  rw [hc,mul_zero,sub_zero] at hh
  have hu := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right _ hh)
  have hm (j : Fin 2) : g 1 j = v 1 1 * h 1 j := by
    rw [show g = v*h by simp [v]]
    erw [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,hc,zero_mul,zero_add]
  rcases hu with hp|hn
  · exact Or.inl ⟨by rw [hm,hp,one_mul],by rw [hm,hp,one_mul]⟩
  · exact Or.inr ⟨by rw [hm,hn,neg_one_mul],by rw [hm,hn,neg_one_mul]⟩

lemma mat_unique {i j : Cell} (he : Rel (mat i) (mat j)) : i = j := by
  have h := he.rows
  rcases i with ⟨⟩|⟨m,u,k⟩ <;> rcases j with ⟨⟩|⟨n,v,l⟩
  · rfl
  · simp [mat,rep] at h
    omega
  · simp [mat,rep] at h
    omega
  · change (((m+1:ℕ):ℤ) = ((n+1:ℕ):ℤ) ∧ row u k = row v l) ∨
      (((m+1:ℕ):ℤ) = -((n+1:ℕ):ℤ) ∧ row u k = -row v l) at h
    rcases h with ⟨h₁,h₂⟩|⟨h₁,_⟩
    · obtain rfl : m = n := by omega
      have hi : (u,k) = (v,l) := row_injective h₂
      cases hi
      rfl
    omega

lemma mat_exists (g : Gamma) : ∃ i : Cell, Rel g (mat i) := by
  by_cases h : g 1 0 = 0
  · exact ⟨.inl (),by simpa [Rel,mat] using h⟩
  obtain ⟨v,hv,he⟩ : ∃ v : Gamma, 0 < v 1 0 ∧ Rel g v := by
    rcases lt_or_gt_of_ne h with hn|hp
    · refine ⟨-g,by change 0 < -g 1 0; omega,?_⟩
      simp [Rel]
    exact ⟨g,hp,Rel.refl g⟩
  let m := (v 1 0).toNat - 1
  obtain ⟨⟨u,k⟩,⟨l,hl⟩,_⟩ := cell (c := m+1) v (by unfold m; omega)
  refine ⟨.inr ⟨m,u,k⟩,he.trans ?_⟩
  rw [hl]
  simp [Rel,mat,ModularGroup.coe_T_zpow]


def index (g : Gamma) : Cell := (mat_exists g).choose
lemma index_rel (g : Gamma) : Rel g (mat (index g)) := (mat_exists g).choose_spec

lemma index_cancel (g : Gamma) (i : Cell) : index (mat (index (mat i*g))*g⁻¹) = i := by
  apply mat_unique
  apply (index_rel _).symm.trans
  have h := ((index_rel (mat i*g)).right g⁻¹).symm
  simpa only [mul_inv_cancel_right] using h

def perm (g : Gamma) : Equiv.Perm Cell where
  toFun i := index (mat i*g)
  invFun i := index (mat i*g⁻¹)
  left_inv := index_cancel g
  right_inv i := by simpa only [inv_inv] using index_cancel g⁻¹ i

def xy (z : ℍ) : Plane := (z.im,z.re)

lemma frac_T (k : ℤ) (z : ℍ) : ↑(ModularGroup.T^k • z) = (z:ℂ) + k := by
  rw [← frac_eq]
  simp [frac,ModularGroup.coe_T_zpow]

lemma point_xy (z : ℍ) : point (xy z).2 (xy z).1 = (z:ℂ) :=
  Complex.re_add_im _

lemma seed_rel (F : Test) (n : ℕ) (z : ℍ) {g h : Gamma} (he : Rel g h) :
    seed F n ↑(g • z) = seed F n ↑(h • z) := by
  obtain ⟨k,hk⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero he
  have ha := hk (h • z)
  rw [← SemigroupAction.mul_smul,inv_mul_cancel_right] at ha
  rw [ha,frac_T]
  simp only [seed,Complex.add_re,Complex.add_im,Complex.intCast_re,Complex.intCast_im,
    add_zero,e_shift]

theorem automorphic (F : Test) (n : ℕ) (g : Gamma) (z : ℍ) :
    poincare F n (g • z).im (g • z).re = poincare F n z.im z.re := by
  erw [← cell_sum F n (xy (g • z)) (g • z).im_pos,← cell_sum F n (xy z) z.im_pos,
    ← (perm g).tsum_eq (onCell F n (xy z))]
  apply tsum_congr
  intro i
  rw [onCell,onCell,point_xy,point_xy,frac_eq,frac_eq,← SemigroupAction.mul_smul]
  exact seed_rel F n z (index_rel _)

theorem chart_invariant {μ : MeasureTheory.Measure Plane} (q : Tiling μ) (F : Test) (n : ℕ) :
    invariant μ F n := by
  intro i
  filter_upwards [q.upper] with z hz
  let w : ℍ := ⟨point z.2 z.1,by simpa using hz⟩
  have hw : (w:ℂ) = point z.2 z.1 := rfl
  let k := (1-⌈(mat i • w).re⌉:ℤ)
  have he : chart i z = xy ((ModularGroup.T^k * mat i) • w) := by
    rw [chart,← hw,frac_eq,SemigroupAction.mul_smul]
    change ((mat i • w).im,fold (mat i • w).re) =
      ((↑(ModularGroup.T^k • (mat i • w)):ℂ).im,(↑(ModularGroup.T^k • (mat i • w)):ℂ).re)
    rw [frac_T]
    simp [fold,k]
  rw [he]
  apply (automorphic F n _ w).trans
  change poincare F n (point z.2 z.1).im (point z.2 z.1).re = _
  rw [im_point,re_point]

#print axioms chart_invariant

end Maass.Kuz
