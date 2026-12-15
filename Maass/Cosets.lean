import Maass.Kloosterman
import Mathlib

/-!
# The positive cells of the modular group at infinity

Choose the sign of a primitive bottom row by requiring a positive first
entry. The parabolic cell is represented by the identity. In the other
cells the two integer translation parameters have distinct roles.
-/
noncomputable section
set_option autoImplicit false
open Matrix
namespace Maass.Kuz

variable {c : ℕ} [NeZero c]

/-- Existence of an integral top row of determinant one. -/
def Primitive (c : ℕ) (d : ℤ) : Prop := ∃ a b : ℤ, a*d - b*c = 1

def row (u : (ZMod c)ˣ) (k : ℤ) : ℤ := u.val.val + c*k

lemma row_mod (u : (ZMod c)ˣ) (k : ℤ) : (row u k : ZMod c) = u.val := by
  simp [row]

lemma row_primitive (u : (ZMod c)ˣ) (k : ℤ) : Primitive c (row u k) := by
  let a : ℤ := (u⁻¹).val.val
  have h : ((a * row u k - 1 : ℤ) : ZMod c) = 0 := by
    simp [a,row_mod]
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  exact ⟨a,b,by linarith⟩

lemma row_injective : Function.Injective (fun q : (ZMod c)ˣ × ℤ => row q.1 q.2) := by
  rintro ⟨u,k⟩ ⟨v,l⟩ h
  change row u k = row v l at h
  have hu : u = v := Units.ext (by rw [← row_mod u k,← row_mod v l,h])
  subst v
  rw [row,row,add_right_inj] at h
  exact Prod.ext rfl (mul_left_cancel₀ (by exact_mod_cast NeZero.ne c) h)

lemma row_surjective (d : ℤ) (hd : Primitive c d) :
    ∃ u : (ZMod c)ˣ, ∃ k : ℤ, row u k = d := by
  obtain ⟨a,b,h⟩ := hd
  have h1 : (a:ZMod c) * d = 1 := by
    simpa using congrArg (fun z : ℤ => (z:ZMod c)) h
  let u : (ZMod c)ˣ := ⟨d,a,mul_comm _ _ |>.trans h1,h1⟩
  refine ⟨u,d/c,?_⟩
  change ↑(d : ZMod c).val + c*(d/c) = d
  rw [ZMod.val_intCast,Int.emod_add_mul_ediv]

/-- Each non-parabolic row is counted exactly once. -/
def rowEquiv (c : ℕ) [NeZero c] : (ZMod c)ˣ × ℤ ≃ {d : ℤ // Primitive c d} :=
  Equiv.ofBijective (fun q => ⟨row q.1 q.2,row_primitive _ _⟩) (by
    constructor
    · exact fun _ _ h => row_injective (congrArg Subtype.val h)
    · rintro ⟨d,hd⟩
      obtain ⟨u,k,h⟩ := row_surjective d hd
      exact ⟨(u,k),Subtype.ext h⟩)


abbrev Gamma := SpecialLinearGroup (Fin 2) ℤ
abbrev a0 (u : (ZMod c)ˣ) : ℤ := (u⁻¹).val.val

lemma det_rep (u : (ZMod c)ˣ) (k : ℤ) :
    a0 u * row u k - ((a0 u * row u k - 1) / c)*c = 1 := by
  have h : ((a0 u * row u k - 1 : ℤ) : ZMod c) = 0 := by simp [a0,row_mod]
  rw [Int.ediv_mul_cancel ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)]
  ring

def rep (u : (ZMod c)ˣ) (k : ℤ) : Gamma :=
  ⟨!![a0 u, (a0 u * row u k - 1) / c; (c:ℤ), row u k], by
    rw [det_fin_two]
    exact det_rep u k⟩

lemma det_one (g : Gamma) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← det_fin_two]
  exact g.property

/-- Two matrices have the same bottom row exactly when they differ
by a left translation. -/
theorem left_coset (g h : Gamma) :
    (g 1 0 = h 1 0 ∧ g 1 1 = h 1 1) ↔ ∃ k : ℤ, g = ModularGroup.T^k * h := by
  constructor
  · rintro ⟨hc,hd⟩
    have hg := det_one g
    rw [hc,hd] at hg
    refine ⟨g 0 1 * h 0 0 - g 0 0 * h 0 1,?_⟩
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_mul,ModularGroup.coe_T_zpow,Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hc,hd]
    · linear_combination h 0 0 * hg - g 0 0 * det_one h
    · linear_combination h 0 1 * hg - g 0 1 * det_one h
  · rintro ⟨k,rfl⟩
    simp

theorem cell (g : Gamma) (h : g 1 0 = (c:ℤ)) :
    ∃! q : (ZMod c)ˣ × ℤ, ∃ l : ℤ, g = ModularGroup.T^l * rep q.1 q.2 := by
  have hpr : Primitive c (g 1 1) := ⟨g 0 0,g 0 1,h ▸ det_one g⟩
  obtain ⟨u,k,hk⟩ := row_surjective _ hpr
  refine ⟨(u,k),(left_coset _ _).mp ⟨h,hk.symm⟩,?_⟩
  intro q hq
  apply row_injective
  exact ((left_coset _ _).mpr hq).2.symm.trans hk.symm

lemma translations (u : (ZMod c)ˣ) (k : ℤ) :
    rep u k = rep u 0 * ModularGroup.T^k := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul,ModularGroup.coe_T_zpow,Matrix.mul_apply,Fin.sum_univ_two]
  have h : row u k = row u 0 + c*k := by simp [row]
  have h' := det_rep u k
  rw [h] at h'
  have hb : (a0 u * (row u 0 + c*k) - 1) / c =
      a0 u * k + (a0 u * row u 0 - 1) / c := by
    apply mul_right_cancel₀ (show (c:ℤ) ≠ 0 by exact_mod_cast NeZero.ne c)
    linear_combination det_rep u 0 - h'
  fin_cases i <;> fin_cases j <;> simp [rep,h]
  · simpa [a0] using hb
  · ring


open UpperHalfPlane
open scoped UpperHalfPlane

/-- Reduction in the action, so the sign of the matrix disappears. -/
theorem cover (g : Gamma) :
    (∃ l : ℤ, ∀ z : ℍ, g • z = ModularGroup.T^l • z) ∨
    ∃ (m : ℕ) (u : (ZMod (m+1))ˣ) (k l : ℤ),
      ∀ z : ℍ, g • z = ModularGroup.T^l • (rep u k • z) := by
  by_cases h : g 1 0 = 0
  · exact Or.inl (ModularGroup.exists_eq_T_zpow_of_c_eq_zero h)
  right
  obtain ⟨g',hp,he⟩ : ∃ g' : Gamma, 0 < g' 1 0 ∧ ∀ z : ℍ, g • z = g' • z := by
    rcases lt_or_gt_of_ne h with hn|hp
    · exact ⟨-g,by change 0 < -g 1 0; omega,fun z => (ModularGroup.SL_neg_smul g z).symm⟩
    · exact ⟨g,hp,fun _ => rfl⟩
  let m := (g' 1 0).toNat - 1
  obtain ⟨⟨u,k⟩,⟨l,hl⟩,_⟩ := cell (c := m+1) g' (by unfold m; omega)
  exact ⟨m,u,k,l,fun z => by rw [he,hl,SemigroupAction.mul_smul]⟩

def frac (g : Gamma) (z : ℂ) : ℂ :=
  (g 0 0*z + g 0 1) / (g 1 0*z + g 1 1)

lemma frac_eq (g : Gamma) (z : ℍ) : frac g z = ↑(g • z) := by
  rw [coe_specialLinearGroup_apply]
  simp [frac]

lemma rep_frac (u : (ZMod c)ˣ) (k : ℤ) (z : ℂ) (hz : 0 < z.im) :
    frac (rep u k) z =
      (a0 u:ℂ) / c - 1 / ((c:ℂ)^2 * (z + (row u k:ℂ)/c)) := by
  let b := (a0 u * row u k - 1) / c
  have h : (a0 u:ℂ) * row u k - b*c = 1 := by exact_mod_cast det_rep u k
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hn : (c:ℂ)*z + row u k ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp [Complex.mul_im] at hi
    exact hz.ne' (hi.resolve_left (NeZero.ne c))
  change ((a0 u:ℂ)*z + b) / ((↑(c:ℤ):ℂ)*z + row u k) = _
  simp only [Int.cast_natCast] at h ⊢
  rw [show (c:ℂ)^2 * (z + (row u k:ℂ)/c) = c * ((c:ℂ)*z + row u k) by field_simp]
  rw [mul_comm (c:ℂ) z] at hn
  field_simp [hc,hn]
  linear_combination -h

#print axioms cell
#print axioms cover
#print axioms rep_frac

end Maass.Kuz
