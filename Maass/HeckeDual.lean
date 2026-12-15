import Maass.HeckeAction

/-!
# Reversing a Hecke correspondence

Taking adjugates permutes the integral matrices of determinant n.
At the level of the upper half-plane this permutation replaces each
map by its inverse and preserves hyperbolic area.
-/
noncomputable section
set_option autoImplicit false
open Matrix UpperHalfPlane MeasureTheory
open scoped UpperHalfPlane
namespace Maass.Kuz
namespace Tri

variable {n : ℕ}
abbrev Edge (n : ℕ) := Rep n × Gamma
def matrix (e : Edge n) : Mat := e.2.val * upper e.1
lemma matrix_det (e : Edge n) : (matrix e).det = (n:ℤ) := by
  rw [matrix,det_mul,e.2.property,one_mul,det_upper]

lemma inv_mul (g : Gamma) : g⁻¹.val * g.val = (1:Mat) := by
  change (g⁻¹*g).val = _
  rw [inv_mul_cancel]
  rfl

lemma cancel {X Y M : Mat} (h : X * M = Y * M) (hm : M.det ≠ 0) : X = Y := by
  have he := congrArg (fun A => A * M.adjugate) h
  simp only [mul_assoc,mul_adjugate,mul_smul_comm,mul_one] at he
  ext i j
  exact mul_left_cancel₀ hm (congrArg (fun A : Mat => A i j) he)

lemma matrix_inj : Function.Injective (matrix (n:=n)) := by
  rintro ⟨p,g⟩ ⟨q,k⟩ h
  change g.val * upper p = k.val * upper q at h
  have he : p = q := by
    apply unique (k⁻¹*g)
    change k⁻¹.val * g.val * upper p = _
    rw [mul_assoc,h,← mul_assoc,inv_mul,one_mul]
  subst q
  have hp : (upper p).det ≠ 0 := by rw [det_upper]; exact_mod_cast (n_pos p).ne'
  exact Prod.ext rfl (Subtype.ext (cancel h hp))

lemma matrix_surj (hn : 0 < n) (M : Mat) (h : M.det = (n:ℤ)) :
    ∃ e : Edge n, matrix e = M := by
  obtain ⟨p,g,hp⟩ := reduce M hn h
  refine ⟨(p,g⁻¹),?_⟩
  change g⁻¹.val * upper p = _
  rw [← hp,← mul_assoc,inv_mul,one_mul]

lemma flip_exists (e : Edge n) : ∃ q : Edge n, matrix q = (matrix e).adjugate := by
  apply matrix_surj (n_pos e.1)
  simp [det_adjugate,matrix_det]

def flip (e : Edge n) := (flip_exists e).choose

theorem matrix_flip (e : Edge n) : matrix (flip e) = (matrix e).adjugate :=
  (flip_exists e).choose_spec

@[simp] theorem flip_flip (e : Edge n) : flip (flip e) = e := by
  apply matrix_inj
  rw [matrix_flip,matrix_flip,adjugate_adjugate _ (by simp)]
  simp

def reverse (n : ℕ) : Equiv.Perm (Edge n) := ⟨flip,flip,flip_flip,flip_flip⟩



def move (e : Edge n) (z : ℍ) := e.2 • atH e.1 z

lemma move_rel (e : Edge n) (z : ℍ) : Rel (matrix e) z (move e z) :=
  (gamma_rel e.2 _).comp ((upper_rel e.1 z _).mpr rfl)

@[simp] lemma move_flip (e : Edge n) (z : ℍ) : move (flip e) (move e z) = z := by
  have h := (move_rel (flip e) _).comp (move_rel e z)
  rw [matrix_flip,adjugate_mul,matrix_det] at h
  simp [Rel] at h
  rw [UpperHalfPlane.ext_iff]
  apply mul_left_cancel₀ (by exact_mod_cast (n_pos e.1).ne' : (n:ℂ) ≠ 0)
  exact (mul_comm _ _).trans h.symm

lemma atH_preserving (p : Rep n) : MeasurePreserving (atH p) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![(a p:ℝ), (b p:ℝ); 0, (d p:ℝ)]
  have hp : 0 < M.det := by
    simp [M,det_fin_two]
    exact mul_pos (by exact_mod_cast a_pos p) (by exact_mod_cast d_pos p)
  let g := GeneralLinearGroup.mkOfDetNeZero M hp.ne'
  have hg : (0:ℝ) < ↑(GeneralLinearGroup.det g) := hp
  have he : atH p = (fun z : ℍ => g • z) := by
    funext z
    apply (upper_rel p z _).mp
    rw [Rel,coe_smul_of_det_pos hg]
    simp [num,denom,g,M,upper,(d_pos p).ne']
  rw [he]
  exact measurePreserving_smul g volume

lemma move_preserving (e : Edge n) : MeasurePreserving (move e) :=
  (preserves e.2).comp (atH_preserving e.1)

#print axioms move_flip
#print axioms move_preserving

end Tri

end Maass.Kuz
