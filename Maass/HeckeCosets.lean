import Maass.Reflection

/-!
# Triangular representatives of the positive determinant matrices

The left action of SL₂(ℤ) admits a unique triangular representative for
each orbit. Right multiplication permutes these representatives.
-/
noncomputable section
set_option autoImplicit false
open Matrix
namespace Maass.Kuz
namespace Tri

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
abbrev Rep (n : ℕ) := Σ q : ↥(n.divisorsAntidiagonal), Fin q.val.2
variable {n : ℕ}
def a (q : Rep n) := q.1.val.1
def b (q : Rep n) := q.2.val
def d (q : Rep n) := q.1.val.2
lemma a_pos (q : Rep n) : 0 < a q := (triangle_pos q.1.property).1
lemma d_pos (q : Rep n) : 0 < d q := (triangle_pos q.1.property).2
lemma b_lt (q : Rep n) : b q < d q := q.2.isLt
lemma ad (q : Rep n) : a q * d q = n := (Nat.mem_divisorsAntidiagonal.mp q.1.property).1

def upper (q : Rep n) : Mat := !![(a q:ℤ), (b q:ℤ); 0, (d q:ℤ)]
@[simp] lemma det_upper (q : Rep n) : (upper q).det = (n:ℤ) := by
  simp [upper,det_fin_two,← Nat.cast_mul,ad]

lemma ext {p q : Rep n} (ha : a p = a q) (hd : d p = d q) (hb : b p = b q) : p = q := by
  rcases p with ⟨⟨⟨i,j⟩,hi⟩,b⟩
  rcases q with ⟨⟨⟨k,l⟩,hk⟩,c⟩
  change i = k at ha
  change j = l at hd
  subst k l
  exact congrArg (fun r => (⟨_,r⟩ : Rep n)) (Fin.ext hb)

lemma bezout (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ g : Gamma, g 0 0 * x + g 0 1 * y > 0 ∧ g 1 0 * x + g 1 1 * y = 0 := by
  let r : ℤ := x.gcd y
  have hr : 0 < r := by
    dsimp only [r]
    rcases h with h|h
    · exact_mod_cast Int.gcd_pos_of_ne_zero_left y h
    · exact_mod_cast Int.gcd_pos_of_ne_zero_right x h
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left x y
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right x y
  change x = r * u at hu
  change y = r * v at hv
  have he : x.gcdA y * x + x.gcdB y * y = r := by
    rw [mul_comm,mul_comm (x.gcdB y)]
    exact (Int.gcd_eq_gcd_ab x y).symm
  have hh : x.gcdA y * u - x.gcdB y * -v = 1 := by
    apply mul_left_cancel₀ hr.ne'
    linear_combination he - x.gcdA y * hu - x.gcdB y * hv
  refine ⟨⟨!![x.gcdA y, x.gcdB y; -v,u],by rw [det_fin_two]; exact hh⟩,?_,?_⟩
  · exact he.symm ▸ hr
  · change -v * x + u * y = 0
    rw [hu,hv]
    ring



lemma reduce_upper (M : Mat) (hn : 0 < n) (hm : M.det = (n:ℤ))
    (ha : 0 < M 0 0) (hc : M 1 0 = 0) :
    ∃ (p : Rep n) (g : Gamma), g.val * M = upper p := by
  rw [det_fin_two,hc,mul_zero,sub_zero] at hm
  have hd : 0 < M 1 1 := pos_of_mul_pos_right (hm.symm ▸ (by exact_mod_cast hn : 0 < (n:ℤ))) ha.le
  have hb := Int.emod_nonneg (M 0 1) hd.ne'
  have hb' := Int.emod_lt_of_pos (M 0 1) hd
  have h : ((M 0 0).toNat, (M 1 1).toNat) ∈ n.divisorsAntidiagonal := by
    refine Nat.mem_divisorsAntidiagonal.mpr ⟨?_,hn.ne'⟩
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hd.le,hm]
  let p : Rep n := ⟨⟨_,h⟩,⟨(M 0 1 % M 1 1).toNat,by dsimp; omega⟩⟩
  have hap : (a p:ℤ) = M 0 0 := Int.toNat_of_nonneg ha.le
  have hbp : (b p:ℤ) = M 0 1 % M 1 1 := Int.toNat_of_nonneg hb
  have hdp : (d p:ℤ) = M 1 1 := Int.toNat_of_nonneg hd.le
  refine ⟨p,ModularGroup.T^(-(M 0 1 / M 1 1)),?_⟩
  ext i j
  rw [ModularGroup.coe_T_zpow,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [upper,hap,hbp,hdp,hc]
  linear_combination -(Int.emod_add_ediv_mul (M 0 1) (M 1 1))

theorem reduce (M : Mat) (hn : 0 < n) (hm : M.det = (n:ℤ)) :
    ∃ (p : Rep n) (g : Gamma), g.val * M = upper p := by
  have h : M 0 0 ≠ 0 ∨ M 1 0 ≠ 0 := by
    by_contra! h
    simp [det_fin_two,h.1,h.2] at hm
    omega
  obtain ⟨g,ha,hc⟩ := bezout _ _ h
  obtain ⟨p,k,hk⟩ := reduce_upper (g.val * M) hn (by rw [det_mul,g.property,one_mul,hm])
    (by rw [Matrix.mul_apply,Fin.sum_univ_two]; exact ha)
    (by rw [Matrix.mul_apply,Fin.sum_univ_two]; exact hc)
  exact ⟨p,k*g,by change k.val * g.val * M = _; rw [mul_assoc,hk]⟩



theorem unique {p q : Rep n} (g : Gamma) (h : g.val * upper p = upper q) : p = q := by
  have hentry (i j : Fin 2) := congrArg (fun X : Mat => X i j) h
  have hc := hentry 1 0
  have ha := hentry 0 0
  have hd := hentry 1 1
  have hb := hentry 0 1
  simp [upper,Matrix.mul_apply,Fin.sum_univ_two] at hc ha hd hb
  have hc' : g 1 0 = 0 := hc.resolve_right (a_pos p).ne'
  have hg := det_one g
  rw [hc',mul_zero,sub_zero] at hg
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hg with ⟨h1,h2⟩|⟨h1,_⟩
  · rw [h1,one_mul] at ha hb
    rw [hc',zero_mul,zero_add,h2,one_mul] at hd
    refine ext (by omega) (by omega) ?_
    have hl : (b p:ℤ) < d p := by exact_mod_cast b_lt p
    have hr : (b q:ℤ) < d p := by rw [hd]; exact_mod_cast b_lt q
    have hm := congrArg (fun u : ℤ => u % (d p:ℤ)) hb
    dsimp at hm
    rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) hl,
      Int.emod_eq_of_lt (by omega) hr] at hm
    omega
  · rw [h1,neg_one_mul] at ha
    have := a_pos p
    omega

lemma n_pos (p : Rep n) : 0 < n :=
  (ad p) ▸ Nat.mul_pos (a_pos p) (d_pos p)

def index (g : Gamma) (p : Rep n) : Rep n :=
  (reduce (upper p * g.val) (n_pos p) (by rw [det_mul,g.property,mul_one,det_upper])).choose

lemma index_spec (g : Gamma) (p : Rep n) :
    ∃ k : Gamma, k.val * (upper p * g.val) = upper (index g p) :=
  (reduce (upper p * g.val) (n_pos p) (by rw [det_mul,g.property,mul_one,det_upper])).choose_spec

theorem index_inv (g : Gamma) (p : Rep n) : index g⁻¹ (index g p) = p := by
  obtain ⟨k,hk⟩ := index_spec g p
  obtain ⟨l,hl⟩ := index_spec g⁻¹ (index g p)
  symm
  apply unique (l*k)
  change l.val * k.val * upper p = _
  have hi : g.val * g⁻¹.val = (1:Mat) := by
    change (g*g⁻¹).val = _
    rw [mul_inv_cancel]
    rfl
  rw [← hl,← hk,mul_assoc,mul_assoc,mul_assoc,hi,mul_one]

def perm (g : Gamma) : Equiv.Perm (Rep n) where
  toFun := index g
  invFun := index g⁻¹
  left_inv := index_inv g
  right_inv p := by simpa using index_inv g⁻¹ p

#print axioms reduce
#print axioms unique
#print axioms index_inv

end Tri

end Maass.Kuz
