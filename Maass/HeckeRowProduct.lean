import Maass.HeckeRepresentatives

/-!
# Multiplication of a triangular row by a prime row

When the upper left entry is prime to p, multiplication permutes the
p residue classes. When it is divisible by p, all p translates coincide.
-/
noncomputable section
set_option autoImplicit false
open Real Finset
namespace Maass.Kuz
namespace Products

variable {p d a : ℕ} {f : ℝ → ℂ}

lemma residues (hp : 0 < p) (ha : p.Coprime a) (F : ℕ → ℂ) :
    ∑ i ∈ range p, F (a*i%p) = ∑ i ∈ range p, F i := by
  let g : Fin p → Fin p := fun i => ⟨a*i.val%p,Nat.mod_lt _ hp⟩
  have hg : Function.Injective g := by
    intro i j h
    have hm : a*i.val ≡ a*j.val [MOD p] := congrArg Fin.val h
    exact Fin.ext ((hm.cancel_left_of_coprime ha).eq_of_lt_of_lt i.isLt j.isLt)
  let e := Equiv.ofBijective g ⟨hg,Finite.injective_iff_surjective.mp hg⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i => F (a*i%p)) p,← Fin.sum_univ_eq_sum_range F p]
  exact Equiv.sum_comp e fun i => F i.val

lemma join (f : ℝ → ℂ) (p d : ℕ) (x : ℝ) :
    heckeRow (heckeRow f d) p x = heckeRow f (p*d) x := by
  unfold heckeRow
  rw [Nat.mul_comm p d,sum_comm]
  let F := fun i : Fin (d*p) => f ((x+i.val)/(d*p:ℝ))
  have h := Equiv.sum_comp (@finProdFinEquiv d p) F
  rw [Fintype.sum_prod_type] at h
  simp only [F,finProdFinEquiv_apply_val] at h
  simp only [← Fin.sum_univ_eq_sum_range,Nat.cast_mul]
  rw [← h]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  push_cast
  rcases p.eq_zero_or_pos with rfl|hp
  · exact Fin.elim0 j
  rcases d.eq_zero_or_pos with rfl|hd
  · exact Fin.elim0 i
  field_simp
  ring

lemma coprime_row (hf : Function.Periodic f 1) (hp : 0 < p) (ha : p.Coprime a)
    (x : ℝ) : heckeRow (fun z => f (a*z)) p x = heckeRow f p (a*x) := by
  rw [heckeRow,heckeRow,← residues hp ha (fun i : ℕ => f ((a*x+i)/p))]
  apply sum_congr rfl
  intro i _
  have h : a*((x+i)/p) = (a*x+↑(a*i%p:ℕ))/p + ↑(a*i/p:ℕ)*(1:ℝ) := by
    have ht : (↑(a*i%p:ℕ):ℝ) + (p:ℝ)*↑(a*i/p:ℕ) = a*(i:ℝ) := by
      exact_mod_cast Nat.mod_add_div (a*i) p
    field_simp
    linear_combination -ht
  rw [h,hf.nat_mul _ _]

lemma divisible_row (hf : Function.Periodic f 1) (hp : 0 < p) (ha : p ∣ a)
    (x : ℝ) : heckeRow (fun z => f (a*z)) p x = (p:ℂ) * f (↑(a/p:ℕ)*x) := by
  have h (i : ℕ) : f (a*((x+i)/p)) = f (↑(a/p:ℕ)*x) := by
    have he : a*((x+i)/p) = ↑(a/p:ℕ)*x + ↑((a/p)*i:ℕ)*(1:ℝ) := by
      have ht : (↑(a/p:ℕ):ℝ) * p = a := by exact_mod_cast Nat.div_mul_cancel ha
      push_cast
      field_simp
      linear_combination -(x+i) * ht
    rw [he,hf.nat_mul _ _]
  simp only [heckeRow,h,sum_const,card_range,nsmul_eq_mul]



variable {n : ℕ}

lemma split_left (hp : p.Prime) (hn : 0 < n) (F : ℕ × ℕ → ℂ) :
    (∑ q ∈ (p*n).divisorsAntidiagonal, if p ∣ q.1 then F q else 0) =
    ∑ q ∈ n.divisorsAntidiagonal, F (p*q.1,q.2) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun q _ => (p*q.1,q.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q h
    exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨(mul_assoc _ _ _).trans (congrArg (p * ·) (Nat.mem_divisorsAntidiagonal.mp h).1),
      (Nat.mul_pos hp.pos hn).ne'⟩,dvd_mul_right _ _⟩
  · intro i _ j _ he
    exact Prod.ext (mul_left_cancel₀ hp.ne_zero (Prod.mk.inj he).1) (Prod.mk.inj he).2
  · rintro ⟨a,d⟩ h
    obtain ⟨h,⟨b,hb⟩⟩ := mem_filter.mp h
    change a = p*b at hb
    subst a
    have he : p*b*d = p*n := (Nat.mem_divisorsAntidiagonal.mp h).1
    rw [mul_assoc] at he
    exact ⟨(b,d),Nat.mem_divisorsAntidiagonal.mpr
      ⟨mul_left_cancel₀ hp.ne_zero he,hn.ne'⟩,rfl⟩

lemma split_right (hp : p.Prime) (hn : 0 < n) (F : ℕ × ℕ → ℂ) :
    (∑ q ∈ (p*n).divisorsAntidiagonal, if p ∣ q.1 then 0 else F q) =
    ∑ q ∈ n.divisorsAntidiagonal, if p ∣ q.1 then 0 else F (q.1,p*q.2) := by
  simp only [← ite_not (p ∣ _),← sum_filter]
  symm
  refine sum_bij (fun q _ => (q.1,p*q.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨(mul_left_comm _ _ _).trans (congrArg (p * ·) (Nat.mem_divisorsAntidiagonal.mp h).1),
      (Nat.mul_pos hp.pos hn).ne'⟩,h'⟩
  · intro i _ j _ he
    exact Prod.ext (Prod.mk.inj he).1 (mul_left_cancel₀ hp.ne_zero (Prod.mk.inj he).2)
  · rintro ⟨a,d⟩ h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    have he : a*d = p*n := (Nat.mem_divisorsAntidiagonal.mp h).1
    obtain ⟨b,rfl⟩ := (hp.dvd_mul.mp (show p ∣ a*d from ⟨n,he⟩)).resolve_left h'
    rw [mul_left_comm] at he
    exact ⟨(a,b),mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨mul_left_cancel₀ hp.ne_zero he,hn.ne'⟩,h'⟩,rfl⟩

lemma partition (hp : p.Prime) (hn : 0 < n) (F : ℕ × ℕ → ℂ) :
    (∑ q ∈ (p*n).divisorsAntidiagonal, F q) =
    (∑ q ∈ n.divisorsAntidiagonal, F (p*q.1,q.2)) +
    ∑ q ∈ n.divisorsAntidiagonal, if p ∣ q.1 then 0 else F (q.1,p*q.2) := by
  rw [← split_left hp hn,← split_right hp hn,← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  split <;> simp

lemma correction (hp : p.Prime) (hn : 0 < n) (F : ℕ × ℕ → ℂ) :
    (∑ q ∈ n.divisorsAntidiagonal, if p ∣ q.1 then F (q.1/p,q.2) else 0) =
    if p ∣ n then ∑ q ∈ (n/p).divisorsAntidiagonal, F q else 0 := by
  split
  · next h =>
      obtain ⟨m,rfl⟩ := h
      have hm := Nat.pos_of_mul_pos_left hn
      rw [split_left hp hm (fun q => F (q.1/p,q.2))]
      simp [Nat.mul_div_cancel_left _ hp.pos]
  · next h =>
      apply sum_eq_zero
      intro q hq
      exact if_neg fun he => h (he.trans ⟨q.2,(Nat.mem_divisorsAntidiagonal.mp hq).1.symm⟩)

#print axioms partition
#print axioms correction

end Products

end Maass.Kuz
