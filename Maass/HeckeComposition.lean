import Maass.HeckeRowProduct

/-!
# The prime Hecke recurrence on continuous waves

Compose first with a prime correspondence. Splitting the divisor
antidiagonal and summing the periodic rows gives the Hecke product,
including its lower-index term when the prime divides the index.
-/
noncomputable section
set_option autoImplicit false
open Real Finset
namespace Maass.Kuz
namespace Products

variable {p n : ℕ}
def raw (W : Wave) (n : ℕ) (y x : ℝ) :=
  ∑ q ∈ n.divisorsAntidiagonal, triangle W y q x

lemma raw_prime (W : Wave) (hp : p.Prime) (y x : ℝ) :
    raw W p y x = W (p*y,p*x) + heckeRow (fun z => W (y/p,z)) p x := by
  have hn : (1,p) ∉ ({(p,1)} : Finset (ℕ × ℕ)) := by simp [hp.ne_one.symm]
  rw [raw,prime_pairs hp,sum_insert hn,sum_singleton,add_comm]
  simp [triangle,heckeRow]

lemma first_part (W : Wave) (p : ℕ) (y x : ℝ) (q : ℕ × ℕ) :
    triangle W (p*y) q (p*x) = triangle W y (p*q.1,q.2) x := by
  simp only [triangle,Nat.cast_mul]
  ring_nf

lemma second_part (W : Wave) (hp : p.Prime) {y : ℝ} (hy : 0 < y) (x : ℝ)
    {q : ℕ × ℕ} (hq : q ∈ n.divisorsAntidiagonal) :
    heckeRow (triangle W (y/p) q) p x =
    (if p ∣ q.1 then 0 else triangle W y (q.1,p*q.2) x) +
    (p:ℂ) * (if p ∣ q.1 then triangle W y (q.1/p,q.2) x else 0) := by
  obtain ⟨ha,hd⟩ := triangle_pos hq
  have hpos := hp.pos
  let f := fun z => W (q.1*(y/p)/q.2,z)
  have hf : Function.Periodic f 1 := W.periodic (by positivity)
  change heckeRow (fun z => heckeRow f q.2 (q.1*z)) p x = _
  by_cases h : p ∣ q.1
  · rw [if_pos h,if_pos h,zero_add,divisible_row (heckeRow_periodic hf hd) hpos h]
    have he : q.1*(y/p) = (↑(q.1/p:ℕ):ℝ)*y := by
      have hm : (↑(q.1/p:ℕ):ℝ)*p = q.1 := by exact_mod_cast Nat.div_mul_cancel h
      field_simp
      linear_combination -hm
    simp [f,he,triangle]
  rw [if_neg h,if_neg h,mul_zero,add_zero,coprime_row (heckeRow_periodic hf hd) hpos
    (hp.coprime_iff_not_dvd.mpr h),join]
  have he : q.1*(y/p)/q.2 = q.1*y/(↑(p*q.2:ℕ):ℝ) := by
    push_cast
    field_simp
  simp only [f,he,triangle]

lemma sum_row {ι : Type} (s : Finset ι) (F : ι → ℝ → ℂ) (p : ℕ) (x : ℝ) :
    heckeRow (fun z => ∑ q ∈ s, F q z) p x = ∑ q ∈ s, heckeRow (F q) p x := by
  simp only [heckeRow]
  rw [sum_comm]

lemma raw_comp (W : Wave) (hp : p.Prime) (hn : 0 < n) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    raw W n (p*y) (p*x) + heckeRow (raw W n (y/p)) p x =
    raw W (p*n) y x + p * (if p ∣ n then raw W (n/p) y x else 0) := by
  have hr : raw W n (y/p) = fun z => ∑ q ∈ n.divisorsAntidiagonal, triangle W (y/p) q z := rfl
  rw [hr,sum_row]
  have h := sum_congr rfl (fun q (hq : q ∈ n.divisorsAntidiagonal) => second_part W hp hy x hq)
  rw [h,sum_add_distrib,← Finset.mul_sum,correction hp hn (fun q => triangle W y q x),
    ← add_assoc]
  simp only [raw,first_part]
  rw [partition hp hn (fun q => triangle W y q x)]

#print axioms raw_comp


def scale (n : ℕ) := (↑(√n):ℂ)⁻¹

lemma scale_mul (p n : ℕ) : scale p * scale n = scale (p*n) := by
  simp [scale,Real.sqrt_mul (Nat.cast_nonneg p),mul_comm]

lemma scale_cancel (hp : 0 < p) {n : ℕ} (h : p ∣ n) :
    scale (p*n) * p = scale (n/p) := by
  obtain ⟨m,rfl⟩ := h
  have hs : (↑(√p):ℂ)^2 = p := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p)
  have he : scale p * scale p * p = 1 := by
    have hne : (↑(√p):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    unfold scale
    field_simp
    exact hs.symm
  rw [Nat.mul_div_cancel_left _ hp,← scale_mul,← scale_mul]
  linear_combination scale m * he

lemma scaled (W : Wave) (n : ℕ) (y x : ℝ) :
    W.hecke n (y,x) = scale n * raw W n y x := rfl

theorem compose (W : Wave) (hp : p.Prime) (hn : 0 < n) {z : Plane} (hz : 0 < z.1) :
    (W.hecke n).hecke p z = W.hecke (p*n) z + if p ∣ n then W.hecke (n/p) z else 0 := by
  rcases z with ⟨y,x⟩
  change 0 < y at hz
  have h : heckeRow (fun t => W.hecke n (y/p,t)) p x =
      scale n * heckeRow (raw W n (y/p)) p x := by simp [heckeRow,scaled,Finset.mul_sum]
  rw [scaled,raw_prime _ hp,scaled,h,← mul_add,← mul_assoc,scale_mul,
    raw_comp W hp hn hz,scaled,scaled,mul_add,← mul_assoc (scale _) (p:ℂ)]
  split
  · next hd => rw [scale_cancel hp.pos hd]
  · simp

#print axioms compose

end Products

end Maass.Kuz
