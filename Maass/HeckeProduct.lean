import Maass.HeckeMean

/-!
# Euler factors and nonvanishing in the half-plane of absolute convergence
-/
noncomputable section
set_option autoImplicit false
open Maass.MellinK
namespace Maass.Kuz

variable {g : ℕ → ℂ} {z : ℂ} {p : ℕ}

lemma abs_summable (ha : Absolute g z) : Summable (LSeries.term g z) := by
  apply Summable.of_norm
  rw [← summable_nat_add_iff 1]
  simpa only [LSeries.norm_term_eq,Nat.succ_ne_zero,if_false] using ha

lemma abs_eq_series (ha : Absolute g z) :
    dirichlet g z = ∑' n, LSeries.term g z n := by
  rw [(abs_summable ha).tsum_eq_zero_add,LSeries.term_zero,zero_add,dirichlet]
  exact tsum_congr fun i => (LSeries.term_of_ne_zero (Nat.succ_ne_zero i) _ _).symm

lemma HeckeLaw.term_mul (he : HeckeLaw g) (z : ℂ) {m n : ℕ} (hc : m.Coprime n) :
    LSeries.term g z (m*n) = LSeries.term g z m * LSeries.term g z n := by
  rcases m.eq_zero_or_pos with rfl|hm
  · simp
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  rw [LSeries.term_of_ne_zero (Nat.mul_pos hm hn).ne',LSeries.term_of_ne_zero hm.ne',
    LSeries.term_of_ne_zero hn.ne',Nat.cast_mul,Complex.natCast_mul_natCast_cpow,
    ← he.coprime hm hn hc,div_mul_div_comm]

lemma term_power (g : ℕ → ℂ) (z : ℂ) (hp : p.Prime) (k : ℕ) :
    LSeries.term g z (p^k) = g (p^k) / ((p:ℂ)^z)^k := by
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero),Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]

def factorTail (g : ℕ → ℂ) (z : ℂ) (p : ℕ) :=
  LSeries.term 1 z (p^2) - LSeries.term g z p

lemma HeckeLaw.localRec (he : HeckeLaw g) (z : ℂ) (hp : p.Prime) (k : ℕ) :
    LSeries.term g z p * LSeries.term g z (p^(k+1)) =
      LSeries.term g z (p^(k+2)) + LSeries.term 1 z (p^2) * LSeries.term g z (p^k) := by
  rw [LSeries.term_of_ne_zero hp.ne_zero,term_power g z hp,term_power g z hp,
    term_power 1 z hp,term_power g z hp,div_mul_div_comm,div_mul_div_comm,he.recurrence hp]
  simp only [Pi.one_apply,one_mul,pow_succ]
  ring



theorem HeckeLaw.local_product (he : HeckeLaw g) (h1 : g 1 = 1) (ha : Absolute g z)
    (hp : p.Prime) :
    (∑' k : ℕ, LSeries.term g z (p^k)) * (1 + factorTail g z p) = 1 := by
  let u (k : ℕ) := LSeries.term g z (p^k)
  have hu : Summable u := (abs_summable ha).comp_injective (Nat.pow_right_injective hp.two_le)
  have hv := (summable_nat_add_iff 1).mpr hu
  have hw := (summable_nat_add_iff 2).mpr hu
  have h : LSeries.term g z p * (∑' k, u (k+1)) =
      (∑' k, u (k+2)) + LSeries.term 1 z (p^2) * (∑' k, u k) := by
    rw [← tsum_mul_left,← tsum_mul_left,← hw.tsum_add (hu.mul_left _)]
    exact tsum_congr (he.localRec z hp)
  have hi : u 0 = 1 := by simp [u,LSeries.term_def,h1]
  have hj : u 1 = LSeries.term g z p := by simp [u]
  have ha' := hu.tsum_eq_zero_add
  have hb' := hv.tsum_eq_zero_add
  rw [hi] at ha'
  rw [zero_add,hj] at hb'
  change (∑' k, u k) * (1 + (LSeries.term 1 z (p^2) - LSeries.term g z p)) = 1
  linear_combination (1-LSeries.term g z p) * ha' + hb' - h

theorem tail_product (ha : Absolute g z) (hz : 1 < z.re) :
    Multipliable (fun p : Nat.Primes => 1 + factorTail g z p) := by
  have hi : Function.Injective (fun p : Nat.Primes => p.val) := Subtype.val_injective
  have hh : Summable (LSeries.term 1 z) := LSeriesSummable_one_iff.mpr hz
  have hu := hh.comp_injective ((Nat.pow_left_injective (by decide : 2 ≠ 0)).comp hi)
  exact multipliable_one_add_of_summable (hu.sub ((abs_summable ha).comp_injective hi)).norm


theorem HeckeLaw.euler_inverse (he : HeckeLaw g) (h1 : g 1 = 1) (ha : Absolute g z)
    (hz : 1 < z.re) :
    dirichlet g z * (∏' p : Nat.Primes, (1 + factorTail g z p)) = 1 := by
  have h0 := LSeries.term_zero g z
  have hu : LSeries.term g z 1 = 1 := by simp [h1]
  have h := EulerProduct.eulerProduct_hasProd hu (fun h => he.term_mul z h)
    (abs_summable ha).norm h0
  have hprod := h.mul (tail_product ha hz).hasProd
  have hv : (fun p : Nat.Primes =>
      (∑' k : ℕ, LSeries.term g z (p.val^k)) * (1 + factorTail g z p.val)) = fun _ => 1 :=
    funext (fun p => he.local_product h1 ha p.property)
  rw [hv,← abs_eq_series ha] at hprod
  exact hprod.unique hasProd_one

lemma JointHecke.one {W : Wave} (he : JointHecke W g) {v : ℝ} (hv : 0 < v)
    (hc : W.coeff 1 v ≠ 0) : g 1 = 1 := by
  apply mul_right_cancel₀ hc
  simpa using (he.coeff Nat.one_pos hv).symm

theorem JointHecke.nonzero {W : Wave} (he : JointHecke W g) {v B : ℝ} (hv : 0 < v)
    (hc : W.coeff 1 v ≠ 0) (h : ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖W (y,x)‖ ≤ B)
    (z : ℂ) (hz : 1 < z.re) : dirichlet g z ≠ 0 :=
  left_ne_zero_of_mul (((he.law hv hc).euler_inverse (he.one hv hc)
    (he.absolute hv hc h z hz) hz).trans_ne one_ne_zero)

#print axioms HeckeLaw.euler_inverse
#print axioms JointHecke.nonzero

end Maass.Kuz
