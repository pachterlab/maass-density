import Maass.HeckeParity

/-!
# Absolute convergence of the logarithmic prime-power series

Index the principal term by the distinct prime powers p^(k+1). The
correction at exponent k+2 factors through the pair (p²,p^k), which
also determines the prime and exponent. This gives summability on
the full open half-plane using two ordinary Dirichlet series.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology Maass.MellinK
namespace Maass.Kuz
namespace PrimeLog

variable {g : ℕ → ℂ} {z : ℂ}

/-- Absolute convergence throughout the right half-plane. -/
def Right (g : ℕ → ℂ) : Prop := ∀ z : ℂ, 1 < z.re → Absolute g z

lemma Right.abscissa (h : Right g) (hz : 1 < z.re) :
    LSeries.abscissaOfAbsConv g < z.re := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have hi : LSeriesSummable g r := abs_summable (h r (by simpa using hr))
  exact hi.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by simpa using hr'))

lemma right_one : Right 1 := by
  intro z hz
  simp only [Absolute,Pi.one_apply,norm_one]
  exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hz)

lemma log_majorant (g : ℕ → ℂ) (z : ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ‖(log p:ℝ) * LSeries.term g z (p^(k+1))‖ ≤
      ‖LSeries.term (LSeries.logMul g) z (p^(k+1))‖ := by
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have h2 : (p:ℝ) ≤ ↑(p^(k+1):ℕ) := by
    exact_mod_cast (Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p (by omega : k+1 ≠ 0)))
  have he : Complex.log (↑(p^(k+1):ℕ)) = (↑(log (p^(k+1):ℕ)):ℂ) := by
    rw [Complex.ofReal_log (by positivity),Complex.ofReal_natCast]
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero),
    LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero),LSeries.logMul,he,
    mul_div_assoc,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg h1),Real.norm_of_nonneg (Real.log_nonneg (h1.trans h2))]
  exact mul_le_mul_of_nonneg_right (Real.log_le_log h0 h2) (norm_nonneg _)

abbrev Index := Nat.Primes × ℕ

def leading (g : ℕ → ℂ) (z : ℂ) (i : Index) : ℂ :=
  (log i.1.val:ℝ) * LSeries.term g z (i.1.val^(i.2+1))

def shifted (g : ℕ → ℂ) (z : ℂ) (i : Index) : ℂ :=
  (log i.1.val:ℝ) * LSeries.term 1 z (i.1.val^2) * LSeries.term g z (i.1.val^i.2)

lemma leading_sum (h : Right g) (hz : 1 < z.re) : Summable (leading g z) := by
  have hi : Function.Injective (fun i : Index => i.1.val^(i.2+1)) := by
    intro i j hij
    obtain ⟨hp,hk⟩ := i.1.property.pow_inj j.1.property hij
    exact Prod.ext (Subtype.ext hp) hk
  have hs : Summable (LSeries.term (LSeries.logMul g) z) :=
    LSeriesSummable_logMul_of_lt_re (h.abscissa hz)
  exact Summable.of_norm_bounded (hs.norm.comp_injective hi)
    (fun i => log_majorant g z i.1.property i.2)



lemma shifted_sum (h : Right g) (hz : 1 < z.re) : Summable (shifted g z) := by
  have hi : Function.Injective (fun i : Index => (i.1.val^2,i.1.val^i.2)) := by
    rintro ⟨p,k⟩ ⟨q,l⟩ he
    have hp : p = q := Subtype.ext
      (Nat.pow_left_injective (by decide : 2 ≠ 0) (congrArg Prod.fst he))
    subst q
    exact Prod.ext rfl (Nat.pow_right_injective p.property.two_le (congrArg Prod.snd he))
  have hs : Summable (LSeries.term (LSeries.logMul 1) z) :=
    LSeriesSummable_logMul_of_lt_re (right_one.abscissa hz)
  have hm := hs.norm.mul_norm (abs_summable (h z hz)).norm
  apply Summable.of_norm_bounded (hm.comp_injective hi)
  intro i
  unfold shifted
  simp only [Function.comp_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (by simpa only [norm_mul] using log_majorant 1 z i.1.property 1) (norm_nonneg _)

def correction (g : ℕ → ℂ) (z : ℂ) (i : Index) : ℂ :=
  match i.2 with
  | 0 => 0
  | k+1 => shifted g z (i.1,k)

lemma correction_sum (h : Right g) (hz : 1 < z.re) : Summable (correction g z) := by
  have hi : Function.Injective (fun i : Index => (i.1,i.2+1)) := by
    intro i j hij
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at hij
    exact Prod.ext hij.1 hij.2
  apply (hi.summable_iff ?_).mp
  · exact shifted_sum h hz
  · rintro ⟨p,_|k⟩ hn
    · rfl
    · exact False.elim (hn ⟨(p,k),rfl⟩)

def atom (g : ℕ → ℂ) (z : ℂ) (i : Index) := leading g z i - correction g z i

theorem atom_sum (h : Right g) (hz : 1 < z.re) : Summable (atom g z) :=
  (leading_sum h hz).sub (correction_sum h hz)

#print axioms atom_sum



open Maass.Density.Explicit

lemma atom_eq (h1 : g 1 = 1) (p : Nat.Primes) (k : ℕ) (z : ℂ) :
    atom g z (p,k) =
      (log p.val:ℝ) * coeffPower g p.val k / (↑(p.val^(k+1):ℕ):ℂ)^z := by
  cases k with
  | zero =>
    simp only [atom,leading,correction,sub_zero,zero_add,pow_one,coeffPower,
      LSeries.term_of_ne_zero p.property.ne_zero,mul_div_assoc]
  | succ k =>
    have he : coeffPower g p.val (k+1) = g (p.val^(k+2)) - g (p.val^k) := by
      cases k <;> simp [coeffPower,h1,Maass.Density.diffAt]
    have hd : (↑(p.val^(k+2):ℕ):ℂ)^z = (↑(p.val^2:ℕ):ℂ)^z * (↑(p.val^k:ℕ):ℂ)^z := by
      rw [add_comm k,pow_add,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
    simp only [atom,leading,correction,shifted,he,
      LSeries.term_of_ne_zero (pow_ne_zero _ p.property.ne_zero),Pi.one_apply]
    rw [mul_sub,sub_div,mul_div_assoc,mul_div_assoc,hd]
    ring

def reorder (i : Index) : ℕ × ℕ := (i.2,i.1.val)

lemma reorder_inj : Function.Injective reorder := by
  rintro ⟨p,k⟩ ⟨q,l⟩ he
  simp only [reorder,Prod.mk.injEq] at he
  exact Prod.ext (Subtype.ext he.2) he.1

lemma term_eq (h1 : g 1 = 1) (i : Index) (c y : ℝ) :
    term g c (reorder i) y = atom g (c+y*Complex.I) i := by
  obtain ⟨p,k⟩ := i
  have hn : 0 < (↑(p.val^(k+1):ℕ):ℝ) := by exact_mod_cast pow_pos p.property.pos _
  rw [atom_eq h1,term,reorder,if_pos p.property]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_ne_zero (k+1) p.property.ne_zero)),
    ← Complex.ofReal_natCast (p.val^(k+1)),← Complex.ofReal_log hn.le,Nat.cast_pow,
    neg_mul,Complex.exp_neg,div_eq_mul_inv]

lemma outside (g : ℕ → ℂ) (c y : ℝ) (i : ℕ × ℕ) (hi : i ∉ range reorder) :
    term g c i y = 0 := by
  exact if_neg (fun hp => hi ⟨(⟨i.2,hp⟩,i.1),rfl⟩)

theorem prime_absolute (h : Right g) (h1 : g 1 = 1) {c : ℝ} (hc : 1 < c) :
    Maass.Density.Explicit.Absolute g c := by
  have he : (fun i => term g c i 0) ∘ reorder = atom g ((c:ℂ)+(↑(0:ℝ):ℂ)*Complex.I) :=
    funext (fun i => term_eq h1 i c 0)
  unfold Maass.Density.Explicit.Absolute
  rw [← reorder_inj.summable_iff (f:=fun i => term g c i 0) (outside g c 0),he]
  exact atom_sum h (by simpa using hc)

theorem series_eq (h1 : g 1 = 1) (c y : ℝ) :
    Maass.Density.Explicit.series g c y = ∑' i : Index, atom g (c+y*Complex.I) i := by
  have hs : Function.support (fun i => term g c i y) ⊆ range reorder :=
    fun i hi => Classical.byContradiction fun hn => hi (outside g c y i hn)
  rw [Maass.Density.Explicit.series,← reorder_inj.tsum_eq (f:=fun i => term g c i y) hs]
  exact tsum_congr (fun i => term_eq h1 i c y)

#print axioms prime_absolute

end PrimeLog

end Maass.Kuz
