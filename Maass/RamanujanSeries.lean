import Maass.RamanujanModes

/-!
# Ramanujan sums and their Dirichlet series

Grouping a complete exponential sum by the gcd of the numerator with
the modulus yields a divisor identity, including the zero frequency.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Maass.Kuz

/-- Extend the Ramanujan sum by zero at modulus zero. -/
def ram (n c : ℕ) : ℂ :=
  if h : c = 0 then 0 else
    letI : NeZero c := ⟨h⟩
    ramSum n c

variable (n : ℕ) {c : ℕ}

@[simp] lemma ram_zero : ram n 0 = 0 := by simp [ram]

lemma ram_pos [NeZero c] : ram n c = ramSum n c := by simp [ram,NeZero.ne c]

def phaseAt (c a : ℕ) := e (-(n:ℝ) * ((a:ℝ)/c))

lemma to_units [NeZero c] :
    ram n c = ∑ a ∈ range c with c.gcd a = 1, phaseAt n c a := by
  rw [ram_pos,ramSum]
  refine sum_bij (fun u _ => u.val.val) (fun u _ => ?_) (fun u _ v _ h => ?_)
    (fun a ha => ?_) fun u _ => rfl
  · exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),(ZMod.val_coe_unit_coprime u).symm⟩
  · exact Units.ext (ZMod.val_injective _ h)
  · obtain ⟨ha,hg⟩ := mem_filter.mp ha
    refine ⟨ZMod.unitOfCoprime a (show c.Coprime a from hg).symm,mem_univ _,?_⟩
    exact ZMod.val_natCast_of_lt (mem_range.mp ha)

lemma ram_fiber [NeZero c] {d : ℕ} (hd : d ∣ c) :
    ram n (c/d) = ∑ a ∈ range c with c.gcd a = d, phaseAt n c a := by
  have hc := NeZero.ne c
  have hd' := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hc)
  obtain ⟨b,rfl⟩ := hd
  have hb := right_ne_zero_of_mul hc
  haveI : NeZero b := ⟨hb⟩
  rw [Nat.mul_div_cancel_left b hd',to_units]
  refine sum_bij (fun a _ => d*a) (fun a ha => ?_) (fun a _ a' _ h =>
    mul_left_cancel₀ hd'.ne' h) (fun a ha => ?_) fun a _ => ?_
  · obtain ⟨ha,hg⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp ha) hd'),
      by rw [Nat.gcd_mul_left,hg,mul_one]⟩
  · obtain ⟨ha,hg⟩ := mem_filter.mp ha
    have hd : d ∣ a := hg ▸ Nat.gcd_dvd_right (d*b) a
    obtain ⟨q,rfl⟩ := hd
    refine ⟨q,mem_filter.mpr ⟨mem_range.mpr ((mul_lt_mul_iff_right₀ hd').mp
      (mem_range.mp ha)),?_⟩,rfl⟩
    rw [Nat.gcd_mul_left] at hg
    exact mul_left_cancel₀ hd'.ne' (hg.trans (mul_one d).symm)
  · unfold phaseAt
    rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (by positivity : (d:ℝ) ≠ 0)]

lemma complete_phase [NeZero c] :
    ∑ a ∈ range c, phaseAt n c a = if c ∣ n then (c:ℂ) else 0 := by
  have he := Maass.Kloosterman.orthogonal (-(n:ZMod c))
  simp only [neg_eq_zero,ZMod.natCast_eq_zero_iff] at he
  rw [← he]
  symm
  refine sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr (ZMod.val_lt a))
    (fun a _ b _ h => ZMod.val_injective _ h)
    (fun a ha => ⟨(a:ZMod c),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp ha)⟩) ?_
  intro a _
  have h : -(n:ZMod c)*a = ((-(n:ℤ)*a.val:ℤ):ZMod c) := by simp
  rw [h,ZMod.stdAddChar_coe,phaseAt,e]
  push_cast
  ring_nf

theorem ram_divisors (c : ℕ) :
    ∑ d ∈ c.divisors, ram n d = if c ∣ n then (c:ℂ) else 0 := by
  rcases c.eq_zero_or_pos with rfl|hc
  · simp
  haveI : NeZero c := ⟨hc.ne'⟩
  rw [← Nat.sum_div_divisors c (ram n),← complete_phase]
  have hd (i : ℕ) (_ : i ∈ range c) : c.gcd i ∈ c.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left c i,hc.ne'⟩
  rw [← sum_fiberwise_of_maps_to hd (phaseAt n c)]
  exact sum_congr rfl fun d h => ram_fiber n (Nat.dvd_of_mem_divisors h)

#print axioms ram_divisors



def multipleWeight (c : ℕ) : ℂ := if c ∣ n then c else 0

theorem ram_convolution : LSeries.convolution (ram n) 1 = multipleWeight n := by
  funext k
  rw [LSeries.convolution_def]
  simp only [Pi.one_apply,mul_one]
  rw [Nat.sum_divisorsAntidiagonal (fun d _ => ram n d)]
  exact ram_divisors n k

theorem ram_moebius (hc : 0 < c) :
    ram n c = ∑ d ∈ c.divisors, Maass.Dirichlet.mu (c/d) * multipleWeight n d := by
  have he := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := ram n) (g := multipleWeight n) |>.mp (fun k _ => ram_divisors n k) c hc
  rw [← Nat.sum_divisorsAntidiagonal' (fun a b =>
    Maass.Dirichlet.mu a * multipleWeight n b)]
  exact he.symm

theorem norm_ram (hn : 0 < n) (c : ℕ) :
    ‖ram n c‖ ≤ ∑ d ∈ n.divisors, (d:ℝ) := by
  rcases c.eq_zero_or_pos with rfl|hc
  · rw [ram_zero,norm_zero]
    exact sum_nonneg fun _ _ => by positivity
  rw [ram_moebius n hc]
  apply (norm_sum_le _ _).trans
  have he (d : ℕ) (_ : d ∈ c.divisors) :
      ‖Maass.Dirichlet.mu (c/d) * multipleWeight n d‖ ≤
        if d ∣ n then (d:ℝ) else 0 := by
    unfold multipleWeight
    split_ifs
    · rw [norm_mul,Complex.norm_natCast]
      exact mul_le_of_le_one_left (by positivity) (Maass.Dirichlet.mu_bound _)
    · simp
  apply (sum_le_sum he).trans
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg
    (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn.ne'⟩)
    (fun _ _ _ => by positivity)

theorem ram_summable {s : ℂ} (hn : 0 < n) (hs : 1 < s.re) : LSeriesSummable (ram n) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun c _ => norm_ram n hn c) hs

lemma multiple_series {s : ℂ} (hn : 0 < n) :
    LSeries (multipleWeight n) s = ∑ d ∈ n.divisors, (d:ℂ)^(1-s) := by
  unfold LSeries
  rw [tsum_eq_sum (s := n.divisors) (fun k hk => ?_)]
  · refine sum_congr rfl fun d hd => ?_
    have hp := Nat.pos_of_mem_divisors hd
    have h0 : (d:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [LSeries.term_of_ne_zero hp.ne',multipleWeight,if_pos (Nat.dvd_of_mem_divisors hd),
      Complex.cpow_sub _ _ h0,Complex.cpow_one]
  · by_cases h : k = 0
    · exact h ▸ LSeries.term_zero _ _
    rw [LSeries.term_of_ne_zero h,multipleWeight,if_neg (fun hd =>
      hk (Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩)),zero_div]

theorem ram_series {s : ℂ} (hn : 0 < n) (hs : 1 < s.re) :
    LSeries (ram n) s = (∑ d ∈ n.divisors, (d:ℂ)^(1-s)) / riemannZeta s := by
  rw [eq_div_iff (riemannZeta_ne_zero_of_one_le_re hs.le),
    ← LSeries_one_eq_riemannZeta hs,← LSeries_convolution' (ram_summable n hn hs)
      (LSeriesSummable_one_iff.mpr hs),ram_convolution,multiple_series n hn]

#print axioms ram_series


lemma shift_term {s : ℂ} (d : ℕ) :
    LSeries.term (multipleWeight 0) s d = LSeries.term 1 (s-1) d := by
  by_cases h : d = 0
  · subst d
    simp
  have h0 : (d:ℂ) ≠ 0 := by exact_mod_cast h
  rw [LSeries.term_of_ne_zero h,LSeries.term_of_ne_zero h,multipleWeight,
    if_pos (dvd_zero d),Complex.cpow_sub _ _ h0,Complex.cpow_one,Pi.one_apply,one_div,
    inv_div]

theorem ram_zero_summable {s : ℂ} (hs : 2 < s.re) : LSeriesSummable (ram 0) s := by
  have hs' : 1 < (s-1).re := by simp; linarith
  have ht : Summable (LSeries.term 1 (s-1)) := LSeriesSummable_one_iff.mpr hs'
  refine Summable.of_norm_bounded ht.norm fun d => ?_
  rw [← shift_term,LSeries.norm_term_eq,LSeries.norm_term_eq]
  by_cases h : d = 0
  · simp [h]
  haveI : NeZero d := ⟨h⟩
  rw [if_neg h,if_neg h,ram_pos,ramSum_zero,multipleWeight,if_pos (dvd_zero d),
    Complex.norm_natCast,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.totient_le d) (by positivity)

theorem ram_zero_series {s : ℂ} (hs : 2 < s.re) :
    LSeries (ram 0) s = riemannZeta (s-1) / riemannZeta s := by
  have h : 1 < s.re := by linarith
  have hs' : 1 < (s-1).re := by simp; linarith
  rw [eq_div_iff (riemannZeta_ne_zero_of_one_le_re h.le),
    ← LSeries_one_eq_riemannZeta h,← LSeries_convolution' (ram_zero_summable hs)
      (LSeriesSummable_one_iff.mpr h),ram_convolution,← LSeries_one_eq_riemannZeta hs']
  exact tsum_congr shift_term

/-- The normalized meromorphic factors. Here w = 2s for the standard
Eisenstein parameter s. The formula for positive n extends to Re w = 1
away from the pole of zeta at 1. -/
def ramFactor (n : ℕ) (w : ℂ) : ℂ :=
  if n = 0 then riemannZeta (w-1) / riemannZeta w else
    (∑ d ∈ n.divisors, (d:ℂ)^(1-w)) / riemannZeta w

theorem ramFactor_eq {w : ℂ} (hw : 2 < w.re) :
    LSeriesSummable (ram n) w ∧ LSeries (ram n) w = ramFactor n w := by
  rcases n.eq_zero_or_pos with rfl|hn
  · exact ⟨ram_zero_summable hw,ram_zero_series hw⟩
  have h : 1 < w.re := by linarith
  rw [ramFactor,if_neg hn.ne']
  exact ⟨ram_summable n hn h,ram_series n hn h⟩

#print axioms ramFactor_eq


/-- After including the gamma factor from the horizontal integral, the
constant term gives exactly the reflected phase. -/
theorem ram_reflection {t : ℝ} (ht : t ≠ 0) :
    let w := eisArg (-t)
    Complex.Gammaℝ (w-1) / Complex.Gammaℝ w * ramFactor 0 w = phaseE t := by
  let w := eisArg (-t)
  have hw : 0 < w.re := by simp [w,eisArg]
  have hn : w-1 ≠ 0 := sub_ne_zero.mpr (eisArg_ne_one (neg_ne_zero.mpr ht))
  have hg : Complex.Gammaℝ (w-1) ≠ 0 := by
    intro h
    obtain ⟨k,hk⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    have hi := congrArg Complex.im hk
    simp [w,eisArg,ht] at hi
  have hd := Complex.Gammaℝ_ne_zero_of_re_pos hw
  have hc : completedRiemannZeta (w-1) = completedRiemannZeta (eisArg t) := by
    rw [show w-1 = 1-eisArg t by unfold w eisArg; push_cast; ring,
      completedRiemannZeta_one_sub]
  dsimp only
  rw [phaseE_eq ht,ramFactor,if_pos rfl,riemannZeta_def_of_ne_zero hn,
    riemannZeta_def_of_ne_zero (eisArg_ne_zero (-t)),hc]
  change Complex.Gammaℝ (w-1) / Complex.Gammaℝ w *
    (completedRiemannZeta (eisArg t) / Complex.Gammaℝ (w-1) /
    (completedRiemannZeta w / Complex.Gammaℝ w)) = _
  rw [div_div_div_comm,mul_div_cancel₀ _ (div_ne_zero hg hd)]

/-- At a prime power the normalized factor is the one used in the mixed
pairings, before conjugation. -/
theorem ram_prime_factor {p : ℕ} (hp : p.Prime) (j : ℕ) (t : ℝ) :
    let w := eisArg t
    (↑(p^j:ℕ):ℂ)^(↑t*Complex.I) * ramFactor (p^j) w / (↑(√π)*Complex.Gammaℝ w) =
      conj (eisAmp t) * divisorWave p j t := by
  dsimp only
  rw [ramFactor,if_neg (pow_pos hp.pos j).ne',
    show 1-eisArg t = -2*t*Complex.I by unfold eisArg; ring,
    ← divisorRatio_prime hp j,divisorRatio,eisAmp,starRingEnd_self_apply,
    riemannZeta_def_of_ne_zero (eisArg_ne_zero _)]
  have hd := Complex.Gammaℝ_ne_zero_of_re_pos (s := eisArg t) (by simp [eisArg])
  rw [div_div_eq_mul_div]
  field_simp

#print axioms ram_reflection
#print axioms ram_prime_factor

end Maass.Kuz
