import Maass.PrimeLogSeries

/-!
# The logarithmic derivative of the ordinary Maass L-series

Differentiate the inverse Euler factors on an open half-plane strictly
inside absolute convergence, then identify the sum of their logarithmic
derivatives using the local Hecke recurrence.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology Maass.MellinK
namespace Maass.Kuz
namespace PrimeLog

variable {g : ℕ → ℂ} {z : ℂ}

def localFactor (g : ℕ → ℂ) (p : Nat.Primes) (z : ℂ) := 1 + factorTail g z p.val

lemma local_ne (he : HeckeLaw g) (h1 : g 1 = 1) (ha : Absolute g z) (p : Nat.Primes) :
    localFactor g p z ≠ 0 :=
  right_ne_zero_of_mul ((he.local_product h1 ha p.property).trans_ne one_ne_zero)

lemma logmul (g : ℕ → ℂ) (z : ℂ) {n : ℕ} (hn : 0 < n) :
    LSeries.term (LSeries.logMul g) z n = (log n:ℝ) * LSeries.term g z n := by
  rw [LSeries.term_of_ne_zero hn.ne',LSeries.term_of_ne_zero hn.ne',LSeries.logMul,
    Complex.ofReal_log (by positivity),Complex.ofReal_natCast,mul_div_assoc]

lemma local_deriv (g : ℕ → ℂ) (p : Nat.Primes) (z : ℂ) :
    HasDerivAt (localFactor g p) ((log p.val:ℝ) * (LSeries.term g z p.val -
      2 * LSeries.term 1 z (p.val^2))) z := by
  have h := ((LSeries.hasDerivAt_term 1 (p.val^2) z).sub
    (LSeries.hasDerivAt_term g p.val z)).const_add 1
  rw [logmul _ _ (pow_pos p.property.pos 2),logmul _ _ p.property.pos,
    Nat.cast_pow,Real.log_pow] at h
  convert h using 1
  push_cast
  ring

lemma atom_local_sum (h : Right g) (h1 : g 1 = 1) (he : HeckeLaw g)
    (hz : 1 < z.re) (p : Nat.Primes) :
    (∑' k : ℕ, atom g z (p,k)) = logDeriv (localFactor g p) z := by
  let u (k : ℕ) := LSeries.term g z (p.val^k)
  have hu : Summable u := (abs_summable (h z hz)).comp_injective
    (Nat.pow_right_injective p.property.two_le)
  have ht := hu.tsum_eq_zero_add
  rw [show u 0 = 1 by simp [u,h1]] at ht
  have hc := (correction_sum h hz).prod_factor p
  have hs : (∑' k : ℕ, atom g z (p,k)) =
      (log p.val:ℝ) * (∑' k, u (k+1)) -
        (log p.val:ℝ) * LSeries.term 1 z (p.val^2) * ∑' k, u k := by
    unfold atom
    rw [((leading_sum h hz).prod_factor p).tsum_sub hc,hc.tsum_eq_zero_add]
    simp only [correction,zero_add,shifted,leading,tsum_mul_left]
    rfl
  have hi : (∑' k, u k) * localFactor g p z = 1 := he.local_product h1 (h z hz) p.property
  rw [hs,logDeriv_apply,(local_deriv g p z).deriv,div_eq_mul_inv,
    ← eq_inv_of_mul_eq_one_left hi]
  unfold localFactor factorTail at hi
  linear_combination -(log p.val:ℝ) * ht + (log p.val:ℝ) * hi




lemma uniform_factors (h : Right g) {r : ℝ} (hr : 1 < r) :
    MultipliableLocallyUniformlyOn (localFactor g) {s : ℂ | r < s.re} := by
  have hi : Function.Injective (fun p : Nat.Primes => p.val) := Subtype.val_injective
  have hn := (abs_summable (h (r:ℂ) (by simpa using hr))).norm.comp_injective hi
  have hm := (abs_summable (right_one (r:ℂ) (by simpa using hr))).norm.comp_injective
    ((Nat.pow_left_injective (by decide : 2 ≠ 0)).comp hi)
  apply Summable.multipliableLocallyUniformlyOn_one_add (f:=fun p z => factorTail g z p.val)
    (isOpen_lt continuous_const Complex.continuous_re) (hm.add hn)
  · filter_upwards with p z hz
    have hz' : (r:ℂ).re ≤ z.re := le_of_lt hz
    exact (norm_sub_le _ _).trans (add_le_add (LSeries.norm_term_le_of_re_le_re 1 hz' _)
      (LSeries.norm_term_le_of_re_le_re g hz' _))
  · intro p
    exact ((continuous_iff_continuousAt.mpr fun z =>
      (LSeries.hasDerivAt_term 1 (p.val^2) z).continuousAt).sub
      (continuous_iff_continuousAt.mpr fun z =>
        (LSeries.hasDerivAt_term g p.val z).continuousAt)).continuousOn

def inverseSeries (g : ℕ → ℂ) (z : ℂ) := ∏' p : Nat.Primes, localFactor g p z

lemma inverse_logDeriv (h : Right g) (h1 : g 1 = 1) (he : HeckeLaw g)
    (hz : 1 < z.re) :
    logDeriv (inverseSeries g) z = ∑' i : Index, atom g z i := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have hs : IsOpen {s : ℂ | r < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hv : ∀ p, DifferentiableOn ℂ (localFactor g p) {s : ℂ | r < s.re} :=
    fun p w _ => (local_deriv g p w).differentiableAt.differentiableWithinAt
  have hn : inverseSeries g z ≠ 0 :=
    right_ne_zero_of_mul ((he.euler_inverse h1 (h z hz) hz).trans_ne one_ne_zero)
  have hu := (atom_sum h hz).prod.congr (atom_local_sum h h1 he hz)
  rw [(atom_sum h hz).tsum_prod]
  exact (logDeriv_tprod_eq_tsum hs hr' (local_ne he h1 (h z hz)) hv hu
    (uniform_factors h hr) hn).trans (tsum_congr (fun p => (atom_local_sum h h1 he hz p).symm))



theorem ordinary_logDeriv (h : Right g) (h1 : g 1 = 1) (he : HeckeLaw g)
    (hz : 1 < z.re) :
    logDeriv (dirichlet g) z = -(∑' i : Index, atom g z i) := by
  have hu : ∀ᶠ w : ℂ in 𝓝 z, 1 < w.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz)
  have hL : dirichlet g =ᶠ[𝓝 z] LSeries g :=
    hu.mono fun w hw => abs_eq_series (h w hw)
  have hd : DifferentiableAt ℂ (dirichlet g) z :=
    (LSeries_hasDerivAt (h.abscissa hz)).differentiableAt.congr_of_eventuallyEq hL
  have hi : (fun w => dirichlet g w * inverseSeries g w) =ᶠ[𝓝 z] (fun _ => 1) :=
    hu.mono fun w hw => he.euler_inverse h1 (h w hw) hw
  have heq : dirichlet g z * inverseSeries g z = 1 := hi.eq_of_nhds
  have hn := left_ne_zero_of_mul (heq.trans_ne one_ne_zero)
  have hn' := right_ne_zero_of_mul (heq.trans_ne one_ne_zero)
  have hv : DifferentiableAt ℂ (inverseSeries g) z := by
    apply (hd.inv hn).congr_of_eventuallyEq
    filter_upwards [hi] with w hw
    exact eq_inv_of_mul_eq_one_right hw
  have hl : logDeriv (fun w => dirichlet g w * inverseSeries g w) z = 0 := by
    rw [logDeriv_apply,hi.deriv_eq,deriv_const,zero_div]
  rw [logDeriv_mul z hn hn' hd hv,inverse_logDeriv h h1 he hz] at hl
  exact eq_neg_of_add_eq_zero_left hl

theorem euler (h : Right g) (h1 : g 1 = 1) (he : HeckeLaw g)
    {c : ℝ} (hc : 1 < c) (y : ℝ) :
    logDeriv (dirichlet g) (c+y*Complex.I) = -Maass.Density.Explicit.series g c y := by
  rw [series_eq h1,ordinary_logDeriv h h1 he (by simpa using hc)]

#print axioms inverse_logDeriv
#print axioms euler

end PrimeLog

end Maass.Kuz
