import Maass.ShiftK

/-!
# Continuous-spectrum normalization

The standard Eisenstein series, divided by √(4π), has coefficient
n^(it) σ_{-2it}(n) / (√π Λ(1+2it)) in front of √y K_{it}(2πny).
Here Λ is the completed zeta function. We derive the density and
the prime-power divisor sum required by the trace formula.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set Finset
open scoped ComplexConjugate
namespace Maass.Kuz
open Maass.Density

lemma arch_gamma_half (t : ℝ) :
    ‖Complex.Gamma (1/2+t*Complex.I)‖^2 = π / cosh (π*t) := by
  let z := (1/2:ℂ)+t*Complex.I
  have he : conj z = 1-z := by
    simp only [z,map_add,map_div₀,map_one,map_ofNat,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  have hs : Complex.sin (π*z) = ↑(cosh (π*t)) := by
    rw [show (π:ℂ)*z = π/2 + (↑π*t)*Complex.I by unfold z; ring,Complex.sin_add,
      Complex.sin_pi_div_two,Complex.cos_pi_div_two,one_mul,zero_mul,add_zero,
      Complex.cos_mul_I,Complex.ofReal_cosh,Complex.ofReal_mul]
  change ‖Complex.Gamma z‖^2 = _
  apply Complex.ofReal_injective
  rw [Complex.sq_norm,← Complex.mul_conj,← Complex.Gamma_conj,he,
    Complex.Gamma_mul_Gamma_one_sub,hs,Complex.ofReal_div]

def eisArg (t : ℝ) := (1:ℂ) + 2*t*Complex.I

lemma gammaR_eis (t : ℝ) : ‖Complex.Gammaℝ (eisArg t)‖^2 = 1 / cosh (π*t) := by
  have he : (-(eisArg t)/2).re = -(1/2:ℝ) := by simp [eisArg]; norm_num
  have hu : eisArg t/2 = (1/2:ℂ)+t*Complex.I := by unfold eisArg; ring
  rw [Complex.Gammaℝ_def,norm_mul,mul_pow,Complex.norm_cpow_eq_rpow_re_of_pos pi_pos,
    he,hu,arch_gamma_half,rpow_neg pi_pos.le,← sqrt_eq_rpow,inv_pow,sq_sqrt pi_pos.le]
  have hc := cosh_pos (π*t)
  field_simp

lemma completedZeta_norm (t : ℝ) :
    ‖completedRiemannZeta (eisArg t)‖^2 = ‖riemannZeta (eisArg t)‖^2 / cosh (π*t) := by
  have h : eisArg t ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp [eisArg] at he
  rw [riemannZeta_def_of_ne_zero h,norm_div,div_pow,gammaR_eis]
  have hc := cosh_pos (π*t)
  field_simp

def eisAmp (t : ℝ) := conj ((↑(√π)*completedRiemannZeta (eisArg t))⁻¹)

theorem eisAmp_sq (t : ℝ) : ‖eisAmp t‖^2 = density t := by
  rw [eisAmp,Complex.norm_conj,norm_inv,norm_mul,inv_pow,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt pi_pos.le,completedZeta_norm,
    ← mul_div_assoc,inv_div]
  rfl

def divisorRatio (n : ℕ) (t : ℝ) :=
  (n:ℂ)^(t*Complex.I) * ∑ d ∈ n.divisors, (d:ℂ)^((-2:ℂ)*t*Complex.I)

lemma divisorRatio_prime {p : ℕ} (hp : p.Prime) (j : ℕ) (t : ℝ) :
    divisorRatio (p^j) t = divisorWave p j t := by
  rw [divisorRatio,Nat.divisors_prime_pow hp,Finset.sum_map,Finset.mul_sum,divisorWave,
    ← sum_range_reflect (fun k : ℕ => Complex.exp (↑(((2:ℝ)*k-j)*t*log p)*Complex.I))]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ j := by simpa using hk
  have he (l : ℕ) (s : ℂ) : (↑(p^l):ℂ)^s = Complex.exp (↑(↑l*log p:ℝ)*s) := by
    have hn : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hp.pos l).ne'),
      ← Real.log_pow,Complex.ofReal_log (pow_nonneg hn.le l)]
    push_cast
    rfl
  change (↑(p^j):ℂ)^_ * (↑(p^k):ℂ)^_ = _
  rw [he,he,← Complex.exp_add,Nat.add_sub_cancel,Nat.cast_sub hk']
  congr 1
  push_cast
  ring

#print axioms eisAmp_sq
#print axioms divisorRatio_prime


lemma waveK_real (t : ℝ) {y : ℝ} (hy : 0 < y) : conj (waveK t y) = waveK t y := by
  rw [wave_integral _ hy,map_mul,map_div₀,map_one,map_ofNat]
  congr 1
  erw [← integral_conj (𝕜 := ℂ) (μ := (volume : Measure ℝ)),
    ← integral_neg_eq_self (fun x : ℝ => sch (π*y) t x)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [sch,← Complex.exp_conj,map_sub,map_add,map_neg,map_mul,Complex.conj_ofReal,
    Complex.conj_I,Complex.ofReal_neg,neg_neg]
  ring_nf

lemma mode_orthogonal (n : ℕ) (k : ℤ) :
    (∫ x in Ioc (0:ℝ) 1, e (n*x) * conj (e (k*x))) = if k = (n:ℤ) then 1 else 0 := by
  let z := ((n:ℤ)-k:ℤ)
  have h (x : ℝ) : e (n*x) * conj (e (k*x)) =
      Complex.exp ((↑z * (2*π*Complex.I))*x) := by
    rw [e,e,← Complex.exp_conj,← Complex.exp_add]
    simp only [z,map_mul,Complex.conj_ofReal,map_ofNat,Complex.conj_I]
    push_cast
    congr 1
    ring
  simp_rw [h]
  split_ifs with hk
  · simp [z,hk,Real.volume_real_Ioc]
  have hz : z ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  have hn : (z:ℂ)*(2*π*Complex.I) ≠ 0 := mul_ne_zero (by exact_mod_cast hz)
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero)
  erw [← intervalIntegral.integral_of_le zero_le_one,integral_exp_mul_complex hn]
  simp [Complex.exp_int_mul_two_pi_mul_I]

/-- An absolutely convergent Fourier expansion at one height. The mode
at zero can include both constant terms of an Eisenstein series. -/
def Wave.expands (W : Wave) (y : ℝ) (c : ℤ → ℂ) : Prop :=
  Summable (fun k => ‖c k‖) ∧ ∀ x : ℝ, W (y,x) = ∑' k : ℤ, c k * e (k*x)

theorem Wave.expands.coeff {W : Wave} {y : ℝ} {c : ℤ → ℂ}
    (hc : W.expands y c) (n : ℕ) : W.coeff n y = conj (c n) := by
  let P := fun (k : ℤ) (x : ℝ) => conj (c k) * (e (n*x) * conj (e (k*x)))
  have h (x : ℝ) : e (n*x) * conj (W (y,x)) = ∑' k, P k x := by
    rw [hc.2,Complex.conj_tsum,← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [map_mul,mul_left_comm]
  have hi (k : ℤ) : IntegrableOn (P k) (Ioc 0 1) :=
    (show Continuous (P k) by unfold P e; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hs : Summable (fun k : ℤ => ∫ x in Ioc (0:ℝ) 1, ‖P k x‖) := by
    have he (u : ℝ) : ‖e u‖ = 1 := by simp [e,Complex.norm_exp]
    simpa only [P,norm_mul,he,Complex.norm_conj,mul_one,setIntegral_const,
      Real.volume_real_Ioc,sub_zero,zero_le_one,max_eq_left,one_smul] using hc.1
  have hh (k : ℤ) : (∫ x in Ioc (0:ℝ) 1, P k x) =
      if k = (n:ℤ) then conj (c k) else 0 := by
    unfold P
    erw [integral_const_mul,mode_orthogonal]
    simp
  unfold Wave.coeff
  simp_rw [h]
  erw [← integral_tsum_of_summable_integral_norm hi hs]
  simp_rw [hh]
  exact tsum_ite_eq _ _


lemma divisorRatio_le {n : ℕ} (hn : 0 < n) (t : ℝ) : ‖divisorRatio n t‖ ≤ n := by
  have h (m : ℕ) (hm : 0 < m) (s : ℂ) (hs : s.re = 0) : ‖(m:ℂ)^s‖ = 1 := by
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),hs,rpow_zero]
  rw [divisorRatio,norm_mul,h n hn _ (by simp),one_mul]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ n.divisors, (1:ℝ) := Finset.sum_le_sum fun m hm =>
      (h m (Nat.pos_of_mem_divisors hm) _ (by simp)).le
    _ ≤ n := by simpa using (show (n.divisors.card:ℝ) ≤ n by
                   exact_mod_cast Nat.card_divisors_le_self n)

lemma waveK_mode_le (t : ℝ) {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y) :
    ‖waveK t (n*y)‖ ≤ exp (-(π*y))^n * ‖waveK 0 (y/2)‖ := by
  have hi (p : ℝ) (hp : 0 < p) (v : ℝ) (hv : 0 ≤ v) : Integrable
      (sch p v ∘ Complex.ofReal) := by
    have hh := sch_integrable hp hv (b := 0) (y := 0) (by positivity) (by simp)
    unfold line at hh
    simpa [Function.comp_def] using hh
  rw [wave_integral _ (by positivity),sch_abs,wave_integral _ (by positivity),
    norm_mul,norm_mul,mul_left_comm (exp _ ^ _),← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  rw [← sch_pos_integral,← integral_const_mul]
  have hm := hi (π*(y/2)) (by positivity) 0 le_rfl
  have h0 : Integrable (fun x : ℝ => exp (-(π*(y/2))*(exp x + exp (-x)))) := by
    have hu (x : ℝ) : ‖sch (π*(y/2)) 0 x‖ = exp (-(π*(y/2))*(exp x + exp (-x))) := by
      simpa [line] using sch_norm (π*(y/2)) 0 x 0
    simp_rw [← hu]
    exact hm.norm
  refine integral_mono (hi _ (by positivity) _ (abs_nonneg t)).norm (h0.const_mul _) fun x => ?_
  have hu : ‖sch (π*(n*y)) |t| x‖ = exp (-(π*(n*y))*(exp x+exp (-x))) := by
    simpa [line] using sch_norm (π*(n*y)) |t| x 0
  simp only [hu,← Real.exp_add,Real.exp_le_exp]
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : 2 ≤ exp x + exp (-x) := by linarith [cosh_eq x,one_le_cosh x]
  have h3 : π*y ≤ π*y*n := le_mul_of_one_le_right (by positivity) h1
  linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ π*y*n-π*y/2 by linarith [pi_pos,mul_pos pi_pos hy])]


/-- Polynomially bounded coefficients suffice at every positive height.
The constant term may be arbitrary. -/
def fourierMode (t y : ℝ) (C : ℂ) (a : ℤ → ℂ) (k : ℤ) : ℂ :=
  if k = 0 then C else a k * (√y:ℂ) * waveK t (k.natAbs*y)

theorem fourierMode_summable (t : ℝ) {y : ℝ} (hy : 0 < y) (C : ℂ)
    {a : ℤ → ℂ} {A : ℝ} {d : ℕ}
    (ha : ∀ k : ℤ, k ≠ 0 → ‖a k‖ ≤ A * (k.natAbs:ℝ)^d) :
    Summable (fun k => ‖fourierMode t y C a k‖) := by
  let r := exp (-(π*y))
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff]
    exact neg_lt_zero.mpr (by positivity)
  let g (n : ℕ) := (n:ℝ)^d * r^n
  have hs : Summable g := summable_pow_mul_geometric_of_norm_lt_one d hr
  have hi : Summable (fun k : ℤ => g k.natAbs) :=
    summable_int_iff_summable_nat_and_neg.mpr (by simpa using And.intro hs hs)
  apply Summable.of_norm_bounded_eventually (hi.mul_right (A * √y * ‖waveK 0 (y/2)‖))
  filter_upwards [show ∀ᶠ k : ℤ in cofinite, k ≠ 0 from
    (Set.finite_singleton (0:ℤ)).compl_mem_cofinite] with k hk
  have hn : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  simp only [norm_norm,fourierMode,if_neg hk,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (ha k hk) (sqrt_nonneg _))
    (waveK_mode_le t hn hy) (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (ha k hk))
      (sqrt_nonneg _))).trans_eq (by unfold g r; ring)

def eisTerm (t : ℝ) (k : ℤ) := conj (eisAmp t) * divisorRatio k.natAbs t

def Wave.EisensteinExpansion (W : Wave) (t : ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → ∃ C : ℂ, ∀ x : ℝ,
    W (y,x) = ∑' k : ℤ, fourierMode t y C (eisTerm t) k * e (k*x)

theorem Wave.EisensteinExpansion.coeff {W : Wave} {t : ℝ} (h : W.EisensteinExpansion t)
    {p : ℕ} (hp : p.Prime) (j : ℕ) {y : ℝ} (hy : 0 < y) :
    W.coeff (p^j) y = eisAmp t * divisorWave p j t * (√y:ℂ) * waveK t ((p^j:ℕ)*y) := by
  obtain ⟨C,hc⟩ := h y hy
  have hb (k : ℤ) (hk : k ≠ 0) : ‖eisTerm t k‖ ≤ ‖eisAmp t‖ * (k.natAbs:ℝ)^1 := by
    rw [eisTerm,norm_mul,Complex.norm_conj,pow_one]
    exact mul_le_mul_of_nonneg_left (divisorRatio_le (Int.natAbs_pos.mpr hk) t) (norm_nonneg _)
  have he : W.expands y (fourierMode t y C (eisTerm t)) :=
    ⟨fourierMode_summable _ hy _ hb,hc⟩
  have hn := pow_pos hp.pos j
  rw [he.coeff,fourierMode,if_neg (by exact_mod_cast hn.ne'),Int.natAbs_natCast,
    eisTerm,Int.natAbs_natCast,divisorRatio_prime hp,divisorWave_eq,divisorCos,map_mul,map_mul,map_mul,
    Complex.conj_ofReal,Complex.conj_ofReal,starRingEnd_self_apply,waveK_real t (by positivity)]

#print axioms Wave.EisensteinExpansion.coeff


/-- Only the positive modes are prescribed. Both signs of the frequency
must satisfy a polynomial bound, which may depend on the cusp form. -/
def Wave.CuspExpansion (W : Wave) (s : Spectrum) (u : ℕ) : Prop :=
  ∃ (a : ℤ → ℂ) (A : ℝ) (d : ℕ),
    (∀ k : ℤ, k ≠ 0 → ‖a k‖ ≤ A * (k.natAbs:ℝ)^d) ∧
    (∀ n : ℕ, 0 < n → a n = s.first u * conj (Maass.Kuz.eig s u n)) ∧
    ∀ y : ℝ, 0 < y → ∀ x : ℝ,
      W (y,x) = ∑' k : ℤ, fourierMode (s.t u) y 0 a k * e (k*x)

theorem Wave.CuspExpansion.coeff {W : Wave} {s : Spectrum} {u : ℕ}
    (h : W.CuspExpansion s u) {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y) :
    W.coeff n y = conj (s.first u) * Maass.Kuz.eig s u n * (√y:ℂ) * waveK (s.t u) (n*y) := by
  obtain ⟨a,A,d,hb,ha,hf⟩ := h
  have he : W.expands y (fourierMode (s.t u) y 0 a) :=
    ⟨fourierMode_summable _ hy _ hb,hf y hy⟩
  rw [he.coeff,fourierMode,if_neg (by exact_mod_cast hn.ne'),Int.natAbs_natCast,
    ha n hn,map_mul,map_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,
    waveK_real _ (by positivity)]

#print axioms Wave.CuspExpansion.coeff

end Maass.Kuz
