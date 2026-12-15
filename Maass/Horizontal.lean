import Maass.RamanujanSeries

/-!
# Horizontal Fourier transform in the Eisenstein integral

We insert the gamma integral and integrate the resulting Gaussian on the
whole real line. Absolute integrability for Re s > 1/2 is proved first.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Real Set
open scoped InnerProductSpace ComplexConjugate
namespace Maass.Kuz

def horizontal (s : ℂ) (a u : ℝ) : ℂ :=
  e (a*u) * (1 / (↑(1+u^2:ℝ):ℂ))^s

def horKernel (s : ℂ) (a : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((p.1:ℂ)^(s-1) * ↑(exp (-p.1))) * (e (a*p.2) * ↑(exp (-p.1*p.2^2)))

variable {s : ℂ} (a : ℝ)

lemma horKernel_norm {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ‖horKernel s a (t,u)‖ = t^(s.re-1) * exp (-t) * exp (-t*u^2) := by
  simp only [horKernel,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht,
    Complex.sub_re,Complex.one_re,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),e,Complex.norm_exp]
  simp

lemma horKernel_int (hs : 1/2 < s.re) :
    Integrable (horKernel s a) ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  have hm : Measurable (horKernel s a) := by unfold horKernel e; fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    apply ((integrable_exp_neg_mul_sq ht').const_mul
      (t^(s.re-1)*exp (-t))).mono' (by unfold horKernel e; fun_prop)
    exact ae_of_all _ fun u => le_of_eq (horKernel_norm a ht' u)
  · have hp : 0 < s.re - 1/2 := by linarith
    apply IntegrableOn.congr_fun ((Real.GammaIntegral_convergent hp).const_mul (√π)) _ measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    simp_rw [horKernel_norm a ht']
    rw [integral_const_mul,integral_gaussian,sqrt_div pi_pos.le,sqrt_eq_rpow t,
      ← mul_div_assoc, mul_right_comm, mul_div_right_comm, mul_div_right_comm, ← Real.rpow_sub ht']
    ring_nf

lemma horKernel_time (hs : 1/2 < s.re) (u : ℝ) :
    (∫ t in Ioi (0:ℝ), horKernel s a (t,u)) = horizontal s a u * Complex.Gamma s := by
  have he (t : ℝ) : horKernel s a (t,u) =
      e (a*u) * ((t:ℂ)^(s-1) * Complex.exp (-(↑(1+u^2:ℝ)*↑t))) := by
    unfold horKernel
    dsimp only
    rw [mul_mul_mul_comm,mul_comm _ (e _),← Complex.ofReal_mul,← Real.exp_add,
      Complex.ofReal_exp]
    push_cast
    ring_nf
  simp_rw [he]
  erw [integral_const_mul,Complex.integral_cpow_mul_exp_neg_mul_Ioi (by linarith : 0 < s.re)
    (by positivity : 0 < 1+u^2),horizontal,mul_assoc]

lemma horizontal_int (hs : 1/2 < s.re) : Integrable (horizontal s a) := by
  have h := (horKernel_int a hs).integral_prod_right
  have hn := Complex.Gamma_ne_zero_of_re_pos (show 0 < s.re by linarith)
  apply (h.div_const (Complex.Gamma s)).congr
  filter_upwards with u
  rw [horKernel_time a hs,mul_div_cancel_right₀ _ hn]



def horLaplace (s : ℂ) (a t : ℝ) :=
  Complex.exp (-(t:ℂ) - (↑π ^ 2 * ↑a ^ 2 / ↑t)) * (t:ℂ)^(s-1/2-1)

lemma horKernel_space {t : ℝ} (ht : 0 < t) :
    (∫ u, horKernel s a (t,u)) = (√π:ℂ) * horLaplace s a t := by
  unfold horKernel horLaplace
  dsimp only
  erw [integral_const_mul,gaussian_phase ht,sqrt_div pi_pos.le,Complex.ofReal_mul,
    Complex.ofReal_div,sqrt_eq_rpow t,Complex.ofReal_cpow ht.le,
    show s-1/2-1 = s-1-1/2 by ring,
    Complex.cpow_sub (s-1) (1/2) (Complex.ofReal_ne_zero.mpr ht.ne')]
  rw [sub_eq_add_neg (-(t:ℂ)),Complex.exp_add]
  push_cast
  ring

theorem horizontal_laplace (hs : 1/2 < s.re) :
    (∫ u, horizontal s a u) * Complex.Gamma s =
      (√π:ℂ) * ∫ t in Ioi (0:ℝ), horLaplace s a t := by
  erw [← integral_mul_const]
  simp_rw [← horKernel_time a hs]
  erw [integral_integral_swap (f := fun u t => horKernel s a (t,u)) (horKernel_int a hs).swap]
  erw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact horKernel_space a ht

theorem horizontal_zero (hs : 1/2 < s.re) :
    (∫ u, horizontal s 0 u) = Complex.Gammaℝ (2*s-1) / Complex.Gammaℝ (2*s) := by
  have hh := horizontal_laplace 0 hs
  have h0 : (∫ t in Ioi (0:ℝ), horLaplace s 0 t) = Complex.Gamma (s-1/2) := by
    rw [Complex.Gamma_eq_integral (by simp; linarith : 0 < (s-1/2).re)]
    simp [horLaplace,Complex.GammaIntegral]
  have h1 : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have h2 := Complex.Gamma_ne_zero_of_re_pos (show 0 < s.re by linarith)
  rw [h0,sqrt_eq_rpow,Complex.ofReal_cpow pi_pos.le] at hh
  push_cast at hh
  rw [Complex.Gammaℝ_def,Complex.Gammaℝ_def,show (2*s-1)/2 = s-1/2 by ring,
    show -(2*s-1)/2 = -(2*s)/2+1/2 by ring,Complex.cpow_add _ _ h1,show 2*s/2 = s by ring]
  have h3 : (π:ℂ)^(-(2*s)/2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h1)
  rw [mul_assoc,← hh,mul_div_mul_left _ _ h3,mul_div_cancel_right₀ _ h2]

theorem horizontal_pos (hs : 1/2 < s.re) {b : ℝ} (hb : 0 < b) :
    (∫ u, horizontal s b u) * Complex.Gamma s =
      2 * (√π:ℂ) * ((π:ℂ) * ↑b)^(s-1/2) *
        Maass.MellinK.besselK (1/2-s) (2*π*b) := by
  have he : (∫ t in Ioi (0:ℝ), horLaplace s b t) =
      ∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ) - (↑(2*π*b:ℝ):ℂ)^2 / (4*t)) *
        (t:ℂ)^(-(1/2-s)-1) := by
    apply integral_congr_ae
    filter_upwards with t
    simp only [horLaplace]
    push_cast
    ring_nf
  rw [horizontal_laplace b hs,he,Maass.MellinK.besselK,
    show (↑(2*π*b:ℝ):ℂ)/2 = (π:ℂ)*b by push_cast; ring,
    show (1:ℂ)/2-s = -(s-1/2) by ring,Complex.cpow_neg]
  have h : ((π:ℂ) * ↑b)^(s-1/2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (mul_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
      (Complex.ofReal_ne_zero.mpr hb.ne')))
  exact (show ∀ I : ℂ, (√π:ℂ)*I = 2*(√π:ℂ)*((π:ℂ)*↑b)^(s-1/2) *
    (1/2 * (((π:ℂ)*↑b)^(s-1/2))⁻¹ * I) by
      intro I
      generalize ((π:ℂ)*↑b)^(s-1/2) = z at h ⊢
      field_simp) _


def archMode (n : ℕ) (s : ℂ) (y : ℝ) :=
  if n = 0 then (y:ℂ)^(1-s) * (Complex.Gammaℝ (2*s-1) / Complex.Gammaℝ (2*s))
  else 2 * (√y:ℂ) * (n:ℂ)^(s-1/2) / Complex.Gammaℝ (2*s) *
    Maass.MellinK.besselK (1/2-s) (2*π*(n*y))

lemma sqrt_cpow {x : ℝ} (hx : 0 ≤ x) : (√x:ℂ) = (x:ℂ)^((1:ℂ)/2) := by
  rw [sqrt_eq_rpow,Complex.ofReal_cpow hx]
  push_cast
  rfl

lemma arch_prefactor {y : ℝ} (hy : 0 < y) (n : ℕ) :
    (y:ℂ)^(1-s) * (2 * (√π:ℂ) * ((π:ℂ) * ↑((n:ℝ)*y))^(s-1/2)) / Complex.Gamma s =
    2 * (√y:ℂ) * (n:ℂ)^(s-1/2) / Complex.Gammaℝ (2*s) := by
  have hy' := Complex.ofReal_ne_zero.mpr hy.ne'
  have hp := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have ha : (y:ℂ)^(1-s)*(y:ℂ)^(s-1/2) = (√y:ℂ) := by
    rw [← Complex.cpow_add _ _ hy',show 1-s+(s-1/2) = 1/2 by ring,sqrt_cpow hy.le]
  have hb : (√π:ℂ)*(π:ℂ)^(s-1/2) = (π:ℂ)^s := by
    rw [sqrt_cpow pi_pos.le,← Complex.cpow_add _ _ hp,add_sub_cancel]
  rw [Complex.mul_cpow_ofReal_nonneg pi_pos.le (by positivity),Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) hy.le,Complex.ofReal_natCast,
    Complex.Gammaℝ_def,show -(2*s)/2 = -s by ring,Complex.cpow_neg,
    show 2*s/2 = s by ring,← ha,← hb]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem archMode_eq (hs : 1/2 < s.re) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    (y:ℂ)^(1-s) * (∫ u, horizontal s (n*y) u) = archMode n s y := by
  by_cases hn : n = 0
  · simp [hn,archMode,horizontal_zero hs]
  have hn' := Nat.pos_of_ne_zero hn
  have h := horizontal_pos hs (show 0 < (n:ℝ)*y by positivity)
  rw [archMode,if_neg hn,← arch_prefactor hy n,
    (eq_div_iff (Complex.Gamma_ne_zero_of_re_pos (by linarith : 0 < s.re))).mpr h]
  ring

lemma waveK_reflect (t : ℝ) {y : ℝ} (hy : 0 < y) : waveK (-t) y = waveK t y := by
  rw [wave_integral _ hy,wave_integral _ hy,← integral_neg_eq_self
    (fun x : ℝ => sch (π*y) t x)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp [sch,add_comm]

def eisMode (n : ℕ) (s : ℂ) (y : ℝ) := ramFactor n (2*s) * archMode n s y

theorem eisMode_zero {t : ℝ} (ht : t ≠ 0) (y : ℝ) :
    eisMode 0 (1/2+↑t*Complex.I) y =
      (y:ℂ)^(1/2-↑t*Complex.I) * phaseE (-t) := by
  have he := ram_reflection (neg_ne_zero.mpr ht)
  simp only [neg_neg] at he
  rw [eisMode,archMode,if_pos rfl,show 2*(1/2+↑t*Complex.I) = eisArg t by unfold eisArg; ring,
    show 1-(1/2+↑t*Complex.I) = 1/2-↑t*Complex.I by ring,← he]
  ring

theorem eisMode_prime {p : ℕ} (hp : p.Prime) (j : ℕ) (t : ℝ) {y : ℝ} (hy : 0 < y) :
    eisMode (p^j) (1/2+↑t*Complex.I) y =
      2 * (√π:ℂ) * (conj (eisAmp t) * divisorWave p j t) *
        (√y:ℂ) * waveK t ((p^j:ℕ)*y) := by
  have hn := pow_pos hp.pos j
  have he := ram_prime_factor hp j t
  dsimp only at he
  rw [eisMode,archMode,if_neg hn.ne',show 2*(1/2+↑t*Complex.I) = eisArg t by unfold eisArg; ring,
    show 1/2+↑t*Complex.I-1/2 = ↑t*Complex.I by ring,
    show 1/2-(1/2+↑t*Complex.I) = ↑(-t)*Complex.I by push_cast; ring,← he,
    ← waveK_reflect t (by positivity : 0 < ((p^j:ℕ):ℝ)*y),waveK]
  have hπ := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr pi_pos).ne'
  rw [div_mul_eq_div_div, mul_assoc 2 (√π:ℂ), ← mul_div_assoc,
    mul_div_cancel₀ _ hπ]
  ring

#print axioms archMode_eq
#print axioms eisMode_zero
#print axioms eisMode_prime

end Maass.Kuz
