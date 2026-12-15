import Maass.BesselDerivatives

/-!
# Identifying the decaying solution with the K-Bessel integral

Integration by parts in the Schläfli variable gives the modified Bessel
equation. The same integral and the Mellin transform ensure decay and
nonvanishing as a function.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate
namespace Maass.Kuz
namespace Schlafli

def primitive (t u x : ℝ) := (-(s u x:ℂ) + t*Complex.I) * H t u x
def potential (t u : ℝ) := (2*π*exp u)^2 + -(t^2)

lemma dx_r (u x : ℝ) : HasDerivAt (r u) (s u x) x := by
  have h := (hasDerivAt_exp x).add ((hasDerivAt_id' x).neg.exp)
  simpa [r,s,sub_eq_add_neg] using h.const_mul (π*exp u)

lemma dx_s (u x : ℝ) : HasDerivAt (s u) (r u x) x := by
  have h := (hasDerivAt_exp x).sub ((hasDerivAt_id' x).neg.exp)
  simpa [r,s] using h.const_mul (π*exp u)

lemma dx_H (t u x : ℝ) :
    HasDerivAt (H t u) ((-(s u x:ℂ) - t*Complex.I)*H t u x) x := by
  have h := ((dx_r u x).ofReal_comp.neg.sub
    ((hasDerivAt_id' x).ofReal_comp.const_mul ((t:ℂ)*Complex.I))).cexp
  unfold H
  simpa only [Pi.neg_apply,Pi.sub_apply,Complex.ofReal_one,mul_one,mul_comm] using h

lemma squares (u x : ℝ) : (r u x:ℂ)^2 - (s u x:ℂ)^2 = (2*(π:ℂ)*exp u)^2 := by
  have he : (r u x)^2 - (s u x)^2 = (2*π*exp u)^2 := by
    rw [r,s,exp_neg]
    field_simp
    ring
  exact_mod_cast he

lemma dx_primitive (t u x : ℝ) :
    HasDerivAt (primitive t u) (V t u x - (potential t u:ℂ)*H t u x) x := by
  have h := (((dx_s u x).ofReal_comp.neg.add_const ((t:ℂ)*Complex.I))).mul (dx_H t u x)
  convert h using 1
  simp only [Pi.neg_apply,V,potential]
  simp only [Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  linear_combination H t u x * squares u x + (t:ℂ)^2 * H t u x * Complex.I_sq

lemma primitive_le (t u x : ℝ) :
    ‖primitive t u x‖ ≤ (10+‖t‖) * ‖sch (π*exp (u-1)/2) t x‖ := by
  have hs : ‖(s u x:ℂ)‖ ≤ r u x := by
    rw [Complex.norm_real,Real.norm_eq_abs,s,r,abs_mul,abs_of_pos (by positivity : 0 < π*exp u)]
    gcongr
    exact abs_sub_le_iff.mpr ⟨by linarith [exp_pos (-x)],by linarith [exp_pos x]⟩
  have hm := (major t u u x (by linarith)).1
  rw [U,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (r_pos _ _).le] at hm
  have hh : ‖H t u x‖ ≤ ‖sch (π*exp (u-1)/2) t x‖ := by
    rw [H_norm,sch_real_line,Complex.norm_exp,neg_mul,Complex.sub_re,Complex.ofReal_re]
    have he : ((t:ℂ)*Complex.I*x).re = 0 := by simp
    rw [he,sub_zero,r]
    gcongr
    exact (half_le_self (by positivity : 0 ≤ π*exp (u-1))).trans (by gcongr; linarith)
  rw [primitive,norm_mul,add_mul]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans
  rw [norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real t,add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans hm)
    (mul_le_mul_of_nonneg_left hh (norm_nonneg _))



lemma primitive_limit (t u : ℝ) (l : Filter ℝ)
    (hl : Tendsto (fun x => exp x + exp (-x)) l atTop) :
    Tendsto (primitive t u) l (𝓝 0) := by
  have hs := (sch_limit (show 0 < π*exp (u-1)/2 by positivity) t l hl).norm
  exact squeeze_zero_norm (primitive_le t u) (by simpa using hs.const_mul (10+‖t‖))

theorem differential_integral (t u : ℝ) :
    (∫ x, V t u x) = (potential t u:ℂ) * ∫ x, H t u x := by
  have hb := primitive_limit t u atBot (tendsto_exp_atBot.add_atTop
    (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))
  have ht := primitive_limit t u atTop (tendsto_exp_atTop.atTop_add
    (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot))
  have hi := (integral_second t u).1
  have hj := (H_int t u).const_mul (potential t u:ℂ)
  have he := integral_of_hasDerivAt_of_tendsto (dx_primitive t u) (hi.sub hj) hb ht
  erw [integral_sub hi hj,integral_const_mul,sub_zero] at he
  exact sub_eq_zero.mp he

def K (t u : ℝ) := waveK t (exp u)

theorem K_limit (t : ℝ) : Tendsto (K t) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=‖waveK 0 (1/2)‖)).div_atTop Real.tendsto_exp_atTop
  refine squeeze_zero_norm' ?_ h
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop 1)] with u hu
  rw [le_div_iff₀ (exp_pos u)]
  simpa [K] using Axis.wave_power t zero_lt_one hu 1

theorem K_ode (t : ℝ) : Gap.Decaying (K t) (2*π) (-(t^2)) := by
  have he : K t = fun u => (1:ℂ)/2 * ∫ x, H t u x := by
    funext u
    rw [K,wave_integral t (exp_pos _)]
    simp only [H_eq]
  have hd (u : ℝ) : HasDerivAt (K t) (1/2 * ∫ x, U t u x) u := by
    rw [he]
    exact (integral_first t u).2.const_mul _
  have hf : deriv (K t) = fun u => 1/2 * ∫ x, U t u x := funext fun u => (hd u).deriv
  refine ⟨K_limit t,fun u => by rw [hf]; exact hd u,fun u => ?_⟩
  rw [hf,he]
  convert (integral_second t u).2.const_mul ((1:ℂ)/2) using 1
  rw [differential_integral]
  erw [Complex.real_smul]
  unfold potential
  ring

theorem K_ne_zero (t : ℝ) : K t ≠ 0 := by
  obtain ⟨F,hF⟩ := Escape.detects t
  intro he
  apply hF
  unfold hat
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have hh := congrFun he (log y)
  rw [K,exp_log (show 0 < y from hy)] at hh
  simp [hh]

#print axioms K_ode
#print axioms K_ne_zero

end Schlafli


theorem Gap.ModeEquation.first_mode {v : levelCusp} {W : Wave} {q : ℝ} (hv : v ≠ 0)
    (hw : ⇑v.val =ᵐ[quotientArea] W.f) (h : ModeEquation W q) :
    ∃ (t : ℝ) (A : ℂ), 0 ≤ t ∧
      ∀ y : ℝ, 0 < y → W.coeff 1 y = conj A * (√y:ℂ) * waveK t y := by
  obtain ⟨t,ht,rfl⟩ := Gap.real_parameter hv hw h
  have h1 : Gap.Decaying (Gap.mode W 1) (2*π) (-(t^2)) := by simpa using h 1 one_ne_zero
  obtain ⟨A,hA⟩ := h1.proportional (Schlafli.K_ode t) (by positivity) (Schlafli.K_ne_zero t)
  refine ⟨t,A,ht.le,fun y hy => ?_⟩
  have he := hA (log y)
  simp only [mode,Schlafli.K,Real.exp_log hy] at he
  have hf := W.circle_coeff hy 1
  rw [Nat.cast_one] at hf
  rw [hf,div_eq_iff (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne')] at he
  apply_fun (starRingEnd ℂ) at he
  rw [starRingEnd_self_apply,map_mul,map_mul,Complex.conj_ofReal,waveK_real t hy] at he
  rw [he]
  ring

/-- A concrete sufficient condition for the geometric spectral theorem.
The common real coefficient q is unrestricted in the input. -/
theorem Joint.Smoothing.of_equations {ι : Type} (s : Smoothing ι)
    (h : ∀ (v : levelCusp) (χ : ι → ℂ), v ≠ 0 → (∀ i, s.op i v = χ i • v) →
      ∀ W : Wave, ⇑v.val =ᵐ[quotientArea] W.f → ∃ q, Gap.ModeEquation W q) :
    Nonempty ModeBasis := by
  apply s.modes
  intro v χ hv he W hw
  obtain ⟨q,hq⟩ := h v χ hv he W hw
  exact hq.first_mode hv hw

#print axioms Gap.ModeEquation.first_mode
#print axioms Joint.Smoothing.of_equations

end Maass.Kuz
