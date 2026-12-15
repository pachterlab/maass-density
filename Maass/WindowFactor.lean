import Maass.Plancherel

/-!
# A single signed spectral factor for the Paley–Wiener window

The square root in the Paley–Wiener assumptions supplies the sign at every
zero. Use the smooth continuation of sinh(πv)/v, including at the origin.
The diagonal calculation uses the adjoint integral, inversion and Fubini.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real
open scoped ContDiff ComplexConjugate
namespace Maass.Kuz
open Maass.Density

def signedFactor (g : ℂ → ℂ) (T t : ℝ) : ℝ :=
  (g (↑(t/T) * Complex.I)).re / √(quotient (t/T) * cosh (π*t))

lemma factor_smooth {g : ℂ → ℂ} (hg : Differentiable ℂ g) (T : ℝ) :
    ContDiff ℝ ∞ (signedFactor g T) := by
  have hq := quotient_smooth
  have hc := smooth_entire hg
  have hp (x : ℝ) : 0 < quotient (x/T) * cosh (π*x) :=
    mul_pos (quotient_pos _) (cosh_pos _)
  unfold signedFactor
  refine ContDiff.div ?_ (ContDiff.sqrt ?_ fun x => (hp x).ne') fun x => (sqrt_pos.2 (hp x)).ne'
  · apply Complex.reCLM.contDiff.comp
    apply hc.comp
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const T)).mul contDiff_const
  · exact (hq.comp (contDiff_id.div_const T)).mul (by fun_prop)

lemma factor_even {g : ℂ → ℂ} (he : Function.Even g) (T : ℝ) :
    Function.Even (signedFactor g T) := by
  have hq (v : ℝ) : quotient (-v) = quotient v := by
    by_cases hv : v = 0
    · simp [hv]
    rw [quotient_ne (neg_ne_zero.mpr hv),quotient_ne hv,mul_neg,sinh_neg,neg_div_neg_eq]
  intro t
  rw [signedFactor,signedFactor,neg_div,hq,Complex.ofReal_neg,neg_mul,he,mul_neg,cosh_neg]

variable {h : ℂ → ℂ} {M : ℕ} {T : ℝ}

/-- A smooth even real function with the requested spectral product.
The quantifiers include t=0 and every zero of the weight. -/
theorem signed_factor_eq (hw : PaleyWiener h M) (hm : 1 ≤ M)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (he : Function.Even g)
    (hr : ∀ x : ℝ, conj (g x) = g x) (hs : ∀ z, h z = g z ^ 2) (T t : ℝ) :
    signedFactor g T t ^ 2 = window h (t/T) / cosh (π*t) := by
  let v := t/T
  have hv : window h v = (h (v*Complex.I)).re / quotient v := by
    by_cases hv : v = 0
    · obtain ⟨f,_,hf⟩ := hw.data.order
      simp [hv,window,hf,zero_pow (by omega : 2*M ≠ 0)]
    rw [window,quotient_ne hv,div_div_eq_mul_div,mul_comm]
  obtain ⟨x,hx⟩ := root_real hg he hr v
  rw [signedFactor,hv,hs,hx,Complex.ofReal_re,← Complex.ofReal_pow,Complex.ofReal_re,
    div_pow,Real.sq_sqrt (mul_pos (quotient_pos _) (cosh_pos _)).le,← div_mul_eq_div_div]

def kernelDensity (A : ℝ → ℝ) (t : ℝ) := t * sinh (π*t) * (A t)^2

lemma kernelDensity_eq {w A : ℝ → ℝ} (hs : ∀ t, A t ^ 2 = w (t/T) / cosh (π*t)) (t : ℝ) :
    kernelDensity A t = t * w (t/T) * tanh (π*t) := by
  rw [kernelDensity,hs,tanh_eq_sinh_div_cosh]
  ring

lemma scale_density {w A : ℝ → ℝ} (ht : 0 < T)
    (hs : ∀ t, A t ^ 2 = w (t/T) / cosh (π*t)) :
    (∫ t, kernelDensity A t / π^2) = T^2 * diagonal w T := by
  let f := fun v : ℝ => v * w v * tanh (T*(π*v))
  have he (t : ℝ) : kernelDensity A t = T * f (T⁻¹ * t) := by
    rw [kernelDensity_eq hs]
    dsimp only [f]
    rw [show T * (π * (T⁻¹*t)) = π*t by field_simp,← div_eq_inv_mul]
    field_simp
  simp_rw [he]
  rw [integral_div,integral_const_mul,Measure.integral_comp_mul_left,inv_inv,
    abs_of_pos ht,smul_eq_mul,Density.diagonal]
  change _ = T^2 * ((∫ t, f t) / π^2)
  ring


/-- The integrand in the adjoint Kontorovich–Lebedev integral with
spectral parameter on the full line. -/
def synthesis (A : ℝ → ℝ) (y t : ℝ) : ℂ :=
  (↑(t * sinh (π*t) * A t / π^2):ℂ) * (√y:ℂ) * waveK t y

def mixed (A : ℝ → ℝ) (F : Profile) (p : ℝ × ℝ) :=
  synthesis A p.1 p.2 * F p.1 / (p.1:ℂ)^2

/-- The inversion equations and the absolute integral used for Fubini.
The conjugate on the left gives the adjoint of our convention for hat. -/
structure InversePair (A : ℝ → ℝ) (F : Profile) : Prop where
  forward : ∀ t, hat F t = ↑(A t)
  inverse : ∀ y : ℝ, 0 < y → conj (F y) = ∫ t, synthesis A y t
  integrable : Integrable (mixed A F) ((volume.restrict (Ioi 0)).prod volume)

variable {A w : ℝ → ℝ} {F : Profile}

theorem InversePair.parseval (u : InversePair A F) :
    diagF F F = ↑(∫ t, kernelDensity A t / π^2) := by
  have h1 : diagF F F = ∫ y in Ioi (0:ℝ), ∫ t, mixed A F (y,t) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp only [dualF,mixed]
    erw [integral_div,integral_mul_const,u.inverse y hy]
    ring!
  rw [h1,integral_integral_swap (f := fun y t => mixed A F (y,t)) u.integrable,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  let c : ℂ := ↑(t * sinh (π*t) * A t / π^2)
  have he (y : ℝ) : mixed A F (y,t) = c * (F y * (√y:ℂ) * waveK t y / (y:ℂ)^2) := by
    dsimp only [mixed,synthesis,c]
    ring
  simp_rw [he]
  erw [integral_const_mul]
  change c * hat F t = _
  rw [u.forward,kernelDensity]
  dsimp only [c]
  push_cast
  ring

def cosineKernel (A : ℝ → ℝ) (r : ℝ) : ℂ :=
  Complex.ofReal (∫ v : ℝ, ((2 / π^2) * ∫ t, kernelDensity A t * cos (2*t*v)) * cos (4*π*√r*cosh v))

lemma cosineKernel_eq (hs : ∀ t, A t ^ 2 = w (t/T) / cosh (π*t)) (r : ℝ) :
    cosineKernel A r = localKernel w T r := by
  simp only [cosineKernel,localKernel,osc,transform,kernelDensity_eq hs]

def InversePair.transforms (u : InversePair A F) (ht : 0 < T)
    (hs : ∀ t, A t ^ 2 = w (t/T) / cosh (π*t))
    (hb : ∀ r : ℝ, 0 < r → pairF F F r = cosineKernel A r) : Transforms w T where
  left := F
  right := F
  spectral t := by rw [u.forward,Complex.conj_ofReal,← sq,← Complex.ofReal_pow,hs]
  diagonal := by rw [u.parseval,scale_density ht hs,Complex.ofReal_mul,Complex.ofReal_pow]
  orbital r hr := (hb r hr).trans (cosineKernel_eq hs r)

#print axioms InversePair.parseval
#print axioms InversePair.transforms


/-- The same entire square root works at every scale. In particular the
spectral integral for the diagonal has finite absolute mass. -/
theorem signed_factor (hw : PaleyWiener h M) (hm : 1 ≤ M) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ Function.Even g ∧
      (∀ x : ℝ, conj (g x) = g x) ∧ (∀ z, h z = g z ^ 2) ∧
      ∀ T : ℝ, 0 < T →
        let A := signedFactor g T
        ContDiff ℝ ∞ A ∧ Function.Even A ∧
        (∀ t, A t ^ 2 = window h (t/T) / cosh (π*t)) ∧
        Integrable (kernelDensity A) ∧
        (∫ t, kernelDensity A t / π^2) = T^2 * Density.diagonal (window h) T := by
  obtain ⟨g,hg,he,hr,hs⟩ := hw.square
  refine ⟨g,hg,he,hr,hs,fun T ht => ?_⟩
  have hd := signed_factor_eq hw hm hg he hr hs T
  refine ⟨factor_smooth hg T,factor_even he T,hd,?_,scale_density ht hd⟩
  rw [show kernelDensity (signedFactor g T) = integrand (window h) T by
    exact funext (kernelDensity_eq hd)]
  exact integrand_int (hw.data.admissible hm) ht

/-- The remaining local calculation using one fixed spectral factor.
The hypotheses concern inversion on the positive real axis and the
local orbital integral, with no trace or diagonal identity. -/
theorem one_profile (hw : PaleyWiener h M) (hm : 1 ≤ M)
    (hk : ∀ g : ℂ → ℂ, Differentiable ℂ g → Function.Even g →
      (∀ x : ℝ, conj (g x) = g x) → (∀ z, h z = g z ^ 2) →
      ∀ᶠ T : ℝ in atTop, ∃ F : Profile, InversePair (signedFactor g T) F ∧
        ∀ r : ℝ, 0 < r → pairF F F r = cosineKernel (signedFactor g T) r) :
    ∀ᶠ T : ℝ in atTop, Nonempty (Transforms (window h) T) := by
  obtain ⟨g,hg,he,hr,hs,hA⟩ := signed_factor hw hm
  filter_upwards [hk g hg he hr hs,eventually_gt_atTop (0:ℝ)] with T hi ht
  obtain ⟨F,hF,hb⟩ := hi
  exact ⟨hF.transforms ht (hA T ht).2.2.1 hb⟩

#print axioms signed_factor
#print axioms one_profile

end Maass.Kuz
