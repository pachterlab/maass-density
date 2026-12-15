import Maass.KLMixed
import Maass.KLProfile
import Maass.KLAbel

/-!
# Kontorovich–Lebedev inversion for the signed window

The derivative of the Abel integral agrees with the derivative of a
cosine transform. Their limits at infinity fix the integration constant.
A second absolutely convergent interchange and ordinary Fourier inversion
recover the spectral factor pointwise.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set FourierTransform
open scoped ComplexConjugate ContDiff
namespace Maass.Kuz
open Maass.Density

variable {A w : ℝ → ℝ} {T : ℝ}

def evenCos (A : ℝ → ℝ) (x t : ℝ) : ℂ := ↑(A t / π * cos (t*x))
def cosineA (A : ℝ → ℝ) (x : ℝ) := ∫ t, evenCos A x t
def complexA (A : ℝ → ℝ) (t : ℝ) := (A t : ℂ)

lemma factor_int (hw : FastWindow w) (ha : Continuous A)
    (hs : ∀ t, A t^2 = w (t/T) / cosh (π*t)) :
    Integrable (complexA A) ∧ Integrable (fun t : ℝ => |t| * |A t|) := by
  obtain ⟨C,hc,h⟩ := fast_simple hw
  have hd : 0 < π/2 := by positivity
  have h1 (t : ℝ) : |A t| ≤ √(2*C) * exp (-(π/2)*|t|) := by
    have hl := cosh_exp_lower (π*t)
    rw [abs_mul,abs_of_pos pi_pos] at hl
    have hw' := (h (t/T)).trans (mul_le_of_le_one_right hc.le
      (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),← exp_nat_mul]
    push_cast
    rw [show 2*(-(π/2)*|t|) = -(π*|t|) by ring,exp_neg,← div_eq_mul_inv,
      le_div_iff₀ (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left hl (sq_nonneg (A t))).trans
    rw [hs]
    have hh := cosh_pos (π*t)
    field_simp
    linarith
  constructor
  · refine ((exp_abs_int hd).const_mul (√(2*C))).mono' (by unfold complexA; fun_prop) ?_
    exact ae_of_all _ fun t => by simpa [complexA] using h1 t
  refine ((tail_integral hd).const_mul (√(2*C))).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity),tailFactor,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h1 t) (abs_nonneg _)

lemma cosineA_deriv (ha : Continuous A) (hi : Integrable (complexA A))
    (hi' : Integrable (fun t : ℝ => |t| * |A t|)) (x : ℝ) :
    HasDerivAt (cosineA A) (∫ t, sineK A x t) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := evenCos A) (F' := sineK A)
    (univ_mem : univ ∈ 𝓝 x) (.of_forall fun _ => by unfold evenCos; fun_prop) ?_
    (by unfold sineK; fun_prop) ?_ (hi'.div_const π) ?_).2
  · refine (hi.norm.div_const π).mono' (by unfold evenCos; fun_prop) (ae_of_all _ fun t => ?_)
    rw [evenCos,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos pi_pos,
      complexA,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  · filter_upwards with t
    intro v _
    rw [sineK,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,abs_mul,abs_neg,abs_of_pos pi_pos]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  filter_upwards with t
  intro v _
  convert ((((hasDerivAt_id' v).const_mul t).cos).const_mul (A t/π)).ofReal_comp using 1
  rw [sineK]
  congr 1
  ring

lemma fourier_scaled (f : ℝ → ℂ) (x : ℝ) :
    𝓕 f (x/(2*π)) = ∫ t, planeK x t * f t := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul,planeK,show inner ℝ t (x/(2*π)) = x/(2*π)*t by rfl]
  congr 2
  push_cast
  have hp := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp

lemma cosine_fourier (ha : Continuous A) (he : Function.Even A) (hi : Integrable (complexA A))
    (x : ℝ) : 𝓕 (complexA A) (x/(2*π)) = (π:ℂ)*cosineA A x := by
  let f := fun t => planeK x t * complexA A t
  have hf : Integrable f := hi.norm.mono' (by unfold f planeK complexA; fun_prop)
    (ae_of_all _ fun t => by simp [f,planeK_norm])
  have h (t : ℝ) : f t + f (-t) = (2*π:ℂ) * evenCos A x t := by
    unfold f planeK complexA evenCos
    rw [he,Complex.ofReal_neg,
      show -(x:ℂ)*Complex.I*↑t = -(↑t*↑x)*Complex.I by ring,
      show -(x:ℂ)*Complex.I*(-↑t) = (↑t*↑x)*Complex.I by ring,
      Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    push_cast
    have hp := Complex.ofReal_ne_zero.mpr pi_ne_zero
    field_simp
    ring
  have h' := integral_add hf hf.comp_neg
  simp only [h,integral_neg_eq_self] at h'
  erw [integral_const_mul] at h'
  rw [fourier_scaled]
  change (∫ t, f t) = (π:ℂ) * ∫ t, evenCos A x t
  linear_combination (norm := ring!) -h'/2


lemma cosine_zero (ha : Continuous A) (he : Function.Even A) (hi : Integrable (complexA A)) :
    Tendsto (cosineA A) atTop (𝓝 0) := by
  have h := (Real.zero_at_infty_fourier (complexA A)).comp
    ((tendsto_id.atTop_div_const (show 0 < 2*π by positivity)).mono_right atTop_le_cocompact)
  have hc : Tendsto (fun x => (π:ℂ)*cosineA A x) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,cosine_fourier ha he hi] using h
  simpa [pi_ne_zero] using (hc.div_const (π:ℂ))

lemma cosine_real (A : ℝ → ℝ) (x : ℝ) : conj (cosineA A x) = cosineA A x := by
  unfold cosineA evenCos
  erw [integral_complex_ofReal,Complex.conj_ofReal]

theorem abel_eq_cosine (F : Profile) (hF : F.f = inverseKL A)
    (ht : 1 ≤ T) (hw : FastWindow w) (ha : Continuous A) (he : Function.Even A)
    (hs : ∀ t, A t^2 = w (t/T) / cosh (π*t)) :
    abelK F = cosineA A := by
  obtain ⟨hi,hj⟩ := factor_int hw ha hs
  let D := fun x => abelK F x - cosineA A x
  have hd (x : ℝ) : HasDerivAt D 0 x := by
    have h := (abelK_deriv F x).sub (cosineA_deriv ha hi hj x)
    have h1 : (∫ y in Ioi (0:ℝ), abelD F x y) = ∫ t, sineK A x t := by
      rw [hF]
      exact crossK_integral ht hw ha hs x
    rw [h1,sub_self] at h
    exact h
  have hc := is_const_of_deriv_eq_zero (f := D) (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv)
  have h0 : Tendsto D atTop (𝓝 0) := by
    simpa only [sub_zero] using (abelK_zero F).sub (cosine_zero ha he hi)
  funext x
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique (f := D) (tendsto_const_nhds.congr'
    (.of_forall fun v => hc x v)) h0

#print axioms abel_eq_cosine


def abelMode (F : ℝ → ℂ) (t y x : ℝ) := planeK t x * conj (abelTerm F x y)

lemma abelMode_int (F : Profile) (t : ℝ) : Integrable (Function.uncurry (abelMode F t))
    ((volume.restrict (Ioi 0)).prod volume) := by
  have hc := F.cont
  refine (abel_joint F).norm.mono' ?_ (ae_of_all _ fun p => ?_)
  · unfold Function.uncurry abelMode planeK abelTerm
    apply Measurable.aestronglyMeasurable
    fun_prop
  simp [Function.uncurry,abelMode,planeK_norm]

lemma abelMode_inner (F : ℝ → ℂ) (t : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ x, abelMode F t y x) = 2 * (F y * (√y:ℂ) * waveK t y / (y:ℂ)^2) := by
  have h (x : ℝ) : abelMode F t y x = F y / (y*↑(√y):ℂ) * sch (π*y) t x := by
    rw [abelMode,abelTerm,map_mul,map_div₀,map_mul,starRingEnd_self_apply,
      Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_ofReal,mul_left_comm]
    congr 1
    rw [planeK,sch,Complex.ofReal_exp,← Complex.exp_add,cosh_eq]
    congr 1
    push_cast
    ring
  simp_rw [h]
  erw [integral_const_mul,wave_integral _ hy]
  have hn := Complex.ofReal_ne_zero.mpr hy.ne'
  have hn' : (↑(√y):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq : (↑(√y):ℂ)^2 = ↑y := by rw [← Complex.ofReal_pow,sq_sqrt hy.le]
  field_simp
  rw [hsq]
  rfl

lemma hat_abel (F : Profile) (t : ℝ) :
    (∫ x, planeK t x * conj (abelK F x)) = 2 * hat F t := by
  have h := integral_integral_swap (abelMode_int F t)
  have h1 (x : ℝ) : (∫ y in Ioi (0:ℝ), abelMode F t y x) =
      planeK t x * conj (abelK F x) := by
    unfold abelMode abelK
    erw [integral_const_mul,integral_conj (𝕜 := ℂ) (μ := volume.restrict (Ioi (0:ℝ)))]
    rfl
  simp_rw [h1] at h
  rw [← h,hat]
  erw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hy => abelMode_inner _ t hy

#print axioms hat_abel


lemma fourier_twice_scaled {f : ℝ → ℂ} (hf : Integrable f) (hi : Integrable (𝓕 f))
    (hc : Continuous f) (t : ℝ) :
    (∫ x, planeK t x * 𝓕 f (x/(2*π))) = (2*π:ℂ) * f (-t) := by
  let g := fun v : ℝ => Complex.exp (↑(-2*π*(t*v)) * Complex.I) * 𝓕 f v
  have h (x : ℝ) : planeK t x * 𝓕 f (x/(2*π)) = g (x/(2*π)) := by
    unfold planeK g
    rw [show -2*π*(t*(x/(2*π))) = -(t*x) by field_simp]
    push_cast
    ring_nf
  have h' : (∫ v, g v) = f (-t) := by
    have he := hf.fourierInv_fourier_eq hi (hc.continuousAt (x := -t))
    rw [Real.fourierInv_eq_fourier_neg,neg_neg,Real.fourier_eq'] at he
    exact he
  simp_rw [h]
  erw [Measure.integral_comp_div g,abs_of_pos (show 0 < 2*π by positivity),h',
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem forward_of_profile (F : Profile) (hF : F.f = inverseKL A) (ht : 1 ≤ T)
    (hw : FastWindow w) (ha : Continuous A) (he : Function.Even A)
    (hs : ∀ t, A t^2 = w (t/T) / cosh (π*t)) (t : ℝ) :
    hat (inverseKL A) t = ↑(A t) := by
  have h := abel_eq_cosine F hF ht hw ha he hs
  have hi := (factor_int hw ha hs).1
  have hf (x : ℝ) : 𝓕 (complexA A) (x/(2*π)) = (π:ℂ)*conj (abelK F x) := by
    rw [h,cosine_real,cosine_fourier ha he hi]
  have hi' : Integrable (𝓕 (complexA A)) := by
    apply (integrable_comp_div_iff _ (show 2*π ≠ 0 by positivity)).mp
    simp_rw [cosine_fourier ha he hi,← h]
    exact (abelK_int F).const_mul _
  have hx := fourier_twice_scaled hi hi' (by unfold complexA; fun_prop) t
  simp_rw [hf,mul_left_comm (planeK _ _) (π:ℂ)] at hx
  erw [integral_const_mul,hat_abel,complexA,he] at hx
  rw [← hF]
  apply mul_left_cancel₀ (show (2:ℂ)*π ≠ 0 from mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr pi_ne_zero))
  linear_combination (norm := ring!) hx

variable {g h : ℂ → ℂ} {M : ℕ}

/-- Pointwise inversion for every signed window in the density theorem.
The statement includes the origin and all the zeros of the signed factor. -/
theorem forward_inverse (hw : PaleyWiener h M) (hm : 1 ≤ M) (hg : Differentiable ℂ g)
    (he : Function.Even g) (hr : ∀ x : ℝ, conj (g x) = g x) (hs : ∀ z, h z = g z ^ 2)
    (ht : 1 ≤ T) (t : ℝ) :
    hat (inverseKL (signedFactor g T)) t = ↑(signedFactor g T t) := by
  obtain ⟨F,hF⟩ := inverse_profile hw hm hg he hr hs ht
  exact forward_of_profile F hF ht (hw.data.fast hm) (factor_smooth hg T).continuous
    (factor_even he T) (signed_factor_eq hw hm hg he hr hs T) t

#print axioms forward_inverse


/-- No spectral decomposition or orbital identity enters these two
scalar calculations. Both use the same explicit function. -/
theorem window_pair (hw : PaleyWiener h M) (hm : 1 ≤ M) (hg : Differentiable ℂ g)
    (he : Function.Even g) (hr : ∀ x : ℝ, conj (g x) = g x) (hs : ∀ z, h z = g z ^ 2)
    (ht : 1 ≤ T) :
    ∃ F : Profile, F.f = inverseKL (signedFactor g T) ∧
      InversePair (signedFactor g T) F ∧
      (∀ t, conj (hat F t) * hat F t = ↑(window h (t/T) / cosh (π*t))) ∧
      diagF F F = (T:ℂ)^2 * Density.diagonal (window h) T := by
  obtain ⟨F,hF⟩ := inverse_profile hw hm hg he hr hs ht
  have hs' := signed_factor_eq hw hm hg he hr hs T
  have hp : InversePair (signedFactor g T) F := by
    refine ⟨?_,?_,mixed_int F ht (hw.data.fast hm) (factor_smooth hg T).continuous hs'⟩
    · rw [hF]
      exact forward_inverse hw hm hg he hr hs ht
    intro y hy
    rw [hF,inverseKL,if_pos hy,starRingEnd_self_apply]
  refine ⟨F,hF,hp,fun t => ?_,?_⟩
  · rw [hp.forward,Complex.conj_ofReal,← sq,← Complex.ofReal_pow,hs']
  rw [hp.parseval,scale_density (by linarith : 0 < T) hs',Complex.ofReal_mul,Complex.ofReal_pow]

/-- The outstanding scalar identity for the window is the orbital one. -/
def OrbitalFor (h : ℂ → ℂ) : Prop :=
  ∀ g : ℂ → ℂ, Differentiable ℂ g → Function.Even g →
      (∀ x : ℝ, conj (g x) = g x) → (∀ z, h z = g z ^ 2) →
      ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 < r →
        inverseOrbit (signedFactor g T) r = cosineKernel (signedFactor g T) r

theorem identities_of_orbital (hw : PaleyWiener h M) (hm : 1 ≤ M) (ho : OrbitalFor h) :
    KernelIdentitiesFor h := by
  intro g hg he hr hs
  filter_upwards [ho g hg he hr hs,eventually_ge_atTop (1:ℝ)] with T hT ht
  exact ⟨forward_inverse hw hm hg he hr hs ht,hT⟩

theorem Plancherel.from_orbital {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {s : Spectrum} {b : HilbertBasis ℕ ℂ H} (d : Plancherel s b)
    (hu : ∀ u, s.normSq u = 1) (hd : Discrete s) (hw : PaleyWiener h M)
    (hm : 1 ≤ M) (ho : OrbitalFor h) : PrimePowerKuznetsov s (window h) :=
  d.kuznetsov hu hd (transforms_of_inversion hw hm (inversion_of_identities hw hm
    (identities_of_orbital hw hm ho)))

#print axioms window_pair
#print axioms Plancherel.from_orbital

end Maass.Kuz

open scoped ContDiff
namespace Maass.Density.Cuspidal
open Maass.Kuz

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {R : H →L[ℂ] H} {T : ℕ → H →L[ℂ] H}

/-- The remaining local hypothesis in the density theorem is the
orbital identity for the explicit signed window. -/
theorem KernelModel.from_orbital (m : KernelModel μ R T)
    (first : H → ℂ) (zeros : H → ℕ → ℂ)
    {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hi : OrbitalFor h)
    (hp : ∀ b t a, Realizes R T b t a →
      Nonempty (Plancherel (spectrum b t a first zeros) b))
    (hl : ∀ b t a, Realizes R T b t a →
      Nonempty (Explicit.MellinData (spectrum b t a first zeros))) :
    ∃ (b : HilbertBasis ℕ ℂ H) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ),
      Realizes R T b t a ∧
      let s := spectrum b t a first zeros
      Discrete s ∧ (∀ᶠ Y : ℝ in atTop, trace s (window h) Y 1 ≠ 0) ∧
      Tendsto (average s (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
      Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
        atTop (𝓝 (F 0 + test F 0 / 2)) := by
  exact m.from_identities first zeros hm hw hc he hs
    (identities_of_orbital hw (by omega) hi) hp hl

#print axioms KernelModel.from_orbital

end Maass.Density.Cuspidal
