import Maass.ShiftK

/-!
# Absolute convergence of the inverse integral paired against a profile

The shift b = π/2 - 1/(4T) leaves exp(-|t|/(4T)) after pairing the
K-Bessel bound with the growth of the spectral measure. In the height
variable, a positive Mellin moment controls the second factor.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate ContDiff
namespace Maass.Kuz
open Maass.Density

def tailFactor (d t : ℝ) := |t| * exp (-d*|t|)

lemma tail_integral {d : ℝ} (hd : 0 < d) : Integrable (tailFactor d) := by
  let f := (Ioi (0:ℝ)).indicator (fun x => x * exp (-d*x))
  have hf : Integrable f := by
    refine (integrable_indicator_iff measurableSet_Ioi).mpr ?_
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 1)
      (le_refl (1:ℝ)) hd
  apply (hf.add hf.comp_neg).congr
  filter_upwards with t
  rcases lt_trichotomy t 0 with h|rfl|h
  · simp [f,tailFactor,abs_of_neg h,h,not_lt.mpr h.le]
  · simp [f,tailFactor]
  simp [f,tailFactor,abs_of_pos h,h,not_lt.mpr h.le]

lemma cosh_upper (t : ℝ) : cosh (π*t) ≤ exp (π*|t|) := by
  rw [← cosh_abs,abs_mul,abs_of_pos pi_pos,cosh_eq]
  have h := Real.exp_le_exp.mpr (neg_le_self (show 0 ≤ π*|t| by positivity))
  linarith

lemma fast_simple {w : ℝ → ℝ} (hw : FastWindow w) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, w v ≤ C * exp (-|v|) := by
  obtain ⟨C,hc,h⟩ := hw
  refine ⟨C,hc,fun v => (le_abs_self _).trans ?_⟩
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  have hl : v^2 ≤ (1+v^2)^4 :=
    (show v^2 ≤ 1+v^2 by linarith).trans
      (le_self_pow₀ (by nlinarith) (by decide))
  apply le_of_mul_le_mul_right _ (show 0 < (1+v^2)^4 by positivity)
  exact (h _).trans (mul_le_mul_of_nonneg_left hl hc.le)

variable {A w : ℝ → ℝ} {T : ℝ}

lemma spectral_decay (ht : 1 ≤ T) (hw : FastWindow w)
    (hs : ∀ t, A t^2 = w (t/T) / cosh (π*t)) :
    ∃ C d b : ℝ, 0 < C ∧ 0 < d ∧ 0 ≤ b ∧ b < π/2 ∧
      ∀ t, |sinh (π*t) * A t| * exp (-b*|t|) ≤ C * exp (-d*|t|) := by
  obtain ⟨C,hc,h⟩ := fast_simple hw
  let d := 1 / (4*T)
  let b := π/2 - d
  have ht' : 0 < T := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hb : 0 ≤ b := by
    have he : d ≤ 1/4 := by unfold d; rw [div_le_iff₀ (by positivity)]; linarith
    unfold b
    linarith [pi_gt_three]
  refine ⟨√C,d,b,by positivity,hd,hb,by unfold b; linarith,fun t => ?_⟩
  have hp := cosh_pos (π*t)
  have h1 : (sinh (π*t) * A t)^2 ≤ cosh (π*t) * w (t/T) := by
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_right (show sinh (π*t)^2 ≤ cosh (π*t)^2 by
      linarith [Real.cosh_sq (π*t)]) (sq_nonneg (A t))).trans
    rw [hs]
    exact le_of_eq (by field_simp)
  have h2 := (mul_le_mul_of_nonneg_left (h (t/T)) hp.le).trans
    (mul_le_mul_of_nonneg_right (cosh_upper t) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,mul_pow (√C),Real.sq_sqrt hc.le]
  apply (mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)).trans
  rw [abs_div,abs_of_pos ht',← Real.exp_nat_mul,← Real.exp_nat_mul]
  push_cast
  apply le_of_eq
  calc
    _ = C * (exp (π*|t|) * exp (-(|t|/T)) * exp (2*(-b*|t|))) := by ring
    _ = _ := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 2
      unfold b d
      field_simp
      ring


def vertical (b y : ℝ) := ‖(y:ℂ)^((mu:ℂ)-1) * waveK 0 (y*cos b)‖

lemma vertical_int {b : ℝ} (hb0 : 0 ≤ b) (hb : b < π/2) :
    IntegrableOn (vertical b) (Ioi 0) := by
  have hc : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith,hb⟩
  have hm : MellinConvergent (waveK 0) (mu:ℂ) := weighted_int 0
  have hi := (MellinConvergent.comp_mul_left hc).mpr hm
  unfold vertical
  simp_rw [mul_comm _ (cos b)]
  exact hi.norm

lemma synthesis_bound {C b d : ℝ} (hb0 : 0 ≤ b) (hb : b < π/2)
    (hs : ∀ t, |sinh (π*t) * A t| * exp (-b*|t|) ≤ C * exp (-d*|t|))
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖synthesis A y t‖ ≤ (C/π^2 * √y * ‖waveK 0 (y*cos b)‖) * tailFactor d t := by
  rw [synthesis,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_of_nonneg (sqrt_nonneg _),abs_div,abs_of_pos (show 0 < π^2 by positivity),
    mul_assoc t,abs_mul]
  apply (mul_le_mul_of_nonneg_left (wave_bound t hy hb0 hb) (by positivity)).trans
  have he := mul_le_mul_of_nonneg_left (hs t)
    (show 0 ≤ |t| / π^2 * √y * ‖waveK 0 (y*cos b)‖ by positivity)
  unfold tailFactor
  convert he using 1 <;> ring

lemma synthesis_int (ht : 1 ≤ T) (hw : FastWindow w) (ha : Continuous A)
    (hs : ∀ t, A t^2 = w (t/T) / cosh (π*t)) {y : ℝ} (hy : 0 < y) :
    Integrable (synthesis A y) := by
  obtain ⟨C,d,b,hc,hd,hb0,hb,h⟩ := spectral_decay ht hw hs
  have hm : Measurable (fun t => waveK t y) :=
    wave_joint.comp (f := fun t : ℝ => (y,t)) (measurable_const.prodMk measurable_id)
  refine ((tail_integral hd).const_mul (C/π^2 * √y * ‖waveK 0 (y*cos b)‖)).mono'
    ?_ (ae_of_all _ (synthesis_bound hb0 hb h hy))
  apply Measurable.aestronglyMeasurable
  exact Measurable.mul (by fun_prop) hm

theorem mixed_int (F : Profile) (ht : 1 ≤ T) (hw : FastWindow w) (ha : Continuous A)
    (hs : ∀ t, A t^2 = w (t/T) / cosh (π*t)) :
    Integrable (mixed A F) ((volume.restrict (Ioi 0)).prod volume) := by
  obtain ⟨C,d,b,hc,hd,hb0,hb,h⟩ := spectral_decay ht hw hs
  apply (((vertical_int hb0 hb).const_mul (C/π^2 * F.C)).mul_prod
    (tail_integral hd)).mono'
  · have hm := wave_joint
    have hf := F.cont
    unfold mixed synthesis
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
    with p hp
  rcases p with ⟨y,t⟩
  have hy : 0 < y := hp
  rw [mixed,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hy.le]
  apply (div_le_div_of_nonneg_right (mul_le_mul (synthesis_bound hb0 hb h hy t)
    (F.small y hy) (norm_nonneg _) ((norm_nonneg _).trans (synthesis_bound hb0 hb h hy t)))
    (by positivity)).trans
  simp only [vertical,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.sub_re,Complex.ofReal_re,Complex.one_re,sqrt_eq_rpow]
  rw [show mu - 1 = (a+1/2)-2 by unfold mu; ring,Real.rpow_sub hy,Real.rpow_add hy,
    Real.rpow_two]
  exact le_of_eq (by ring)

#print axioms synthesis_int
#print axioms mixed_int


/-- Conditional only on identifying the forward and adjoint transforms.
The absolute integrability needed for Parseval follows from their size. -/
theorem diagonal_of_inverse (F : Profile) (ht : 1 ≤ T) (hw : FastWindow w)
    (ha : Continuous A) (hs : ∀ t, A t^2 = w (t/T) / cosh (π*t))
    (hf : ∀ t, hat F t = ↑(A t))
    (hi : ∀ y : ℝ, 0 < y → conj (F y) = ∫ t, synthesis A y t) :
    diagF F F = (T:ℂ)^2 * Density.diagonal w T := by
  have hu : InversePair A F := ⟨hf,hi,mixed_int F ht hw ha hs⟩
  rw [hu.parseval,scale_density (by linarith : 0 < T) hs,
    Complex.ofReal_mul,Complex.ofReal_pow]

variable {h : ℂ → ℂ} {M : ℕ}

/-- A candidate for each positive height, with an absolutely convergent
defining integral for the signed factor when T ≥ 1. -/
def inverseKL (A : ℝ → ℝ) (y : ℝ) : ℂ :=
  if 0 < y then conj (∫ t, synthesis A y t) else 0

theorem inverse_converges (hw : PaleyWiener h M) (hm : 1 ≤ M)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (he : Function.Even g)
    (hr : ∀ x : ℝ, conj (g x) = g x) (hs : ∀ z, h z = g z ^ 2)
    (ht : 1 ≤ T) {y : ℝ} (hy : 0 < y) :
    Integrable (synthesis (signedFactor g T) y) :=
  synthesis_int ht (hw.data.fast hm) (factor_smooth hg T).continuous
    (signed_factor_eq hw hm hg he hr hs T) hy

/-- Remaining local assertions on a specified function. The normalization
of both spectral terms, the diagonal and the Fubini estimate are derived. -/
structure LocalInversion (A : ℝ → ℝ) where
  height : Profile
  formula : height.f = inverseKL A
  inversion : ∀ t, hat (inverseKL A) t = ↑(A t)
  orbital : ∀ r : ℝ, 0 < r → pairF height height r = cosineKernel A r

def InversionFor (h : ℂ → ℂ) : Prop :=
  ∀ g : ℂ → ℂ, Differentiable ℂ g → Function.Even g →
      (∀ x : ℝ, conj (g x) = g x) → (∀ z, h z = g z ^ 2) →
      ∀ᶠ T : ℝ in atTop, Nonempty (LocalInversion (signedFactor g T))

theorem transforms_of_inversion (hw : PaleyWiener h M) (hm : 1 ≤ M)
    (hk : InversionFor h) :
    ∀ᶠ T : ℝ in atTop, Nonempty (Transforms (window h) T) := by
  apply one_profile hw hm
  intro g hg he hr hs
  filter_upwards [hk g hg he hr hs,eventually_ge_atTop (1:ℝ)] with T hl ht
  obtain ⟨d⟩ := hl
  have ha := (factor_smooth hg T).continuous
  have hf := signed_factor_eq hw hm hg he hr hs T
  refine ⟨d.height,⟨?_,?_,mixed_int _ ht (hw.data.fast hm) ha hf⟩,d.orbital⟩
  · rw [d.formula]
    exact d.inversion
  intro y hy
  rw [d.formula,inverseKL,if_pos hy,starRingEnd_self_apply]

#print axioms diagonal_of_inverse
#print axioms inverse_converges
#print axioms transforms_of_inversion

end Maass.Kuz

open scoped ContDiff
namespace Maass.Density.Cuspidal
open Maass.Kuz

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {R : H →L[ℂ] H} {T : ℕ → H →L[ℂ] H}

/-- The density theorem with the prescribed single inverse integral. The
Plancherel and Mellin assumptions refer to the same basis. -/
theorem KernelModel.from_inversion (m : KernelModel μ R T)
    (first : H → ℂ) (zeros : H → ℕ → ℂ)
    {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hi : InversionFor h)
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
  exact m.from_plancherel first zeros hm hw hc he hs
    (transforms_of_inversion hw (by omega) hi) hp hl

#print axioms KernelModel.from_inversion

end Maass.Density.Cuspidal
