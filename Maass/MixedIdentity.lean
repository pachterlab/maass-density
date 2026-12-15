import Maass.CriticalModes

/-!
# The prime-power pairing on the critical line

Integrate the pointwise coefficient against the compact height function.
The bound from integration by parts gives a product majorant. Fubini
therefore computes both the pairing and its absolute integrability.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate InnerProductSpace
namespace Maass.Kuz
open Maass.Density

def primeCoeff (G : SmoothHeight) (p j : ℕ) (y t : ℝ) :=
  (√2:ℂ) * conj (G.transform t) *
    (eisAmp t * divisorWave p j t * (√y:ℂ) * waveK t ((p^j:ℕ)*y))

lemma primeCoeff_meas (G : SmoothHeight) (p j : ℕ) :
    Measurable (Function.uncurry (primeCoeff G p j)) := by
  have hw : Measurable (fun z : ℝ × ℝ => waveK z.2 ((p^j:ℕ)*z.1)) :=
    by simpa only [Function.comp_def] using wave_joint.comp (show Measurable (fun z : ℝ × ℝ => (((p^j:ℕ):ℝ)*z.1,z.2)) by fun_prop)
  have hd : Continuous (divisorWave p j) := by unfold divisorWave; fun_prop
  have hh := G.cont
  have ha := eisAmp_meas
  unfold Function.uncurry primeCoeff
  fun_prop

theorem primeCoeff_integral (G : SmoothHeight) {p : ℕ} (hp : p.Prime) (j : ℕ)
    {y : ℝ} (hy : 0 < y) :
    (incompleteWave G.val).coeff (p^j) y = ∫ t, primeCoeff G p j y t := by
  rw [critical_mode G (pow_pos hp.pos j) hy]
  erw [← integral_conj (𝕜 := ℂ)]
  exact integral_congr_ae (ae_of_all _ (prime_integrand G hp j hy))

def mixHeight (F : Test) (C : ℝ) (n : ℕ) (y : ℝ) :=
  ‖F (n*y)‖ * (C * (1+y)/(n*y)) / y^2 / √(n:ℝ)

lemma mixHeight_int (F : Test) (C : ℝ) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (mixHeight F C n) (Ioi 0) := by
  obtain ⟨a,ha,h⟩ := F.cut.small
  obtain ⟨B,hB⟩ := F.bounded
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi : ContinuousOn (mixHeight F C n) (Icc (a/n) (B/n)) := by
    have hv : ∀ x ∈ Icc (a/(n:ℝ)) (B/n), 0 < x :=
      fun x hx => (div_pos ha hp).trans_le hx.1
    have hf := F.cut.cont
    have h₁ : ∀ x ∈ Icc (a/(n:ℝ)) (B/n), n*x ≠ 0 :=
      fun x hx => (mul_pos hp (hv x hx)).ne'
    have h₂ : ∀ x ∈ Icc (a/(n:ℝ)) (B/n), x^2 ≠ 0 :=
      fun x hx => pow_ne_zero _ (hv x hx).ne'
    have hg : Continuous (fun x : ℝ => ‖F (n*x)‖) := hf.comp
      (continuous_const.mul continuous_id') |>.norm
    exact ((hg.continuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) h₁)).div
      (by fun_prop) h₂).div_const _
  refine (hi.integrableOn_compact isCompact_Icc).of_forall_diff_eq_zero measurableSet_Ioi ?_
  intro y hy
  have hz : F (n*y) = 0 := by
    by_cases hl : y < a/n
    · exact h _ (by rw [mul_comm]; exact (lt_div_iff₀ hp).mp hl)
    have hh : B/n < y := lt_of_not_ge fun hh => hy.2 ⟨le_of_not_gt hl,hh⟩
    exact hB _ (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp hh)
  simp [mixHeight,hz]

def mixKernel (F : Test) (G : SmoothHeight) (p j : ℕ) (y t : ℝ) :=
  F ((p^j:ℕ)*y) * primeCoeff G p j y t / (y:ℂ)^2 / (↑(√((p^j:ℕ):ℝ)):ℂ)

theorem mixKernel_int (F : Test) (G : SmoothHeight) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    Integrable (Function.uncurry (mixKernel F G p j))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  have hn := pow_pos hp.pos j
  obtain ⟨C,hC,h⟩ := critical_bound G hn
  have hm : Measurable (Function.uncurry (mixKernel F G p j)) := by
    have hf := F.cut.cont
    have hh := primeCoeff_meas G p j
    unfold Function.uncurry at hh ⊢
    unfold mixKernel
    fun_prop
  refine ((mixHeight_int F C hn).mul_prod bump_integrable).mono' hm.aestronglyMeasurable ?_
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm (by
    have hf := F.cut.cont
    unfold mixHeight bump
    fun_prop))).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  filter_upwards [h y hy'] with t ht
  have hu : ‖primeCoeff G p j y t‖ ≤ C * (1+y) / ((p^j:ℕ)*y) * bump t := by
    rw [primeCoeff,← prime_integrand G hp j hy' t,Complex.norm_conj]
    exact ht
  simp only [Function.uncurry,mixKernel,norm_div,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hy',abs_of_nonneg (sqrt_nonneg _),mixHeight]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_assoc]
  gcongr



theorem mix_height (F : Test) (G : SmoothHeight) (p j : ℕ) (t : ℝ) :
    (∫ y in Ioi (0:ℝ), mixKernel F G p j y t) =
      (√2:ℂ) * (conj (G.transform t) * (eisAmp t * divisorWave p j t *
        modeIntegral F (p^j) t)) := by
  unfold modeIntegral
  conv_rhs =>
    erw [← integral_div,← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold mixKernel primeCoeff
  ring

theorem mix_surface (F : Test) (G : SmoothHeight) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ⟪incomplete G.val,vector F (pow_pos hp.pos j)⟫_ℂ =
      ∫ y in Ioi (0:ℝ), ∫ t, mixKernel F G p j y t := by
  rw [incomplete_vector]
  erw [← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [primeCoeff_integral G hp j hy]
  unfold mixKernel
  erw [integral_div,integral_div,integral_const_mul]
  rfl

/-- The mixed pairing of incomplete Eisenstein series with prime-power
Poincaré series, including frequency one. -/
theorem prime_pairings : PrimePairings := by
  intro F p hp j G
  have hi := mixKernel_int F G hp j
  constructor
  · have hh := hi.integral_prod_right
    have hn : (√2:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    apply (hh.div_const (√2:ℂ)).congr
    filter_upwards with t
    simp only [Function.uncurry,mix_height,mul_div_cancel_left₀ _ hn]
  · rw [mix_surface F G hp j,integral_integral_swap hi]
    simp_rw [mix_height]
    erw [integral_const_mul]
    rfl

theorem gram_kuznetsov (h : IncompleteGram) {s : Spectrum} {b : HilbertBasis ℕ ℂ levelCusp}
    (hc : CuspModes s b) (hu : ∀ u, s.normSq u = 1) (hd : Discrete s)
    {g : ℂ → ℂ} {M : ℕ} (hw : PaleyWiener g M) (hm : 1 ≤ M) :
    PrimePowerKuznetsov s (window g) :=
  packet_kuznetsov h prime_pairings hc hu hd hw hm

#print axioms prime_pairings
#print axioms gram_kuznetsov

open Maass.Density.Cuspidal
open scoped Function ContDiff

/-- The density limit on the concrete cusp space from the constant term
pairing and the cuspidal operator, Fourier and L-function inputs. -/
theorem gram_density (K : SurfaceKernel) (T : ℕ → levelCusp →L[ℂ] levelCusp)
    (hp : (cuspOperator K).IsPositive) (hi : Function.Injective (cuspOperator K))
    (hg : ‖cuspOperator K‖ ≤ 4/5)
    (hs : ∀ i, (T i).IsSymmetric)
    (ht : Pairwise (Commute on (fun i => (T i).toLinearMap)))
    (hc : ∀ i, Commute (cuspOperator K).toLinearMap (T i).toLinearMap)
    (first : levelCusp → ℂ) (zeros : levelCusp → ℕ → ℂ)
    {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hcont : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hsupp : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hgram : IncompleteGram)
    (hcusp : ∀ b t a, Realizes (cuspOperator K) T b t a →
      CuspModes (spectrum b t a first zeros) b)
    (hl : ∀ b t a, Realizes (cuspOperator K) T b t a →
      Nonempty (Explicit.MellinData (spectrum b t a first zeros))) :
    ∃ (b : HilbertBasis ℕ ℂ levelCusp) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ),
      Realizes (cuspOperator K) T b t a ∧
      let spec := spectrum b t a first zeros
      Discrete spec ∧ (∀ᶠ Y : ℝ in atTop, trace spec (window h) Y 1 ≠ 0) ∧
      Tendsto (average spec (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
      Tendsto (fun n : ℕ => average spec (window h) F ((2*n+1:ℕ):ℝ))
        atTop (𝓝 (F 0 + test F 0 / 2)) :=
  packet_density K T hp hi hg hs ht hc first zeros hm hw hcont he hsupp hgram
    prime_pairings hcusp hl

#print axioms gram_density

end Maass.Kuz
