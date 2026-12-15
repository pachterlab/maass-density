import Maass.HeckeSup

/-!
# Discreteness from the geometric modes

The first Bessel coefficient of a unit vector has a uniform positive
lower bound. Orthogonality forces its compact height probes to tend
to zero. Since these probes separate every finite parameter from zero,
the spectral parameters escape compact sets.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology MeasureTheory Maass.Density Maass.MellinK
open scoped ComplexConjugate InnerProductSpace ContDiff
namespace Maass.Kuz
namespace Escape

lemma kernel_cont (t : ℝ) {y : ℝ} (hy : 0 < y) :
    ContinuousAt (fun r => waveK r y) t := by
  simp only [waveK,mul_assoc]
  exact (besselK_cont (show 0 < π*y by positivity)
    (show ((t:ℂ)*Complex.I).re = 0 by simp)).comp
      (f:=fun r : ℝ => (r:ℂ)*Complex.I) (by fun_prop)

def testK (F : Test) (t y : ℝ) := F y * (√y:ℂ) * waveK t y / (y:ℂ)^2

lemma test_cont (F : Test) (t : ℝ) : ContinuousOn (testK F t) (Ioi 0) := by
  have hk : ContinuousOn (waveK t) (Ioi 0) :=
    fun _ hy => (waveK_cont _ hy).continuousWithinAt
  have hf := F.cut.cont
  unfold testK
  exact ((hf.continuousOn.mul (by fun_prop)).mul hk).div (by fun_prop)
    (fun y hy => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hy)))

lemma test_int (F : Test) (t : ℝ) : IntegrableOn (testK F t) (Ioi 0) := by
  obtain ⟨a,ha,hl⟩ := F.cut.small
  obtain ⟨b,hb⟩ := F.bounded
  have hi := ((test_cont F t).mono (show Icc a b ⊆ Ioi (0:ℝ) from
    fun _ hw => ha.trans_le hw.1)).integrableOn_compact isCompact_Icc (μ:=volume)
  apply Integrable.mono_measure _ Measure.restrict_le_self
  apply ((integrable_indicator_iff measurableSet_Icc).mpr hi).congr
  filter_upwards with y
  by_cases hy : y ∈ Icc a b
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    have hf : F y = 0 := by
      rcases lt_or_ge y a with h|h
      · exact hl _ h
      · exact hb _ (lt_of_not_ge fun h' => hy ⟨h,h'⟩)
    simp [testK,hf]

lemma continuous_hat (F : Test) : Continuous (hat F) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine continuousAt_of_dominated (F:=testK F) (bound:=fun y => ‖testK F 0 y‖)
    (.of_forall fun r => (test_cont F r).aestronglyMeasurable measurableSet_Ioi)
    (.of_forall fun r => ?_) (test_int F 0).norm ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hh : ‖waveK r y‖ ≤ ‖waveK 0 y‖ := by
      simpa using wave_bound r hy le_rfl (by positivity)
    simp only [testK,norm_div,norm_mul]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (continuousAt_const.mul (kernel_cont _ hy)).div_const _




lemma detects (t : ℝ) : ∃ F : Test, hat F t ≠ 0 := by
  by_contra! hh
  let G := fun y : ℝ => (√y:ℂ) * waveK t y / (y:ℂ)^2
  have hc : ContinuousOn G (Ioi 0) := by
    have hk : ContinuousOn (waveK t) (Ioi 0) :=
      fun _ hy => (waveK_cont _ hy).continuousWithinAt
    exact ((by fun_prop : ContinuousOn (fun y : ℝ => (√y:ℂ)) (Ioi 0)).mul hk).div
      (by fun_prop) fun y hy => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hy))
  have he (F : Test) : (∫ y in Ioi (0:ℝ), F y * G y) = 0 := by
    simp only [G,← mul_div_assoc,← mul_assoc]
    exact hh F
  have hz (y : ℝ) (hy : 0 < y) : waveK t y = 0 := by
    have hu := vanishing_height_test hc he y hy
    have hh' : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hs : (√y:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hy).ne'
    simpa [G,div_eq_zero_iff,hs,hh'] using hu
  apply (Explicit.factor_facts (δ:=0) le_rfl t (s:=1) (by simp)).1
  rw [← (mode_mellin (δ:=0) le_rfl t (s:=1) (by simp)).2]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have hv := hz y hy
  unfold waveK at hv
  simp [mode,hv]

#print axioms detects



variable {b : HilbertBasis ℕ ℂ levelCusp} {s : Spectrum}

lemma hat_limit (hf : FirstModes s b)
    (hl : ∀ u, 1 ≤ FirstBound.constant * ‖s.first u‖) (F : Test) :
    Tendsto (fun u => ‖hat F (s.t u)‖^2) atTop (𝓝 0) := by
  let v := (packetVector F 1).ofLp.1
  have hh := (b.orthonormal.inner_products_summable v).tendsto_atTop_zero
  have he : Tendsto (fun u => FirstBound.constant^2 * ‖⟪b u,v⟫_ℂ‖^2) atTop (𝓝 0) :=
    by simpa using hh.const_mul (FirstBound.constant^2)
  refine squeeze_zero (fun _ => sq_nonneg _) (fun u => ?_) he
  unfold v
  rw [hf.probe_eq F zero_lt_one,modeIntegral_eq _ zero_lt_one,Maass.Kuz.eig,if_pos rfl,
    mul_one,norm_mul,Complex.norm_conj,mul_pow,← mul_assoc,← mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (hl u))

theorem escapes (hf : FirstModes s b) (hn : ∀ u, 0 ≤ s.t u)
    (hl : ∀ u, 1 ≤ FirstBound.constant * ‖s.first u‖) :
    Tendsto s.t atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  by_contra hh
  have hfreq : ∃ᶠ u in atTop, s.t u ∈ Icc (0:ℝ) B := by
    intro hnone
    apply hh
    filter_upwards [hnone] with u hu
    exact le_of_not_gt fun h => hu ⟨hn u,h.le⟩
  obtain ⟨t,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq' hfreq
  obtain ⟨F,hF⟩ := detects t
  have h1 := (hat_limit hf hl F).comp hφ.tendsto_atTop
  have h2 := (((continuous_hat F).continuousAt.tendsto.comp ht).norm).pow 2
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hF)) (tendsto_nhds_unique h2 h1)

#print axioms escapes

end Escape

end Maass.Kuz
