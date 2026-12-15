import Maass.ScatteringGrowth

/-!
# Horizontal decay for the zero mode
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology Maass.Contour
namespace Maass.Kuz

lemma damp_norm (ε σ t : ℝ) :
    ‖Complex.exp (ε*(lineArg σ t-1)^2)‖ = exp (ε*((σ-1)^2-t^2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [lineArg,pow_two]

lemma damp_suppression {ε σ t : ℝ} (he : 0 < ε) (hl : 1/2 ≤ σ)
    (hu : σ ≤ 3/2) (ht : (π+1)/ε ≤ |t|) :
    ‖Complex.exp (ε*(lineArg σ t-1)^2)‖ * exp (π*|t|) ≤ exp ε * exp (-|t|) := by
  rw [damp_norm,← exp_add,← exp_add,exp_le_exp]
  have h₁ : (σ-1)^2 ≤ 1 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht) (abs_nonneg t)
  nlinarith [mul_le_mul_of_nonneg_left h₁ he.le,
    show |t| * ε * |t| = ε*t^2 by rw [mul_comm |t| ε,mul_assoc,← sq,sq_abs]]

lemma height_strip {y : ℝ} (hy : 0 < y) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 3/2 → ∀ t : ℝ,
      ‖(y:ℂ)^(1-lineArg σ t)‖ ≤ C := by
  have hc : Continuous (fun x : ℝ => y^(1-x)) := (Real.continuous_const_rpow hy.ne').comp
    (continuous_const.sub continuous_id')
  obtain ⟨C,h⟩ := (isCompact_Icc (a := (1:ℝ)/2) (b := 3/2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 1 C,lt_max_of_lt_left zero_lt_one,fun σ hl hu t => ?_⟩
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.sub_re,Complex.one_re,lineArg_re]
  exact (le_abs_self _).trans ((h σ ⟨hl,hu⟩).trans (le_max_right _ _))

lemma zeroIntegrand_line (G : SmoothHeight) (y ε σ t : ℝ) :
    zeroIntegrand G y ε (lineArg σ t) =
      Complex.exp (ε*(lineArg σ t-1)^2) * G.mellinLine σ t *
      (y:ℂ)^(1-lineArg σ t) * scatterRatio (lineArg σ t) := by
  rw [zeroIntegrand,zeroNumerator,heightTransform_eq,scatterRatio,mul_div_assoc]

lemma edge_bound (G : SmoothHeight) {y ε : ℝ} (hy : 0 < y) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 3/2 → ∀ t : ℝ,
      1 ≤ |t| → (π+1)/ε ≤ |t| →
      ‖zeroIntegrand G y ε (lineArg σ t)‖ ≤ D * exp (-|t|) := by
  obtain ⟨A,hA,ha⟩ := heightTransform_decay G 10
  obtain ⟨B,hB,hb⟩ := scatter_bound
  obtain ⟨C,hC,hc⟩ := height_strip hy
  refine ⟨exp ε*A*C*B,by positivity,fun σ hl hu t ht ht' => ?_⟩
  rw [zeroIntegrand_line,norm_mul,norm_mul,norm_mul]
  have h₁ := ha σ hl (by linarith) t
  have h₂ := hb σ hl hu t ht
  have h₃ := hc σ hl hu t
  calc
    _ ≤ ‖Complex.exp (ε*(lineArg σ t-1)^2)‖ * ‖G.mellinLine σ t‖ *
        C * (B*exp (π*|t|)*(1+|t|)^10) := by gcongr
    _ = ‖Complex.exp (ε*(lineArg σ t-1)^2)‖ * exp (π*|t|) *
        (‖G.mellinLine σ t‖ * (1+|t|)^10) * C * B := by ring
    _ ≤ exp ε * exp (-|t|) * A * C * B := by
      have h₄ := damp_suppression he hl hu ht'
      gcongr
    _ = _ := by ring

theorem edge_limit (G : SmoothHeight) {y ε : ℝ} (hy : 0 < y) (he : 0 < ε)
    (u : ℝ → ℝ) (hu : ∀ T : ℝ, 0 < T → |u T| = T) :
    Tendsto (fun T => HIntegral (zeroIntegrand G y ε) (1/2) (3/2) (u T))
      atTop (𝓝 0) := by
  obtain ⟨D,_,hD⟩ := edge_bound G hy he
  have h : Tendsto (fun T : ℝ => D * exp (-T) * |3/2-1/2|) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul D).mul_const
      (|(3:ℝ)/2-1/2|)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop ((π+1)/ε)] with T hT hT'
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro σ hσ
  rw [uIoc_of_le (by norm_num : (1:ℝ)/2 ≤ 3/2)] at hσ
  have hU := hu T (by linarith)
  simpa only [hU,lineArg] using hD σ hσ.1.le hσ.2 (u T) (by rwa [hU]) (by rwa [hU])

#print axioms edge_limit



def leftMode (G : SmoothHeight) (y t : ℝ) :=
  G.mellinLine (1/2) t * (y:ℂ)^(1-lineArg (1/2) t) * phaseE (-t)

lemma leftMode_int (G : SmoothHeight) {y : ℝ} (hy : 0 < y) : Integrable (leftMode G y) := by
  have hp : Measurable (fun t : ℝ => (y:ℂ)^(1-lineArg (1/2) t)) := by
    unfold lineArg
    fun_prop
  have hh := G.mellinLine_int (1/2)
  refine (hh.norm.mul_const (√y)).mono' ((hh.1.mul hp.aestronglyMeasurable).mul
    (phaseE_meas.comp measurable_neg).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [leftMode,norm_mul,norm_phaseE,mul_one,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.sub_re,Complex.one_re,lineArg_re,show (1:ℝ)-1/2=1/2 by norm_num,sqrt_eq_rpow]

def damped (f : ℝ → ℂ) (σ ε t : ℝ) := Complex.exp (ε*(lineArg σ t-1)^2)*f t

lemma damped_int {f : ℝ → ℂ} (hf : Integrable f) (σ : ℝ) {ε : ℝ} (he : 0 < ε) :
    Integrable (damped f σ ε) := by
  have hm : Continuous (fun t => Complex.exp (ε*(lineArg σ t-1)^2)) := by unfold lineArg; fun_prop
  refine (hf.norm.const_mul (exp (ε*(σ-1)^2))).mono'
    (hm.aestronglyMeasurable.mul hf.1) (ae_of_all _ fun t => ?_)
  rw [damped,norm_mul,damp_norm]
  gcongr
  exact sub_le_self _ (sq_nonneg _)

lemma damped_limit {f : ℝ → ℂ} (hf : Integrable f) (σ : ℝ) :
    Tendsto (fun ε => ∫ t, damped f σ ε t) (𝓝[>] 0) (𝓝 (∫ t, f t)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => exp ((σ-1)^2)*‖f t‖) ?_ ?_ (hf.norm.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (damped_int hf σ hε).1
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with ε hε hε'
    exact ae_of_all _ fun t => by
      rw [damped,norm_mul,damp_norm]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (norm_nonneg _)
      have hp : 0 < ε := hε
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hp.le).trans
        (mul_le_of_le_one_left (sq_nonneg _) (le_of_lt hε'))
  · filter_upwards with t
    simpa [damped] using (show Continuous (fun ε => damped f σ ε t) by
      unfold damped; fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

lemma zero_vertical (G : SmoothHeight) {y ε : ℝ} (he : 0 < ε) {σ : ℝ}
    {f : ℝ → ℂ} (hf : Integrable f)
    (h : ∀ᵐ t : ℝ, zeroIntegrand G y ε (lineArg σ t) = damped f σ ε t) :
    Tendsto (fun T => VIntegral (zeroIntegrand G y ε) σ (-T) T) atTop
      (𝓝 (Complex.I • ∫ t, damped f σ ε t)) := by
  have hi : Integrable (fun t => zeroIntegrand G y ε (lineArg σ t)) :=
    (damped_int hf σ he).congr (Filter.EventuallyEq.symm h)
  have ht := (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).const_smul
    Complex.I
  rw [integral_congr_ae h] at ht
  exact ht


theorem damped_shift (G : SmoothHeight) {y ε : ℝ} (hy : 0 < y) (he : 0 < ε) :
    (∫ t, damped (lineMode G 0 (3/2) y) (3/2) ε t) -
      (∫ t, damped (leftMode G y) (1/2) ε t) = (↑(√(3/π)):ℂ) * pole G.val := by
  have hl := zero_vertical G (y:=y) he (σ:=1/2) (leftMode_int G hy)
    (nonzero_frequency.mono fun t ht => zero_left_line G y ε ht)
  have hr := zero_vertical G (y:=y) he (σ:=3/2)
    (lineMode_int 0 G (σ:=3/2) ⟨by norm_num,fun _ => by norm_num⟩ hy)
    (ae_of_all _ (zero_right_line G y ε))
  have hb := edge_limit G hy he (fun T => -T) (fun T h => by simp [abs_of_pos h])
  have ht := edge_limit G hy he (fun T => T) (fun T h => abs_of_pos h)
  have hlim := ((((hb.sub ht).add hr).sub hl).const_smul (1 / (2*π*Complex.I)))
  have hm : Tendsto (fun T => RectangleIntegral' (zeroIntegrand G y ε)
      (lineArg (1/2) (-T)) (lineArg (3/2) T)) atTop (𝓝 (zeroNumerator G y ε 1)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun T hT =>
      (zero_rectangle G hy ε hT).symm)
  have him : ∀ σ t, (lineArg σ t).im = t := by intros; simp [lineArg]
  simp only [RectangleIntegral',RectangleIntegral,lineArg_re,him] at hm
  have heq := tendsto_nhds_unique hlim hm
  simp only [smul_eq_mul, sub_zero, zero_add] at heq
  rw [← zero_residue G y ε, ← heq]
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp [Complex.I_ne_zero]


theorem zero_shift (G : SmoothHeight) {y : ℝ} (hy : 0 < y) :
    (∫ t, lineMode G 0 (3/2) y t) - (∫ t, leftMode G y t) =
      (↑(√(3/π)):ℂ) * pole G.val := by
  apply tendsto_nhds_unique ((damped_limit (lineMode_int 0 G (σ:=3/2)
    ⟨by norm_num,fun _ => by norm_num⟩ hy) (3/2)).sub (damped_limit (leftMode_int G hy) (1/2)))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (damped_shift G hy he).symm

open scoped ComplexConjugate in
theorem critical_zero (G : SmoothHeight) {y : ℝ} (hy : 0 < y) :
    (incompleteWave G.val).coeff 0 y =
      conj (G.val y + (∫ t, leftMode G y t) + (↑(√(3/π)):ℂ) * pole G.val) := by
  rw [incomplete_mellin 0 G (σ:=3/2) ⟨by norm_num,fun _ => by norm_num⟩ hy,
    if_pos rfl,sub_eq_iff_eq_add.mp (zero_shift G hy),← map_add]
  congr 1
  ring

#print axioms critical_zero

end Maass.Kuz
