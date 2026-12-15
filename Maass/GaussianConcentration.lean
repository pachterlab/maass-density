import Maass.GaussianCusp

/-!
# Concentration at small hyperbolic distances

Use scales u = log(n+1). Relative to the kernel at u = 0, the mass
outside a ball of radius r decays exponentially faster than the mass
in the ball of radius r/2. No volume formula is required.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Set Filter Topology
open scoped UpperHalfPlane ENNReal
namespace Maass.Kuz
namespace Hyperbolic

def probeScale (n : ℕ) : ℝ := log ((n:ℝ)+1)

def ratio (n : ℕ) (r : ℝ) := √((n:ℝ)+1) * exp (-2*π*n*cosh r)

lemma ratio_pos (n : ℕ) (r : ℝ) : 0 < ratio n r := by unfold ratio; positivity

lemma ratio_anti (n : ℕ) {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) :
    ratio n s ≤ ratio n r := by
  have hc : cosh r ≤ cosh s := cosh_strictMonoOn.monotoneOn hr (hr.trans h) h
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hc
    (by have := pi_pos; exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))))
    (sqrt_nonneg _)

lemma K_ratio (n : ℕ) (z w : ℍ) :
    K (probeScale n) z w = ratio n (dist w z) * K 0 z w := by
  rw [K,K,ratio,probeScale,exp_log (by positivity),exp_zero,sqrt_one,one_mul,
    mul_assoc (√((n:ℝ)+1)),← exp_add,dist_comm w z]
  congr 2
  ring

def innerMass (z : ℍ) (r : ℝ) := ∫ w in Metric.ball z r, K 0 z w

lemma innerMass_pos (z : ℍ) {r : ℝ} (hr : 0 < r) : 0 < innerMass z r := by
  letI := upper_open_pos
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun w => (K_pos 0 z w).le) (K_integrable 0 z).integrableOn).mpr
  apply lt_of_lt_of_le (Metric.isOpen_ball.measure_pos (volume : Measure ℍ)
    (Metric.nonempty_ball.mpr hr : (Metric.ball z r).Nonempty))
  exact measure_mono (fun w hw => ⟨(K_pos 0 z w).ne',hw⟩)

lemma inner_lower (n : ℕ) (z : ℍ) (r : ℝ) :
    ratio n r * innerMass z r ≤ mass (probeScale n) := by
  rw [innerMass,← integral_const_mul,← K_mass _ z]
  apply le_trans _ (setIntegral_le_integral (s:=Metric.ball z r) (K_integrable _ _)
    (ae_of_all _ fun w => (K_pos _ _ w).le))
  apply integral_mono_ae ((K_integrable 0 z).const_mul _).integrableOn
    (K_integrable _ _).integrableOn
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
  rw [K_ratio]
  exact mul_le_mul_of_nonneg_right (ratio_anti n dist_nonneg (Metric.mem_ball.mp hw).le)
    (K_pos _ _ _).le




lemma ratio_decay {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => ratio n r / ratio n (r/2)) atTop (𝓝 0) := by
  have ha : 0 < 2*π*(cosh r - cosh (r/2)) :=
    mul_pos (by positivity) (sub_pos.mpr
      (cosh_strictMonoOn (half_pos hr).le hr.le (half_lt_self hr)))
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop ha)
  refine ht.congr (fun n => ?_)
  rw [Function.comp_apply,ratio,ratio,mul_div_mul_left _ _ (by positivity),← exp_sub]
  congr 1
  ring

lemma concentration (z : ℍ) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ratio n r * B * mass 0 ≤ ε * mass (probeScale n) := by
  have ht : Tendsto (fun n => ratio n r / ratio n (r/2) * (B * mass 0)) atTop (𝓝 0) :=
    by simpa only [zero_mul] using (ratio_decay hr).mul_const (B * mass 0)
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos he
    (innerMass_pos z (half_pos hr))))] with n hn
  change ratio n r / ratio n (r/2) * _ < _ at hn
  rw [div_mul_eq_mul_div,div_lt_iff₀ (ratio_pos _ _)] at hn
  apply le_trans _ (mul_le_mul_of_nonneg_left (inner_lower n z (r/2)) he.le)
  linarith

#print axioms concentration



open Automorphic

def normalized (u : ℝ) (v : Surface) (z : ℍ) := smooth u v z / (mass u:ℂ)

lemma normalized_estimate (u : ℝ) (v : Surface) (z : ℍ) (a : ℂ) {g : ℍ → ℝ}
    (hi : Integrable g) (hb : ∀ᵐ w, K u z w * ‖up v w - a‖ ≤ g w) :
    ‖normalized u v z - a‖ ≤ (∫ w, g w) / mass u := by
  have he : smooth u v z - (mass u:ℂ) * a =
      ∫ w, (kernelTerm u v z w - (K u z w:ℂ) * a) := by
    erw [integral_sub (section_int u v z) ((K_integrable u z).ofReal.mul_const a),
      integral_mul_const,integral_complex_ofReal,K_mass,smooth]
  rw [normalized,div_sub' (Complex.ofReal_ne_zero.mpr (mass_pos u).ne'),
    norm_div,Complex.norm_real,Real.norm_of_nonneg (mass_pos u).le,he]
  apply div_le_div_of_nonneg_right _ (mass_pos u).le
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_ae ((section_int u v z).sub ((K_integrable u z).ofReal.mul_const a)).norm
    hi ?_
  filter_upwards [hb] with w hw
  rw [kernelTerm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (K_pos _ _ _).le]
  exact hw

lemma normalized_le (u : ℝ) {v : Surface} (z : ℍ) {B : ℝ}
    (hb : ∀ᵐ w, ‖up v w‖ ≤ B) : ‖normalized u v z‖ ≤ B := by
  have h := normalized_estimate u v z 0 ((K_integrable u z).mul_const B) (by
    filter_upwards [hb] with w hw
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hw (K_pos _ _ _).le)
  rwa [sub_zero,integral_mul_const,K_mass,mul_div_cancel_left₀ _ (mass_pos u).ne'] at h



theorem approximate {v : Surface} {f : ℍ → ℂ} {z : ℍ} {B : ℝ}
    (hv : up v =ᵐ[volume] f) (hf : ContinuousAt f z) (hb : ∀ w, ‖f w‖ ≤ B) :
    Tendsto (fun n => normalized (probeScale n) v z) atTop (𝓝 (f z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hd : 0 < ε/3 := by positivity
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hf (ε/3) hd
  filter_upwards [concentration z hr hd (B+B)] with n hn
  let u := probeScale n
  have hi := ((K_integrable u z).const_mul (ε/3)).add
    ((K_integrable 0 z).const_mul (ratio n r * (B+B)))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb z)
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (normalized_estimate u v z (f z) hi ?_)
  · simp only [Pi.add_apply]
    rw [integral_add ((K_integrable u z).const_mul _) ((K_integrable 0 z).const_mul _),
      integral_const_mul,integral_const_mul,K_mass,K_mass,div_lt_iff₀ (mass_pos u)]
    change _ ≤ ε/3 * mass u at hn
    linarith [mul_pos hd (mass_pos u)]
  filter_upwards [hv] with w hw
  simp only [hw, Pi.add_apply]
  by_cases hs : dist w z < r
  · apply le_add_of_le_of_nonneg _ (mul_nonneg
      (mul_nonneg (ratio_pos _ _).le (add_nonneg hB hB)) (K_pos _ _ _).le)
    rw [mul_comm (ε/3)]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using (h hs).le)
      (K_pos _ _ _).le
  apply le_add_of_nonneg_of_le (mul_nonneg hd.le (K_pos _ _ _).le)
  have hk : K u z w ≤ ratio n r * K 0 z w := by
    rw [show u = probeScale n from rfl,K_ratio]
    exact mul_le_mul_of_nonneg_right (ratio_anti n hr.le (le_of_not_gt hs)) (K_pos _ _ _).le
  rw [mul_right_comm (ratio n r)]
  exact mul_le_mul hk ((norm_sub_le _ _).trans (add_le_add (hb w) (hb z))) (norm_nonneg _)
    (mul_nonneg (ratio_pos _ _).le (K_pos _ _ _).le)

#print axioms approximate

end Hyperbolic

end Maass.Kuz
