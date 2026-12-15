import Maass.RadialWeight

/-!
# Differentiation of the radial integral

Integrability against every positive Schläfli weight suffices. The
bounds are uniform on a half-line in logarithmic height.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set Filter Topology
namespace Maass.Kuz
namespace Radial

structure Admissible (F : ℝ → ℂ) : Prop where
  meas : AEStronglyMeasurable F volume
  bound : ∀ d : ℝ, 0 < d → Integrable (fun w => tail d w * ‖F w‖)

def applyWeight (k : ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℂ) (v u w : ℝ) : ℂ :=
  (k u v w:ℂ) * F w

def transform (F : ℝ → ℂ) (v u : ℝ) := ∫ w, applyWeight weight F v u w

variable {F : ℝ → ℂ}

lemma measurable_apply (h : Admissible F) {k : ℝ → ℝ → ℝ → ℝ} {v u : ℝ}
    (hc : Continuous (k u v)) : AEStronglyMeasurable (applyWeight k F v u) volume :=
  (Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul h.meas

lemma integrable (h : Admissible F) (v u : ℝ) : Integrable (applyWeight weight F v u) := by
  refine (h.bound _ (rate_pos u v)).mono' (measurable_apply h ?_) (ae_of_all _ fun w => ?_)
  · unfold weight phase part
    fun_prop
  rw [applyWeight,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (bounds le_rfl v w).1 (norm_nonneg _)

lemma transform_limit (h : Admissible F) (v : ℝ) : Tendsto (transform F v) atTop (𝓝 0) := by
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (l:=atTop) (F:=applyWeight weight F v) (f:=fun _ => 0)
    (fun w => tail (rate 0 v) w * ‖F w‖)
    (Eventually.of_forall fun u => (integrable h v u).1)
    (by
      filter_upwards [eventually_ge_atTop 0] with u hu
      filter_upwards with w
      rw [applyWeight,norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (bounds hu v w).1 (norm_nonneg _))
    (h.bound _ (rate_pos 0 v))
    (by
      filter_upwards with w
      simpa [applyWeight] using
        ((Complex.continuous_ofReal.tendsto _).comp (limit v w)).mul_const (F w))
  simpa [transform] using ht

lemma integral_diff (h : Admissible F) (v u : ℝ)
    {k k' : ℝ → ℝ → ℝ → ℝ} (hi : Integrable (applyWeight k F v u))
    (hc : ∀ a, Continuous (k a v)) (hc' : Continuous (k' u v))
    (hd : ∀ a b, HasDerivAt (fun t => k t v b) (k' a v b) a)
    (hb : ∀ a, u-1 ≤ a → ∀ w, ‖k' a v w‖ ≤ 10 * tail (rate (u-1) v) w) :
    Integrable (applyWeight k' F v u) ∧
    HasDerivAt (fun a => ∫ w, applyWeight k F v a w) (∫ w, applyWeight k' F v u w) u := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=applyWeight k F v) (F':=applyWeight k' F v) (Ioi_mem_nhds (by linarith : u-1 < u))
    (Eventually.of_forall fun a => measurable_apply h (hc a)) hi (measurable_apply h hc')
    ?_ ((h.bound _ (rate_pos (u-1) v)).const_mul 10) ?_
  · filter_upwards with w
    intro a ha
    rw [applyWeight,norm_mul,Complex.norm_real,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb a (le_of_lt ha) w) (norm_nonneg _)
  · exact ae_of_all _ fun w a _ => (hd a w).ofReal_comp.mul_const _

lemma d1 (h : Admissible F) (v u : ℝ) : Integrable (applyWeight first F v u) ∧
    HasDerivAt (transform F v) (∫ w, applyWeight first F v u w) u :=
  integral_diff h v u (integrable h v u) (by unfold weight phase part; fun_prop)
    (by unfold first slope weight phase part; fun_prop) (fun a => diff a v)
    fun _ ha w => (bounds ha v w).2.1

lemma d2 (h : Admissible F) (v u : ℝ) : Integrable (applyWeight second F v u) ∧
    HasDerivAt (deriv (transform F v)) (∫ w, applyWeight second F v u w) u := by
  rw [show deriv (transform F v) = fun a => ∫ w, applyWeight first F v a w from
    funext fun a => (d1 h v a).2.deriv]
  exact integral_diff h v u (d1 h v u).1 (by unfold first slope weight phase part; fun_prop)
    (by unfold second slope weight phase part; fun_prop) (fun a => diff₂ a v)
    fun _ ha w => (bounds ha v w).2.2

#print axioms transform_limit
#print axioms d2


lemma transform_swap (F : ℝ → ℂ) (v u : ℝ) : transform F v u = transform F u v := by
  simp only [transform,applyWeight,swap u v]

def L (f : ℝ → ℂ) (u : ℝ) := deriv (deriv f) u - (potential u:ℂ) * f u

lemma L_eq (h : Admissible F) (v u : ℝ) :
    L (transform F v) u = ∫ w, ((second u v w - potential u * weight u v w:ℝ):ℂ) * F w := by
  rw [L,(d2 h v u).2.deriv,transform]
  erw [← integral_const_mul,
    ← integral_sub (d2 h v u).1 ((integrable h v u).const_mul _)]
  apply integral_congr_ae
  filter_upwards with w
  simp only [applyWeight,Complex.ofReal_sub,Complex.ofReal_mul,sub_mul,mul_assoc]

theorem L_swap (h : Admissible F) (v u : ℝ) :
    L (transform F v) u = L (transform F u) v := by
  rw [L_eq h,L_eq h]
  simp_rw [identity u v]

#print axioms L_swap

end Radial

end Maass.Kuz
