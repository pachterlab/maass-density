import Maass.GaussianAction
import Maass.RadialConvolution

/-!
# Continuity of the Gaussian convolution

A slightly wider Gaussian, centred at a nearby point where the integral
is finite, dominates the integral locally. This gives convergence at all
points and continuity for every square-integrable input.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Set Filter Topology UpperHalfPlane
open scoped UpperHalfPlane ENNReal
namespace Maass.Kuz
namespace Hyperbolic
open Automorphic

lemma cosh_compare {z y : ℍ} (h : dist z y ≤ 2) (w : ℍ) :
    cosh (dist y w) ≤ exp 2 * cosh (dist z w) := by
  have ha : exp (dist y w) ≤ exp 2 * exp (dist z w) := by
    rw [← exp_add,exp_le_exp]
    linarith [dist_triangle y z w,dist_comm z y]
  have hb : exp (-dist y w) ≤ exp 2 * exp (-dist z w) := by
    rw [← exp_add,exp_le_exp]
    linarith [dist_triangle z y w]
  rw [cosh_eq,cosh_eq]
  linarith

lemma compare (u : ℝ) {z y : ℍ} (h : dist z y ≤ 2) (w : ℍ) :
    K u z w ≤ (√(exp u) / √(exp (u-2))) * K (u-2) y w := by
  have hh := mul_le_mul_of_nonneg_left (cosh_compare h w) (exp_pos (u-2)).le
  rw [← mul_assoc,← exp_add,sub_add_cancel] at hh
  rw [K,K,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply exp_le_exp.mpr
  rw [mul_assoc (-2*π),mul_assoc (-2*π)]
  exact mul_le_mul_of_nonpos_left hh (by have := pi_pos; linarith)

lemma local_bound (u : ℝ) (v : Surface) (x : ℍ) :
    ∃ g : ℍ → ℝ, Integrable g ∧
      ∀ᶠ z in 𝓝 x, ∀ᵐ w, ‖kernelTerm u v z w‖ ≤ g w := by
  letI := upper_open_pos
  haveI : (ae (volume.restrict (Metric.ball x 1))).NeBot := ae_restrict_neBot.mpr
    (Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  obtain ⟨y,hy,hi⟩ := ((ae_restrict_mem (Metric.isOpen_ball (x:=x) (ε:=1)).measurableSet).and
    (ae_restrict_of_ae (term_ae (u-2) v))).exists
  let c := √(exp u) / √(exp (u-2))
  refine ⟨_,hi.norm.const_mul c,?_⟩
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with z hz
  have h : dist z y ≤ 2 := by
    rw [Metric.mem_ball] at hy hz
    linarith [dist_triangle z x y,dist_comm x y]
  exact ae_of_all _ fun w => by
    simp only [kernelTerm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (K_pos _ _ _).le]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (compare u h w) (norm_nonneg _)

lemma section_meas (u : ℝ) (v : Surface) (z : ℍ) : Measurable (kernelTerm u v z) :=
  (Complex.continuous_ofReal.measurable.comp (K_section u z).measurable).mul (up_meas v)

theorem section_int (u : ℝ) (v : Surface) (z : ℍ) : Integrable (kernelTerm u v z) := by
  obtain ⟨g,hg,hh⟩ := local_bound u v z
  exact hg.mono' (section_meas u v z).aestronglyMeasurable hh.self_of_nhds

theorem smooth_cont (u : ℝ) (v : Surface) : Continuous (smooth u v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨g,hg,hh⟩ := local_bound u v x
  apply continuousAt_of_dominated (F:=kernelTerm u v)
    (Eventually.of_forall fun z => (section_meas u v z).aestronglyMeasurable) hh hg
  filter_upwards with w
  exact ((Complex.continuous_ofReal.comp
    ((K_cont u).comp (continuous_id.prodMk (continuous_const (y:=w))))).mul
      (continuous_const (y:=up v w))).continuousAt

def toUpper (p : Plane) : ℍ := ofComplex (point p.2 p.1)

lemma toUpper_xy (z : ℍ) : toUpper (xy z) = z := by
  rw [toUpper,point_xy,ofComplex_apply]

lemma xy_toUpper (p : Plane) (h : 0 < p.1) : xy (toUpper p) = p := by
  rw [toUpper,ofComplex_apply_of_im_pos (by simpa using h)]
  exact Prod.ext (im_point _ _) (re_point _ _)

lemma toUpper_cont : ContinuousOn toUpper (Ioi 0 ×ˢ univ) := by
  apply isEmbedding_coe.continuousOn_iff.mpr
  apply (show Continuous (fun p : Plane => point p.2 p.1) by unfold point; fun_prop).continuousOn.congr
  intro p hp
  rw [Function.comp_apply,toUpper,ofComplex_apply_of_im_pos (by simpa using
    (show 0 < p.1 from hp.1))]

def wave (u : ℝ) (v : Surface) : Wave where
  f p := smooth u v (toUpper p)
  cont := (smooth_cont u v).comp_continuousOn toUpper_cont
  invariant i p hp := by
    rw [← xy_toUpper p hp,chart_xy,toUpper_xy,toUpper_xy,smooth_auto]

lemma wave_xy (u : ℝ) (v : Surface) (z : ℍ) :
    wave u v (xy z) = smooth u v z := by
  change smooth u v (toUpper (xy z)) = _
  rw [toUpper_xy]

#print axioms section_int
#print axioms wave

theorem wave_ae (u : ℝ) (v : Surface) :
    ⇑(operator u v) =ᵐ[quotientArea] (wave u v).f := by
  apply (LogArea.embed.ae_map_iff (μ:=domain)).mpr
  filter_upwards [represents u v,proj_domain] with z hz he
  rw [wave_xy]
  simpa only [up,he] using hz

lemma coord_term (u : ℝ) (z : ℍ) (p : Plane) (a : ℂ) :
    exp (-p.1) • ((K u z (LogArea.chart z.re p):ℂ) * a) =
      (Radial.density u (log z.im) p.1 p.2:ℂ) * a := by
  rw [← K_log,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul,mul_assoc]

theorem gaussian_formula (u : ℝ) {v : Surface} {W : Wave}
    (hw : ⇑v =ᵐ[quotientArea] W.f) (t x : ℝ) :
    Radial.convolution u W.f t x = wave u v (exp t,x) := by
  let z := LogArea.chart x (t,0)
  have hz : xy z = (exp t,x) := by simp [z,LogArea.coords]
  have hr : z.re = x := congrArg Prod.snd hz
  have hi : z.im = exp t := congrArg Prod.fst hz
  have he : smooth u v z = ∫ w, (K u z w:ℂ) * W (xy w) := by
    apply integral_congr_ae
    filter_upwards [up_wave hw] with w he
    rw [kernelTerm,he]
    rfl
  rw [← hz,wave_xy,he,LogArea.integral z.re,Radial.convolution]
  apply integral_congr_ae
  filter_upwards with p
  erw [coord_term u z p,LogArea.coords,hr,hi,log_exp]

#print axioms wave_ae
#print axioms gaussian_formula

end Hyperbolic

end Maass.Kuz
