import Maass.CuspLift

import Maass.GaussianCommutation

/-!
# Preservation of the level-one cusp space

After centring the logarithmic coordinates at the horizontal variable
the Gaussian is independent of this variable. The inner average of the
translated lift vanishes on almost every horizontal line.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Set Filter Topology
open scoped UpperHalfPlane ENNReal ComplexConjugate InnerProductSpace
namespace Maass.Kuz
namespace Hyperbolic
open Automorphic HorizontalL2

lemma cusp_log {v : Surface} (hv : v ∈ levelCusp) :
    ∀ᵐ p : Plane, (∫ x, lift v (exp p.1,x) ∂μ) = 0 := by
  have hh : ∀ᵐ z ∂LogArea.half, 0 < z.1 → (∫ x, lift v (z.1,x) ∂μ) = 0 := by
    rw [LogArea.half,ae_withDensity_iff jac_meas]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_of_ae (s:=Ioi (0:ℝ)) (cusp_mean hv))] with z hz
    exact fun _ => hz
  have h : MeasurePreserving (xy ∘ LogArea.chart 0) LogArea.logArea LogArea.half :=
    ⟨xy_meas.comp (LogArea.meas 0),LogArea.log_image 0⟩
  have he := h.quasiMeasurePreserving.ae hh
  rw [LogArea.logArea,ae_withDensity_iff LogArea.jacLog_meas] at he
  filter_upwards [he] with p hp
  simp only [Function.comp_apply,LogArea.coords] at hp
  exact hp (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' (exp_pos _)

def absIntegral (u : ℝ) (v : Surface) (z : ℍ) := ∫ w, ‖kernelTerm u v z w‖

lemma abs_cont (u : ℝ) (v : Surface) : Continuous (absIntegral u v) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨g,hg,hh⟩ := local_bound u v z
  apply continuousAt_of_dominated (F:=fun y w => ‖kernelTerm u v y w‖)
    (Eventually.of_forall fun y => (section_meas u v y).norm.aestronglyMeasurable) _ hg
  · filter_upwards with w
    exact ((Complex.continuous_ofReal.comp
      ((K_cont u).comp (continuous_id.prodMk (continuous_const (y:=w))))).mul
        (continuous_const (y:=up v w))).norm.continuousAt
  simpa only [norm_norm] using hh




def row (u t : ℝ) (v : Surface) (x : ℝ) (p : Plane) :=
  (Radial.density u t p.1 p.2:ℂ) * lift v (exp p.1,x+p.2)

def centre (t x : ℝ) := LogArea.chart x (t,0)

lemma centre_xy (t x : ℝ) : xy (centre t x) = (exp t,x) := by simp [centre, LogArea.coords]

lemma centre_cont (t : ℝ) : Continuous (centre t) := by
  have he : centre t = fun x => toUpper (exp t,x) := by
    ext1 x
    rw [← centre_xy,toUpper_xy]
  rw [he]
  exact toUpper_cont.comp_continuous (by fun_prop) (fun x => ⟨exp_pos _,mem_univ _⟩)

lemma row_eq (u t : ℝ) (v : Surface) (x : ℝ) (p : Plane) :
    exp (-p.1) • kernelTerm u v (centre t x) (LogArea.chart x p) = row u t v x p := by
  have hr : (centre t x).re = x := congrArg Prod.snd (centre_xy t x)
  have hi : (centre t x).im = exp t := congrArg Prod.fst (centre_xy t x)
  have h := coord_term u (centre t x) p (up v (LogArea.chart x p))
  rw [hr,hi,log_exp] at h
  rw [kernelTerm,h,row,← lift_xy,LogArea.coords]

lemma row_abs (u t : ℝ) (v : Surface) (x : ℝ) :
    (∫ p, ‖row u t v x p‖) = absIntegral u v (centre t x) := by
  rw [absIntegral,LogArea.integral x]
  apply integral_congr_ae
  filter_upwards with p
  rw [← row_eq,Complex.real_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,smul_eq_mul]

lemma row_meas (u t : ℝ) (v : Surface) : Measurable (Function.uncurry (row u t v)) := by
  have h : Measurable (fun p : ℝ × Plane => (exp p.2.1,p.1+p.2.2)) := by fun_prop
  exact (Complex.continuous_ofReal.measurable.comp
    ((Radial.density_cont u t).measurable.comp measurable_snd)).mul ((lift_meas v).comp h)



theorem row_int (u t : ℝ) (v : Surface) :
    Integrable (Function.uncurry (row u t v)) (μ.prod volume) := by
  apply (integrable_prod_iff (row_meas u t v).aestronglyMeasurable).mpr
  constructor
  · filter_upwards with x
    have hi := (LogArea.integrable_iff x _).mp (section_int u v (centre t x))
    exact hi.congr (ae_of_all _ (row_eq u t v x))
  · have h := ((abs_cont u v).comp (centre_cont t)).integrableOn_Icc (μ:=volume) (a:=0) (b:=1)
    exact (h.mono_set Ioc_subset_Icc_self).congr_fun
      (fun x _ => (row_abs u t v x).symm) measurableSet_Ioc

theorem smooth_mean (u t : ℝ) {v : Surface} (hv : v ∈ levelCusp) :
    (∫ x, wave u v (exp t,x) ∂μ) = 0 := by
  have he (x : ℝ) : wave u v (exp t,x) = ∫ p, row u t v x p := by
    rw [← centre_xy,wave_xy,smooth,LogArea.integral x]
    exact integral_congr_ae (ae_of_all _ (row_eq u t v x))
  simp_rw [he]
  rw [integral_integral_swap (row_int u t v)]
  apply integral_eq_zero_of_ae
  filter_upwards [cusp_log hv] with p hp
  unfold row
  erw [integral_const_mul,Radial.shift_period (lift_periodic v (exp_pos p.1)) p.2,hp,mul_zero]
  rfl

theorem invariant_cusp (u : ℝ) {v : Surface} (hv : v ∈ levelCusp) :
    operator u v ∈ levelCusp := by
  apply (levelCusp_iff_zero (wave_ae u v)).mpr
  intro y hy
  have h := smooth_mean u (log y) hv
  rw [exp_log hy] at h
  simp only [Wave.coeff,Nat.cast_zero,zero_mul,e,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,one_mul]
  erw [integral_conj (𝕜:=ℂ),h,map_zero]

#print axioms invariant_cusp



def cuspOp (u : ℝ) : levelCusp →L[ℂ] levelCusp :=
  ((operator u).comp levelCusp.subtypeL).codRestrict levelCusp
    (fun v => invariant_cusp u v.property)

theorem cuspSymmetric (u : ℝ) : (cuspOp u).IsSymmetric :=
  fun v w => symmetric u v.val w.val

theorem cuspRegular (u : ℝ) (v : levelCusp) : Tri.HasWave (cuspOp u v) :=
  ⟨wave u v.val,wave_ae u v.val⟩

theorem cuspAction (u : ℝ) : Cancellation.Acts u (cuspOp u) :=
  fun v _ hw => ⟨wave u v.val,wave_ae u v.val,
    fun t => ae_of_all _ (gaussian_formula u hw t)⟩

#print axioms cuspAction
#print axioms cuspSymmetric
#print axioms cuspRegular

end Hyperbolic

end Maass.Kuz
