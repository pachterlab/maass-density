import Maass.Fourier
import Maass.Reciprocal

/-! # From entire weight data to the spectral window and the zeta weight -/

noncomputable section
set_option autoImplicit false
open Filter Topology Real MeasureTheory
open scoped ContDiff
namespace Maass.Density

/-- Entire factorization at the origin and bounds on the imaginary axis. -/
structure WeightData (h : ℂ → ℂ) (m : ℕ) : Prop where
  even : Function.Even h
  order : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, h z = z^(2*m) * g z
  nonneg : ∀ v : ℝ, 0 ≤ (h (v*Complex.I)).re
  nonzero : ∃ v : ℝ, (h (v*Complex.I)).re ≠ 0
  growth : ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, ‖h (v*Complex.I)‖ ≤ C * exp (π/2*|v|)

variable {h : ℂ → ℂ} {m : ℕ}

lemma smooth_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g) : ContDiff ℝ ∞ g := by
  refine @ContDiff.restrict_scalars ℝ _ ℂ _ _ ℂ _ _ g ∞ ℂ _ _ _ ?_ _ ?_ hg.contDiff
  all_goals exact ⟨fun x y z => by
    change ((x • y : ℂ) * z) = x • (y * z)
    simp [Complex.real_smul,mul_assoc]⟩

/-- The smooth extension of sinh(π v)/v at zero. -/
def quotient (v : ℝ) := π * (dslope Complex.sinh 0 (↑(π*v:ℝ):ℂ)).re

lemma quotient_smooth : ContDiff ℝ ∞ quotient := by
  have hd : Differentiable ℂ (dslope Complex.sinh 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (Filter.univ_mem)).2
      Complex.differentiable_sinh.differentiableOn)
  have hs : ContDiff ℝ ∞ (dslope Complex.sinh 0) := smooth_entire hd
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp (hs.comp
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))))

lemma quotient_ne {v : ℝ} (hv : v ≠ 0) : quotient v = sinh (π*v) / v := by
  unfold quotient
  rw [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr (mul_ne_zero pi_ne_zero hv)),
    slope_def_field,Complex.sinh_zero,sub_zero,sub_zero,← Complex.ofReal_sinh,
    ← Complex.ofReal_div,Complex.ofReal_re]
  field_simp

lemma quotient_pos (v : ℝ) : 0 < quotient v := by
  rcases lt_trichotomy v 0 with hv|rfl|hv
  · rw [quotient_ne hv.ne]
    exact div_pos_of_neg_of_neg (sinh_neg_iff.mpr (mul_neg_of_pos_of_neg pi_pos hv)) hv
  · simp [quotient,dslope_same,Complex.deriv_sinh,pi_pos]
  · rw [quotient_ne hv.ne']
    exact div_pos (sinh_pos_iff.mpr (by positivity)) hv

lemma WeightData.vanishes (a : WeightData h m) (hm : 1 ≤ m) : Vanishes (window h) m := by
  obtain ⟨g,hg,he⟩ := a.order
  let f := fun v : ℝ => (Complex.I^(2*m) * g (v*Complex.I)).re
  have h1 : ContDiff ℝ ∞ f := by
    have hg' : ContDiff ℝ ∞ g := smooth_entire hg
    exact Complex.reCLM.contDiff.comp (contDiff_const.mul
      (hg'.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)))
  refine ⟨fun v => f v / quotient v,h1.div quotient_smooth (fun v => (quotient_pos v).ne'),?_⟩
  intro v
  by_cases hv : v = 0
  · simp [window,hv,zero_pow (by omega : 2*m ≠ 0)]
  have hr : (h (v*Complex.I)).re = v^(2*m) * f v := by
    rw [he,mul_pow,mul_assoc,← Complex.ofReal_pow,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  dsimp only
  rw [window,hr,quotient_ne hv,div_div_eq_mul_div]
  ring

lemma WeightData.nn (a : WeightData h m) (v : ℝ) : 0 ≤ window h v := by
  by_cases hv : v = 0
  · simp [window,hv]
  have h1 : window h v = (h (v*Complex.I)).re / quotient v := by
    rw [window,quotient_ne hv,div_div_eq_mul_div,mul_comm]
  rw [h1]
  exact div_nonneg (a.nonneg v) (quotient_pos v).le



def FastWindow (w : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ v, |w v| * exp |v| * (1+v^2)^4 ≤ A * v^2

lemma sinh_lower (v : ℝ) (hv : 1 ≤ |v|) : exp (π*|v|) ≤ 4*|sinh (π*v)| := by
  have hh : |sinh (π*v)| = sinh (π*|v|) := by
    rcases le_total 0 v with h|h
    · rw [abs_of_nonneg h,abs_of_nonneg (sinh_nonneg_iff.mpr (by positivity))]
    · rw [abs_of_nonpos h,mul_neg,sinh_neg,abs_of_nonpos (sinh_nonpos_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos pi_pos.le h))]
  have ht : 2 ≤ π*|v| := by nlinarith [pi_gt_three]
  have he := exp_le_one_iff.mpr (show -(π*|v|) ≤ 0 by linarith)
  rw [hh,sinh_eq]
  linarith [add_one_le_exp (π*|v|)]

lemma WeightData.fast (a : WeightData h m) (hm : 1 ≤ m) : FastWindow (window h) := by
  obtain ⟨C,hc,hg⟩ := a.growth
  have hπ : 0 < π/2 - 1 := by linarith [pi_gt_three]
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((tendsto_exp_mul_div_rpow_atTop 8 _ hπ).eventually
    (eventually_ge_atTop 1))
  let D := max R 1
  obtain ⟨f,hf,hf'⟩ := a.vanishes hm
  let F := fun x : ℝ => x^(2*m-2) * f x
  have hcont : Continuous F := (continuous_id.pow _).mul hf.continuous
  have he (v : ℝ) : window h v = v^2 * F v := by
    rw [hf',show v^2 * F v = v^(2+(2*m-2))*f v by unfold F; rw [pow_add,mul_assoc]]
    rw [show 2+(2*m-2)=2*m by omega]
  have hfun : Continuous (fun v => |F v| * exp |v| * (1+v^2)^4) := by fun_prop
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-D) D) hfun.continuousOn
  refine ⟨max B (64*C),lt_of_lt_of_le (by positivity) (le_max_right _ _),fun v => ?_⟩
  by_cases hv : |v| ≤ D
  · have hb := (le_abs_self _).trans (hB v (abs_le.mp hv))
    rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (hb.trans (le_max_left B (64*C))) (sq_nonneg v))
  have hv1 : 1 ≤ |v| := (le_max_right _ _).trans (not_le.mp hv).le
  have hv0 : 0 < |v| := lt_of_lt_of_le zero_lt_one hv1
  have h8 : |v|^8 ≤ exp ((π/2-1)*|v|) := by
    have h' := hR |v| ((le_max_left _ _).trans (not_le.mp hv).le)
    norm_num at h'
    exact (one_le_div (by positivity)).mp h'
  have hp : (1+v^2)^4 ≤ 16*|v|^8 := by
    have h' : 1+v^2 ≤ 2*|v|^2 := by nlinarith [sq_abs v]
    exact (pow_le_pow_left₀ (by positivity) h' 4).trans (le_of_eq (by ring))
  have hs : 0 < |sinh (π*v)| := by linarith [exp_pos (π*|v|),sinh_lower v hv1]
  have hh : |(h (v*Complex.I)).re| ≤ C * exp (π/2*|v|) :=
    (Complex.abs_re_le_norm _).trans (hg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right B (64*C)) (sq_nonneg v))
  rw [window,abs_div,abs_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hs]
  calc
    _ ≤ |v| * (C*exp (π/2*|v|)) * exp |v| * (16*exp ((π/2-1)*|v|)) := by
      gcongr
      exact hp.trans (by gcongr)
    _ = 16*C*|v| * exp (π*|v|) := by
      rw [show π*|v| = π/2*|v| + |v| + (π/2-1)*|v| by ring,exp_add,exp_add]
      ring
    _ ≤ 16*C*v^2 * (4*|sinh (π*v)|) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith [sq_abs v]) (by positivity))
        (sinh_lower v hv1) (by positivity) (by positivity)
    _ = _ := by ring


lemma WeightData.admissible (a : WeightData h m) (hm : 1 ≤ m) : Admissible (window h) := by
  obtain ⟨g,hg,he⟩ := a.vanishes hm
  refine ⟨?_,a.nn,?_,?_⟩
  · rw [funext he]
    exact (continuous_id.pow _).mul hg.continuous
  · obtain ⟨v,hv⟩ := a.nonzero
    have h0 : v ≠ 0 := by
      obtain ⟨p,_,hp⟩ := a.order
      intro h'
      exact hv (by simp [h',hp,zero_pow (by omega : 2*m ≠ 0)])
    exact ⟨v,div_ne_zero (mul_ne_zero h0 hv) (sinh_ne_zero.mpr (mul_ne_zero pi_ne_zero h0))⟩
  · obtain ⟨A,ha,hh⟩ := a.fast hm
    refine ⟨A,ha,fun v => (le_div_iff₀ (by positivity)).mpr ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (abs_nonneg _) (one_le_exp_iff.mpr (abs_nonneg v))) (by positivity)) (hh v)

/-- A polylogarithmic majorant for the reciprocal squared on the one-line. -/
theorem reciprocal_polylog :
  ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ,
    (π * ‖riemannZeta (1 + 2 * t * Complex.I)‖^2)⁻¹ ≤ B * (1 + log (1+|t|))^20 :=
  Maass.OneLine.reciprocal_bound

#print axioms reciprocal_polylog

def scaleConst : ℝ := 22^20 * 2

lemma scale_pos : 0 < scaleConst := by unfold scaleConst; positivity

lemma log_scale {T : ℝ} (hT : 1 ≤ T) (hl : 1 ≤ log T) (t : ℝ) :
    (1 + log (1+|t|))^20 ≤ scaleConst * (log T)^20 * (1+(t/T)^2) := by
  have hp : 0 < T := by linarith
  have he : 1 + |t| ≤ T*(1+|t/T|) := by
    rw [abs_div,abs_of_pos hp,mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
    linarith
  have hh := log_le_log (by positivity) he
  rw [log_mul hp.ne' (by positivity)] at hh
  let v := 1+|t/T|
  have hv : 1 ≤ v := by unfold v; simp
  have hv' : 0 < v := by linarith
  have hu : 1 ≤ v^(1/20:ℝ) := one_le_rpow hv (by norm_num)
  have hj : log v ≤ 20 * v^(1/20:ℝ) := by
    convert log_le_rpow_div hv'.le (show (0:ℝ) < 1/20 by norm_num) using 1
    ring
  have h1 : 1 + log (1+|t|) ≤ (22 * v^(1/20:ℝ))*log T := by
    change log _ ≤ log T + log v at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  have h2 : v ≤ 2*(1+(t/T)^2) := by
    unfold v
    nlinarith [sq_abs (t/T),sq_nonneg (|t/T|-1)]
  refine (pow_le_pow_left₀ (by linarith [log_nonneg (show 1 ≤ 1+|t| by simp)]) h1 20).trans ?_
  rw [mul_pow,mul_pow,← rpow_mul_natCast hv'.le,
    show (1/20:ℝ)*(↑(20:ℕ):ℝ) = 1 by norm_num,rpow_one]
  unfold scaleConst
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity :
    (0:ℝ) ≤ 22^20)) (by positivity : 0 ≤ log T^20)).trans_eq (by ring)

lemma zeta_weight_measurable {w : ℝ → ℝ} (hw : Continuous w) (T : ℝ) :
    AEStronglyMeasurable (zetaWeight w T) volume := by
  have hm : Measurable riemannZeta := measurable_of_continuousOn_compl_singleton 1
    (fun z hz => (differentiableAt_riemannZeta hz).continuousAt.continuousWithinAt)
  unfold zetaWeight
  apply Measurable.aestronglyMeasurable
  fun_prop

lemma zeta_control {w : ℝ → ℝ} (hw : FastWindow w) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → 1 ≤ log T → ∀ t : ℝ,
      ‖zetaWeight w T t‖ * exp |t/T| ≤ C * log T ^ 20 * bump (t/T) := by
  obtain ⟨A,ha,hA⟩ := hw
  obtain ⟨B,hb,hB⟩ := reciprocal_polylog
  have hsc := scale_pos
  refine ⟨scaleConst*A*B,by positivity,fun T hT hl t => ?_⟩
  have hs (v : ℝ) : |w v| * exp |v| * (1+v^2) ≤ A*bump v := by
    unfold bump
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc _ (1+v^2),← sq]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+v^2)^2)
    rw [mul_assoc,← pow_add]
    exact (hA v).trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (v^2)]) ha.le)
  rw [zetaWeight,Complex.norm_real,Real.norm_eq_abs,div_eq_mul_inv,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (π * ‖riemannZeta (1+2*t*Complex.I)‖^2)⁻¹)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hB t).trans
    (mul_le_mul_of_nonneg_left (log_scale hT hl t) hb.le)) (abs_nonneg _)) (exp_pos _).le).trans ?_
  apply le_trans _ (le_of_eq (show A*bump (t/T)*(scaleConst*B*log T^20) =
    scaleConst*A*B*log T^20*bump (t/T) by ring))
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (hs (t/T)) (by positivity))


theorem weight_control {w : ℝ → ℝ} (hc : Continuous w) (hw : FastWindow w) :
    WeightControl (zetaWeight w) := by
  obtain ⟨C,hC,h⟩ := zeta_control hw
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop C, eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 27)] with T hct ht hl
  have ht' : 0 < T := by linarith
  have hl' : 1 ≤ log T := by linarith
  have h' := h T ht.le hl'
  refine ⟨zeta_weight_measurable hc T,fun t => ?_,fun t hu => ?_⟩
  · exact le_trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr (abs_nonneg _)))
      (h' t)
  have h1 : C * log T ^ 20 * T^6 ≤ exp |t/T| := by
    calc
      _ ≤ T * T^20 * T^6 := by
        have : log T ≤ T := by linarith [log_le_sub_one_of_pos ht']
        have : 0 < log T := by linarith
        gcongr
      _ = exp (27*log T) := by
        rw [show 27 * log T = (↑(27:ℕ):ℝ) * log T by norm_num,exp_nat_mul,exp_log ht']
        ring
      _ ≤ _ := by
        rw [abs_div,abs_of_pos ht']
        apply exp_le_exp.mpr
        exact le_trans (b := log T ^ 2) (by nlinarith)
          ((le_div_iff₀ ht').mpr (by linarith))
  have h2 : bump (t/T) ≤ T^2 * bump t := by
    unfold bump
    field_simp
    nlinarith
  apply le_of_mul_le_mul_right _ (exp_pos |t/T|)
  refine (h' t).trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h1 (bump_pos t).le)

#print axioms WeightData.admissible
#print axioms weight_control
end Maass.Density
