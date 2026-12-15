import Maass.BesselUniqueness

/-!
# Two derivatives under the Schläfli integral

Use logarithmic height for the differential equation. The powers of
the exponent introduced by differentiation are absorbed by reserving
half of the exponential decay.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter Set Topology
namespace Maass.Kuz
namespace Schlafli

def r (u x : ℝ) := π * exp u * (exp x + exp (-x))
def s (u x : ℝ) := π * exp u * (exp x - exp (-x))

def H (t u x : ℝ) := Complex.exp (-(r u x:ℂ) - (t:ℂ)*Complex.I*x)
def U (t u x : ℝ) := -(r u x:ℂ) * H t u x
def V (t u x : ℝ) := ((r u x:ℂ)^2 - r u x) * H t u x

lemma H_eq (t u x : ℝ) : H t u x = sch (π*exp u) t x := by
  rw [sch_real_line,H,r,neg_mul,Complex.ofReal_neg]

lemma H_norm (t u x : ℝ) : ‖H t u x‖ = exp (-(r u x)) := by
  rw [H,Complex.norm_exp]
  simp

lemma r_pos (u x : ℝ) : 0 < r u x := by unfold r; positivity

lemma r_diff (u x : ℝ) : HasDerivAt (fun y => r y x) (r u x) u :=
  ((hasDerivAt_exp u).const_mul π).mul_const _

lemma first (t u x : ℝ) : HasDerivAt (fun y => H t y x) (U t u x) u := by
  have h := (((r_diff u x).ofReal_comp.neg).sub_const ((t:ℂ)*Complex.I*x)).cexp
  unfold H U
  simpa only [Pi.neg_apply,H,mul_comm] using h

lemma second (t u x : ℝ) : HasDerivAt (fun y => U t y x) (V t u x) u := by
  convert ((r_diff u x).ofReal_comp.neg.mul (first t u x)) using 1
  simp only [V,U,Pi.neg_apply]
  ring

lemma absorb {R : ℝ} (h : 0 ≤ R) :
    (R^2+R)*exp (-R) ≤ 10 * exp (-(R/2)) := by
  have h1 := add_one_le_exp (R/2)
  have h2 := quadratic_le_exp_of_nonneg (show 0 ≤ R/2 by positivity)
  have he : R^2+R ≤ 10*exp (R/2) := by nlinarith
  apply (mul_le_mul_of_nonneg_right he (exp_pos (-R)).le).trans
  rw [mul_assoc,← exp_add,show R/2 + -R = -(R/2) by ring]

lemma major (t u v x : ℝ) (hv : u-1 < v) :
    ‖U t v x‖ ≤ 10 * ‖sch (π*exp (u-1)/2) t x‖ ∧
    ‖V t v x‖ ≤ 10 * ‖sch (π*exp (u-1)/2) t x‖ := by
  have hp := r_pos v x
  have hn : ‖sch (π*exp (u-1)/2) t x‖ =
      exp (-(π*exp (u-1)/2*(exp x + exp (-x)))) := by
    rw [sch_real_line,Complex.norm_exp,neg_mul,Complex.sub_re,Complex.ofReal_re]
    simp
  have he : (r v x ^ 2 + r v x) * exp (-r v x) ≤ 10 * ‖sch (π*exp (u-1)/2) t x‖ := by
    apply (absorb hp.le).trans
    rw [hn,r,div_mul_eq_mul_div]
    gcongr
  rw [U,V,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hp.le,H_norm]
  constructor
  · exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (exp_pos _).le).trans he
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply (norm_sub_le _ _).trans
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]



lemma H_int (t u : ℝ) : Integrable (H t u) := by
  rw [show H t u = fun x : ℝ => sch (π*exp u) t x from funext (H_eq t u)]
  exact sch_line_int (by positivity) _

lemma major_int (t u : ℝ) :
    Integrable (fun x : ℝ => 10 * ‖sch (π*exp (u-1)/2) t x‖) :=
  (sch_line_int (show 0 < π*exp (u-1)/2 by positivity) t).norm.const_mul _

lemma integral_first (t u : ℝ) :
    Integrable (U t u) ∧ HasDerivAt (fun y => ∫ x, H t y x) (∫ x, U t u x) u := by
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=H t) (F':=U t)
    (Ioi_mem_nhds (show u-1 < u by linarith)) _ (H_int t u) _ _ (major_int t u)
  · exact ae_of_all _ fun x v _ => first t v x
  · exact Eventually.of_forall fun v => (H_int t v).1
  · unfold U H r
    fun_prop
  · exact ae_of_all _ fun x v hv => (major t u v x hv).1

lemma integral_second (t u : ℝ) :
    Integrable (V t u) ∧ HasDerivAt (fun y => ∫ x, U t y x) (∫ x, V t u x) u := by
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=U t) (F':=V t)
    (Ioi_mem_nhds (show u-1 < u by linarith)) _ (integral_first t u).1 _ _ (major_int t u)
  · exact ae_of_all _ fun x v _ => second t v x
  · exact Eventually.of_forall fun v => (integral_first t v).1.1
  · unfold V H r
    fun_prop
  · exact ae_of_all _ fun x v hv => (major t u v x hv).2

#print axioms integral_first
#print axioms integral_second

end Schlafli

end Maass.Kuz
