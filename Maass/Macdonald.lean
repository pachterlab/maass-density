import Maass.ShiftK

/-!
# Macdonald's product formula for K of imaginary order

Two triangular substitutions in logarithmic coordinates have unit
Jacobian. First combine the two phases by adding the integration
variables. Next translate the other variable to match the two
exponential terms in the Schläfli integral.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set
namespace Maass.Kuz
open Maass.Density

lemma shear_int {f : ℝ → ℝ → ℂ} (h : Integrable (Function.uncurry f))
    (k : ℝ → ℝ) (hg : AEStronglyMeasurable
      (fun p : ℝ × ℝ => f p.1 (p.2+k p.1)) (volume.prod volume)) :
    Integrable (fun p : ℝ × ℝ => f p.1 (p.2+k p.1)) (volume.prod volume) := by
  obtain ⟨hi,hj⟩ := (integrable_prod_iff h.1).mp h
  apply (integrable_prod_iff hg).mpr
  constructor
  · filter_upwards [hi] with x hx using hx.comp_add_right (k x)
  apply hj.congr
  filter_upwards with x
  exact (integral_add_right_eq_self (fun y => ‖f x y‖) (k x)).symm

def macWeight (y z v : ℝ) :=
  exp (-(y/z+z/y)*(π*v) - π*y*z/v)

def macIntegrand (t y z u w : ℝ) :=
  ↑(macWeight y z (exp u)) * sch (π*exp u) t w

def macShift (y z w : ℝ) := log ((y+z*exp w)/(y*z))

lemma sch_real_line (p t u : ℝ) :
    sch p t u = Complex.exp (↑(-p*(exp u + exp (-u)):ℝ) - (t:ℂ)*Complex.I*u) := by
  unfold sch
  push_cast
  rfl

lemma mac_exp {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (u w : ℝ) :
    -(y/z+z/y)*(π*exp u) - π*y*z/exp u - π*exp u*(exp w + exp (-w)) =
    -(π*y)*(exp (u+macShift y z w)+exp (-(u+macShift y z w))) -
      π*z*(exp (w-(u+macShift y z w))+exp (-(w-(u+macShift y z w)))) := by
  rw [macShift,exp_neg,exp_neg,exp_neg,exp_sub,exp_add,exp_log (by positivity)]
  field_simp
  ring

lemma mac_split {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (t u w : ℝ) :
    macIntegrand t y z u w =
      sch (π*y) t ↑(u+macShift y z w) * sch (π*z) t ↑(w-(u+macShift y z w)) := by
  rw [macIntegrand,macWeight,Complex.ofReal_exp,sch_real_line,sch_real_line,sch_real_line,
    ← Complex.exp_add,← Complex.exp_add]
  congr 1
  have h := congrArg Complex.ofReal (mac_exp hy hz u w)
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_mul] at h ⊢
  linear_combination h

lemma sch_line_int {p : ℝ} (hp : 0 < p) (t : ℝ) : Integrable (fun u : ℝ => sch p t u) := by
  have h := sch_integrable hp (abs_nonneg t) (show 0 < π/2 by positivity) (y := 0) (by simp)
  refine h.norm.mono' (by unfold sch; fun_prop) (ae_of_all _ fun x => ?_)
  have hh (s : ℝ) := sch_norm p s x 0
  simpa [line] using (hh t).trans_le
    (by simpa using (hh |t|).symm.le : _ ≤ ‖line (sch p |t|) 0 x‖)

lemma mac_middle {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ => sch (π*y) t p.1 * sch (π*z) t ↑(p.2-p.1))
      (volume.prod volume) := by
  have h := (sch_line_int (mul_pos pi_pos hy) t).mul_prod (sch_line_int (mul_pos pi_pos hz) t)
  simp only [sub_eq_add_neg]
  exact shear_int (f := fun u w : ℝ => sch (π*y) t u * sch (π*z) t w)
    h (fun u => -u) (by unfold sch; fun_prop)

lemma mac_joint {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (t : ℝ) :
    Integrable (Function.uncurry (macIntegrand t y z)) (volume.prod volume) := by
  have h := (mac_middle hy hz t).swap
  have hh := shear_int (f := fun w u : ℝ => sch (π*y) t u * sch (π*z) t ↑(w-u)) h
    (macShift y z) (by unfold sch macShift; apply Measurable.aestronglyMeasurable; fun_prop)
  exact hh.swap.congr (ae_of_all _ fun p => (mac_split hy hz t p.1 p.2).symm)


lemma mac_integral {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (t : ℝ) :
    (∫ u, ∫ w, macIntegrand t y z u w) =
      (∫ u : ℝ, sch (π*y) t u) * ∫ w : ℝ, sch (π*z) t w := by
  rw [integral_integral_swap (mac_joint hy hz t)]
  have h (w : ℝ) :
      (∫ u, macIntegrand t y z u w) =
        ∫ u : ℝ, sch (π*y) t u * sch (π*z) t ↑(w-u) := by
    rw [← integral_add_right_eq_self (fun u : ℝ => sch (π*y) t u * sch (π*z) t ↑(w-u))
      (macShift y z w)]
    exact integral_congr_ae (ae_of_all _ fun u => mac_split hy hz t u w)
  simp_rw [h]
  have hs := integral_integral_swap (f := fun u w : ℝ =>
    sch (π*y) t u * sch (π*z) t ↑(w-u)) (mac_middle hy hz t)
  erw [← hs]
  have h1 (u : ℝ) :
      (∫ w : ℝ, sch (π*y) t u * sch (π*z) t ↑(w-u)) =
      sch (π*y) t u * ∫ w : ℝ, sch (π*z) t w := by
    erw [integral_const_mul,integral_sub_right_eq_self (fun w : ℝ => sch (π*z) t w)]
  simp_rw [h1]
  erw [integral_mul_const]
  rfl

/-- Product formula in the normalization of the positive Fourier modes. -/
theorem macdonald {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (t : ℝ) :
    (∫ v in Ioi (0:ℝ), ↑(macWeight y z v) * waveK t v / (v:ℂ)) =
      2 * waveK t y * waveK t z := by
  have h (u : ℝ) : (∫ w, macIntegrand t y z u w) =
      2 * ↑(macWeight y z (exp u)) * waveK t (exp u) := by
    unfold macIntegrand
    erw [integral_const_mul,wave_integral _ (exp_pos u)]
    ring!
  have he := mac_integral hy hz t
  simp_rw [h] at he
  rw [exp_change _ one_pos,wave_integral _ hy,wave_integral _ hz]
  simp only [one_mul]
  have h' (u : ℝ) : (↑(exp u):ℂ) * (↑(macWeight y z (exp u)) *
      waveK t (exp u) / ↑(exp u)) = 1/2 * (2 * ↑(macWeight y z (exp u)) * waveK t (exp u)) := by
    have hn := Complex.ofReal_ne_zero.mpr (exp_pos u).ne'
    field_simp
  simp_rw [h']
  erw [integral_const_mul,he]
  ring!

#print axioms macdonald

end Maass.Kuz
