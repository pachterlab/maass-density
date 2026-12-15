import Maass.KLExpansion

/-!
# A uniform bound for one branch of the K integral

The translation x ↦ x + log p isolates the power of the height p.
We reserve half of the real exponential for decay at infinity.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate
namespace Maass.Kuz
open Maass.Density

private lemma exp_budget {c v : ℝ} (hc : 0 < c) (hv : v ∈ Icc (1/2:ℝ) 1) (u : ℝ) :
    v*u + |u|/2 ≤ c*exp u + 4/c := by
  rcases le_total u 0 with hu|hu
  · rw [abs_of_nonpos hu]
    exact (show v*u + -u/2 ≤ 0 by nlinarith [hv.1]).trans (by positivity)
  rw [abs_of_nonneg hu]
  have h : u/2 ≤ exp (u/2) := by linarith [Real.add_one_le_exp (u/2)]
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow,← exp_nat_mul] at h'
  push_cast at h'
  rw [show (2:ℝ)*(u/2) = u by ring] at h'
  have h1 : 2*u ≤ c*(u^2/4) + 4/c := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hc]
    linarith [sq_nonneg (c*u - 4)]
  linarith [mul_le_mul_of_nonneg_right hv.2 hu,mul_le_mul_of_nonneg_left h' hc.le]

def branchWeight (b p v : ℝ) :=
  exp (4/(cos b/2)) * p^(-(1+v)) * exp (-(p*cos b))

lemma flow_end {p b : ℝ} {z : ℂ} (hp : 0 < p) (hz : z.im ∈ Icc (-(1/2:ℝ)) 0)
    (hb0 : 0 ≤ b) (hb : b < π/2) (x : ℝ) :
    ‖line (flow p z) (-b) x‖ ≤ branchWeight b p z.im * exp (-b*z.re) *
      exp (-(1/2)*|x+log p|) := by
  have hc : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith,hb⟩
  have h := exp_budget (show 0 < cos b/2 by positivity)
    (show 1+z.im ∈ Icc (1/2:ℝ) 1 from ⟨by linarith [hz.1],by linarith [hz.2]⟩)
    (x+log p)
  rw [exp_add,exp_log hp] at h
  have he : 2 ≤ exp x + exp (-x) := by
    have H := Real.one_le_cosh x
    rw [cosh_eq] at H
    linarith
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ p*cos b by positivity)
  rw [flow_norm,cos_neg,branchWeight,Real.rpow_def_of_pos hp,← exp_add,← exp_add,
    ← exp_add,← exp_add,exp_le_exp]
  linarith [show 0 < p*cos b*exp (-x) by positivity]

def expMass (d : ℝ) := ∫ x : ℝ, exp (-d*|x|)

lemma expMass_nonneg (d : ℝ) : 0 ≤ expMass d := integral_nonneg (fun _ => (exp_pos _).le)

lemma branchK_bound_pos {p b : ℝ} {z : ℂ} (hp : 0 < p) (hz : z.im ∈ Icc (-(1/2:ℝ)) 0)
    (ht : 0 ≤ z.re) (hb0 : 0 ≤ b) (hb : b < π/2) :
    ‖branchK p z‖ ≤ branchWeight b p z.im * exp (-b*z.re) * expMass (1/2) := by
  rw [branchK_shift hp (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩) ht hb0 hb]
  have hi := (exp_abs_int (show (0:ℝ) < 1/2 by norm_num)).comp_add_right (log p)
  have he := norm_integral_le_of_norm_le
    (hi.const_mul (branchWeight b p z.im * exp (-b*z.re)))
    (ae_of_all _ (flow_end hp hz hb0 hb))
  erw [integral_const_mul,integral_add_right_eq_self (fun x : ℝ => exp (-(1/2)*|x|)) (log p)] at he
  exact he

theorem branchK_bound {p b : ℝ} {z : ℂ} (hp : 0 < p) (hz : z.im ∈ Icc (-(1/2:ℝ)) 0)
    (hb0 : 0 ≤ b) (hb : b < π/2) :
    ‖branchK p z‖ ≤ branchWeight b p z.im * exp (-b*|z.re|) * expMass (1/2) := by
  rcases le_total 0 z.re with ht|ht
  · rw [abs_of_nonneg ht]
    exact branchK_bound_pos hp hz ht hb0 hb
  have he := branchK_bound_pos (z := -conj z) hp (by simpa using hz) (by simpa using ht) hb0 hb
  simpa [branchK_reflect,abs_of_nonpos ht] using he

#print axioms branchK_bound

end Maass.Kuz
