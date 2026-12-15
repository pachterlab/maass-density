import Maass.FubiniK

/-!
# Splitting the inverse K integral

Integration by parts in the Schläfli variable splits t K into two
entire integrals. Reflection in t then lets us move just one of them
downward. Keeping the factor t inside this identity avoids a pole at zero.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate
namespace Maass.Kuz
open Maass.Density

lemma exp_abs_int {d : ℝ} (hd : 0 < d) :
    Integrable (fun x : ℝ => exp (-d*|x|)) := by
  let f := (Ioi (0:ℝ)).indicator (fun x => exp (-d*x))
  have hf : Integrable f := by
    refine (integrable_indicator_iff measurableSet_Ioi).mpr ?_
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 0)
      (le_refl (1:ℝ)) hd
  apply (hf.add hf.comp_neg).congr
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 from by simp [ae_iff]] with t ht
  rcases ht.lt_or_gt with h|h
  · simp [f,abs_of_neg h,h,not_lt.mpr h.le]
  simp [f,abs_of_pos h,h,not_lt.mpr h.le]

lemma exp_tails {H : ℂ → ℂ} {s C d : ℝ} (hd : 0 < d)
    (h : ∀ y ∈ Icc (-s) 0, ∀ x, ‖line H y x‖ ≤ C * exp (-d*|x|)) : tails H s := by
  filter_upwards [(tendsto_exp_mul_div_rpow_atTop 1 _ hd).eventually
    (eventually_ge_atTop C),eventually_gt_atTop (0:ℝ)] with R hR hr
  intro x hx y hy
  apply (h y hy x).trans
  rw [hx,neg_mul,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hr,one_mul]
  rw [rpow_one] at hR
  exact (le_div_iff₀ hr).mp hR

def flow (p : ℝ) (z u : ℂ) : ℂ :=
  Complex.exp (-p * (Complex.exp u + Complex.exp (-u)) + (1-z*Complex.I)*u)

def branchK (p : ℝ) (z : ℂ) := ∫ x : ℝ, flow p z x

lemma flow_norm (p : ℝ) (z : ℂ) (x y : ℝ) :
    ‖line (flow p z) y x‖ =
      exp (-(p*cos y)*(exp x + exp (-x)) + (1+z.im)*x + z.re*y) := by
  rw [line,flow,Complex.norm_exp]
  congr 1
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.mul_re,Complex.neg_re,
    Complex.neg_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,mul_zero,mul_one,Complex.exp_re,zero_add,
    neg_zero,zero_mul,sub_zero,add_zero,Real.cos_neg]
  ring

lemma flow_bound {p b y : ℝ} {z : ℂ} (hp : 0 < p) (hz : |z.im| ≤ 1)
    (hb : b < π/2) (hy : y ∈ Icc (-b) 0) (ht : z.re*y ≤ 0) (x : ℝ) :
    ‖line (flow p z) y x‖ ≤ exp (9/(p*cos b)) * exp (-1*|x|) := by
  have hc : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith [hy.1,hy.2],hb⟩
  have he : cos b ≤ cos y := by
    rw [← cos_neg y]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [hy.2]) (by linarith [pi_pos]) (by linarith [hy.1])
  have h1 : (1+z.im)*x ≤ 2*|x| := by
    obtain ⟨hu,hv⟩ := abs_le.mp hz
    exact (mul_le_mul_of_nonneg_left (le_abs_self x) (show 0 ≤ 1+z.im by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x))
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left he hp.le) (two_cosh x)
    (by positivity) (mul_nonneg hp.le (hc.le.trans he))
  have h3 : 3*|x| ≤ p*cos b*(x^2/4) + 9/(p*cos b) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    have hs := sq_nonneg (p*cos b*|x| - 6)
    rw [sub_sq,mul_pow,sq_abs] at hs
    linarith
  rw [flow_norm,← exp_add,exp_le_exp]
  linarith

lemma flow_int {p : ℝ} {z : ℂ} (hp : 0 < p) (hz : |z.im| ≤ 1) :
    Integrable (fun x : ℝ => flow p z x) := by
  have h := flow_bound hp hz (show 0 < π/2 by positivity) (y := 0) (by simp) (by simp)
  simp only [line,Complex.ofReal_zero,zero_mul,add_zero] at h
  exact ((exp_abs_int one_pos).const_mul _).mono' (by unfold flow; fun_prop) (ae_of_all _ h)


lemma branchK_diff {p : ℝ} {z : ℂ} (hp : 0 < p) (hz : |z.im| < 1) :
    DifferentiableAt ℂ (branchK p) z := by
  let F := fun w : ℂ => fun x : ℝ => flow p w x
  let D := fun w : ℂ => fun x : ℝ => flow p w x * (-Complex.I*x)
  have hn : {w : ℂ | |w.im| < 1} ∈ 𝓝 z :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hz
  have hd (x : ℝ) (w : ℂ) : HasDerivAt (fun v => F v x) (D w x) w := by
    unfold F D flow
    convert (((((hasDerivAt_id' w).mul_const Complex.I).const_sub 1).mul_const
      (x:ℂ)).const_add (-↑p * (Complex.exp x + Complex.exp (-↑x)))).cexp using 1
    ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    hn (.of_forall (fun _ => by unfold F flow; fun_prop)) (flow_int hp hz.le)
    (by unfold D flow; fun_prop) ?_ ((tail_integral one_pos).const_mul (exp (9/p)))
    (ae_of_all _ fun x w _ => hd x w)).2.differentiableAt
  filter_upwards with x
  intro w hw
  have h := flow_bound hp (le_of_lt (show |w.im| < 1 from hw))
    (show 0 < π/2 by positivity) (y := 0) (by simp) (by simp) x
  simp only [line,Complex.ofReal_zero,zero_mul,add_zero,cos_zero,mul_one] at h
  simp only [D,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    tailFactor]
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (by ring)

lemma branchK_shift {p b : ℝ} {z : ℂ} (hp : 0 < p) (hz : |z.im| ≤ 1) (ht : 0 ≤ z.re)
    (hb0 : 0 ≤ b) (hb : b < π/2) :
    branchK p z = ∫ x : ℝ, line (flow p z) (-b) x := by
  have h (y : ℝ) (hy : y ∈ Icc (-b) 0) :=
    flow_bound hp hz hb hy (mul_nonpos_of_nonneg_of_nonpos ht hy.2)
  have hi (y : ℝ) (hy : y ∈ Icc (-b) 0) : Integrable (line (flow p z) y) :=
    ((exp_abs_int one_pos).const_mul _).mono' (by unfold line flow; fun_prop) (ae_of_all _ (h y hy))
  have hc := contour hb0 (exp_tails one_pos h) (by unfold flow; fun_prop)
    (hi 0 (by simp [hb0])) (hi (-b) (by simp [hb0]))
  simpa only [line,Complex.ofReal_zero,zero_mul,add_zero,branchK] using hc

lemma branchK_reflect (p : ℝ) (z : ℂ) : branchK p (-conj z) = conj (branchK p z) := by
  unfold branchK
  erw [← integral_conj (𝕜 := ℂ) (μ := (volume : Measure ℝ))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [flow,← Complex.exp_conj,map_add,map_sub,map_mul,map_neg,map_one,
    Complex.conj_ofReal,Complex.conj_I]
  ring_nf


lemma sch_derivative (p t x : ℝ) :
    HasDerivAt (fun u : ℝ => sch p t u)
      ((-p:ℂ)*flow p t x + p*flow p (-↑t) (-↑x) - t*Complex.I*sch p t x) x := by
  have h1 : flow p t x = sch p t x * Complex.exp x := by
    rw [sch,flow,← Complex.exp_add]
    congr 1
    ring
  have h2 : flow p (-↑t) (-↑x) = sch p t x * Complex.exp (-↑x) := by
    rw [sch,flow,neg_neg,← Complex.exp_add]
    congr 1
    ring
  rw [h1,h2]
  have h := hasDerivAt_id' (x:ℂ)
  have h' := (((h.cexp.add h.neg.cexp).const_mul (-(p:ℂ))).sub
    (h.const_mul (t*Complex.I))).cexp
  unfold sch
  convert h'.comp_ofReal using 1
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply]
  ring

lemma sch_limit {p : ℝ} (hp : 0 < p) (t : ℝ) (l : Filter ℝ)
    (hl : Tendsto (fun x => exp x + exp (-x)) l atTop) :
    Tendsto (fun x : ℝ => sch p t x) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h (x : ℝ) : ‖sch p t x‖ = exp (-(p*(exp x + exp (-x)))) := by
    simpa [line] using sch_norm p t x 0
  simp_rw [h]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (hl.const_mul_atTop hp))

/-- The identity also holds at t = 0. No division by the spectral parameter occurs. -/
theorem wave_split (t : ℝ) {y : ℝ} (hy : 0 < y) :
    (t:ℂ)*waveK t y = Complex.I*↑(π*y)/2 * (branchK (π*y) t - branchK (π*y) (-↑t)) := by
  rw [wave_integral t hy]
  let p := π*y
  have hp : 0 < p := by unfold p; positivity
  have hf := (flow_int hp (z := ↑t) (by simp)).const_mul (-(p:ℂ))
  have hg := (flow_int hp (z := -↑t) (by simp)).comp_neg.const_mul (p:ℂ)
  have ht : Integrable (fun x : ℝ => sch p t x) := by
    have h := sch_integrable hp (abs_nonneg t) (show 0 < π/2 by positivity)
      (y := 0) (by simp)
    refine h.norm.mono' (by unfold sch; fun_prop) (ae_of_all _ fun x => ?_)
    have hh (s : ℝ) := sch_norm p s x 0
    simpa [line] using (hh t).trans_le (by simpa using (hh |t|).symm.le : _ ≤ ‖line (sch p |t|) 0 x‖)
  have hb := sch_limit hp t atBot (tendsto_exp_atBot.add_atTop
    (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))
  have hu := sch_limit hp t atTop (tendsto_exp_atTop.atTop_add
    (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot))
  have hk := ht.const_mul ((t:ℂ)*Complex.I)
  have he := integral_of_hasDerivAt_of_tendsto (f' := fun x : ℝ =>
      (-p:ℂ)*flow p t x + p*flow p (-↑t) ↑(-x) - t*Complex.I*sch p t x)
    (fun x => by simpa only [Complex.ofReal_neg] using sch_derivative p t x)
    ((hf.add hg).sub hk) hb hu
  erw [integral_sub (hf.add hg) hk,integral_add hf hg,integral_const_mul,
    integral_const_mul,integral_const_mul,sub_zero] at he
  erw [integral_neg_eq_self (fun x : ℝ => flow p (-↑t) x)] at he
  unfold branchK
  change (t:ℂ)*(1/2 * ∫ x : ℝ, sch p t x) = Complex.I*↑p/2 *
    ((∫ x : ℝ, flow p t x) - ∫ x : ℝ, flow p (-↑t) x)
  linear_combination (norm := ring!) Complex.I/2 * he +
    ((t:ℂ)/2 * (∫ x : ℝ, sch p t x)) * Complex.I_sq

#print axioms wave_split

end Maass.Kuz
