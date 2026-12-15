import Maass.WindowFactor

/-!
# Shifting the integral for the K-Bessel function

For 0 ≤ b < π/2 the shift replaces y by y cos b in a positive
majorant and gains exp(-b |t|) uniformly for all positive heights.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real
namespace Maass.Kuz
open Maass.Density

def sch (p t : ℝ) (z : ℂ) :=
  Complex.exp (-p * (Complex.exp z + Complex.exp (-z)) - (t:ℂ)*Complex.I*z)

lemma exp_change (g : ℝ → ℂ) {p : ℝ} (hp : 0 < p) :
    (∫ x in Ioi (0:ℝ), g x) = ∫ u : ℝ, (↑(p * exp u):ℂ) * g (p * exp u) := by
  have he := integral_image_eq_integral_abs_deriv_smul (f := fun u => p * exp u)
    (f' := fun u => p * exp u) MeasurableSet.univ
    (fun u _ => ((hasDerivAt_exp u).const_mul p).hasDerivWithinAt)
    (fun _ _ _ _ h => exp_injective (mul_left_cancel₀ hp.ne' h)) g
  have hr : (fun u => p * exp u) '' univ = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨u,_,rfl⟩
      exact mul_pos hp (exp_pos _)
    intro hy
    exact ⟨log (y/p),mem_univ _,by dsimp only; rw [exp_log (div_pos hy hp)];field_simp⟩
  rw [hr,setIntegral_univ] at he
  simpa only [abs_of_pos (mul_pos hp (exp_pos _)),Complex.real_smul] using he

lemma schlafli {p : ℝ} (hp : 0 < p) (t : ℝ) :
    Maass.MellinK.besselK (t*Complex.I) (2*p) = 1/2 * ∫ x : ℝ, sch p t x := by
  have h0 : (p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [Maass.MellinK.besselK,exp_change _ hp,mul_assoc]
  congr 1
  erw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hx : Complex.exp (x:ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hx' : (↑(p * exp x):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hd : (↑(2*p:ℝ):ℂ)^2 / (4 * ↑(p*exp x)) = p * Complex.exp (-(x:ℂ)) := by
    rw [Complex.exp_neg,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_exp]
    push_cast
    field_simp
    ring
  rw [hd,Complex.cpow_sub _ _ hx',Complex.cpow_one,Complex.cpow_neg]
  rw [Complex.cpow_def_of_ne_zero hx',← Complex.ofReal_log (mul_pos hp (exp_pos x)).le,
    Real.log_mul hp.ne' (exp_pos x).ne',Real.log_exp,Complex.ofReal_add]
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,show (2:ℂ)*p/2 = p by ring,
    Complex.cpow_def_of_ne_zero h0,← Complex.ofReal_log hp.le]
  rw [show (↑(p*exp x):ℂ) * (_ * _) =
      Complex.exp (-↑(p*exp x) - p * Complex.exp (-(x:ℂ))) *
        (Complex.exp ((↑(log p) + x) * (t*Complex.I)))⁻¹ by field_simp]
  rw [← Complex.exp_neg,← Complex.exp_add,← Complex.exp_add,sch,
    Complex.ofReal_mul,Complex.ofReal_exp]
  congr 1
  ring

lemma sch_norm (p t x y : ℝ) :
    ‖line (sch p t) y x‖ =
      exp (-(p*cos y)*(exp x + exp (-x)) + t*y) := by
  rw [line,sch,Complex.norm_exp]
  congr 1
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,Complex.exp_re,zero_add,neg_zero,zero_mul,sub_zero,add_zero,Real.cos_neg]
  ring


lemma two_cosh (x : ℝ) : x^2 / 4 ≤ exp x + exp (-x) := by
  have h : |x|/2 ≤ exp (|x|/2) := by linarith [Real.add_one_le_exp (|x|/2)]
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow,sq_abs,← exp_nat_mul] at h'
  push_cast at h'
  rw [show (2:ℝ)*(|x|/2) = |x| by ring] at h'
  rcases abs_cases x with hx|hx <;> rw [hx.1] at h' <;>
    linarith [exp_pos x,exp_pos (-x)]

lemma sch_major {b p t x y : ℝ} (hp : 0 < p) (ht : 0 ≤ t)
    (hb : b < π/2) (hy : y ∈ Icc (-b) 0) :
    ‖line (sch p t) y x‖ ≤ exp (-(p*cos b/4)*x^2) := by
  have hb0 : 0 ≤ b := by linarith [hy.1,hy.2]
  have hcos : cos b ≤ cos y := by
    rw [← cos_neg y]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [hy.2]) (by linarith) (by linarith [hy.1])
  have hc : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith,hb⟩
  rw [sch_norm,exp_le_exp]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hcos hp.le) (two_cosh x)
    (by positivity) (mul_nonneg hp.le (hc.le.trans hcos))
  linarith [mul_nonpos_of_nonneg_of_nonpos ht hy.2]

lemma sch_integrable {b p t y : ℝ} (hp : 0 < p) (ht : 0 ≤ t)
    (hb : b < π/2) (hy : y ∈ Icc (-b) 0) : Integrable (line (sch p t) y) := by
  have hc : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith [hy.1,hy.2],hb⟩
  exact (integrable_exp_neg_mul_sq (show 0 < p*cos b/4 by positivity)).mono'
    (by unfold line sch; fun_prop) (ae_of_all _ fun _ => sch_major hp ht hb hy)

lemma sch_tails {b p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t)
    (hb0 : 0 ≤ b) (hb : b < π/2) : tails (sch p t) b := by
  have hc : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith,hb⟩
  let d := p*cos b/4
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_ge_atTop (1/d),eventually_gt_atTop (0:ℝ)] with R hR hr
  intro x hx y hy
  apply (sch_major hp ht hb hy).trans
  change exp (-d*x^2) ≤ _
  rw [neg_mul,exp_neg,one_div]
  apply inv_anti₀ hr
  rw [← sq_abs x,hx]
  have hl := (div_le_iff₀ hd).mp hR
  nlinarith [Real.add_one_le_exp (d*R^2),mul_le_mul_of_nonneg_right hl hr.le]

lemma sch_abs (p t : ℝ) : (∫ x : ℝ, sch p t x) = ∫ x : ℝ, sch p |t| x := by
  rcases abs_cases t with h|h
  · rw [h.1]
  rw [h.1,← integral_neg_eq_self (fun x : ℝ => sch p t x)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [sch,Complex.ofReal_neg,neg_neg]
  congr 1
  ring


lemma wave_integral (t : ℝ) {y : ℝ} (hy : 0 < y) :
    waveK t y = 1/2 * ∫ x : ℝ, sch (π*y) t x := by
  rw [waveK,mul_assoc,schlafli (by positivity)]

lemma sch_pos_integral (p : ℝ) :
    (∫ x : ℝ, exp (-p*(exp x + exp (-x)))) = ‖∫ x : ℝ, sch p 0 x‖ := by
  let f := fun x : ℝ => exp (-p*(exp x + exp (-x)))
  have he (x : ℝ) : sch p 0 x = ↑(f x) := by
    simp [sch,f,Complex.ofReal_exp]
  simp_rw [he]
  rw [integral_complex_ofReal,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg (fun x => (exp_pos _).le))]

theorem wave_bound (t : ℝ) {y b : ℝ} (hy : 0 < y) (hb0 : 0 ≤ b) (hb : b < π/2) :
    ‖waveK t y‖ ≤ exp (-b*|t|) * ‖waveK 0 (y*cos b)‖ := by
  have hc : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith,hb⟩
  have hp : 0 < π*y := by positivity
  have hs := contour hb0 (sch_tails hp (abs_nonneg t) hb0 hb)
    (by unfold sch; fun_prop)
    (sch_integrable hp (abs_nonneg t) hb (by simp [hb0]))
    (sch_integrable hp (abs_nonneg t) hb (by simp [hb0]))
  simp only [line,Complex.ofReal_zero,zero_mul,add_zero] at hs
  rw [wave_integral t hy,sch_abs,hs,wave_integral _ (mul_pos hy hc),
    norm_mul,norm_mul,mul_left_comm (exp _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  rw [← sch_pos_integral,← integral_const_mul]
  exact le_of_eq (integral_congr_ae (ae_of_all _ fun x => by
    change ‖line (sch (π*y) |t|) (-b) x‖ = _
    simp only [sch_norm,cos_neg,← Real.exp_add]
    congr 1
    ring))

lemma wave_joint : Measurable (fun p : ℝ × ℝ => waveK p.2 p.1) := by
  unfold waveK Maass.MellinK.besselK
  apply Measurable.mul
  · fun_prop
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry
  fun_prop

#print axioms wave_bound

end Maass.Kuz
