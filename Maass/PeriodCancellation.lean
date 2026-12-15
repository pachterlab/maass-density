import Maass.RadialConvolution

/-!
# A uniform bound using the vanishing constant term

When integrating a periodic function of mean zero against an even
decreasing weight, subtract an endpoint value on every unit interval.
The differences telescope on each side of the origin.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology MeasureTheory
namespace Maass.Kuz
namespace Cancellation

variable {f : ℝ → ℂ} {k : ℝ → ℝ}

def size (f : ℝ → ℂ) := ∫ x in (0:ℝ)..1, ‖f x‖

lemma size_nonneg (f : ℝ → ℂ) : 0 ≤ size f :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)

lemma block (hp : Function.Periodic f 1) (hf : IntervalIntegrable f volume 0 1)
    (hz : (∫ x in (0:ℝ)..1, f x) = 0) (a l r : ℝ)
    (hi : IntervalIntegrable (fun x => (k x:ℂ) * f x) volume a (a+1))
    (hk : ∀ x ∈ Icc a (a+1), l ≤ k x ∧ k x ≤ r) :
    ‖∫ x in a..a+1, (k x:ℂ) * f x‖ ≤ (r-l) * size f := by
  have h := hp.intervalIntegral_add_eq a 0
  rw [zero_add,hz] at h
  have hh : IntervalIntegrable f volume a (a+1) :=
    hp.intervalIntegrable one_ne_zero (t:=0) (by simpa using hf) _ _
  have hp' : Function.Periodic (fun x => ‖f x‖) 1 := fun x => congrArg norm (hp x)
  have he := hp'.intervalIntegral_add_eq a 0
  rw [zero_add] at he
  have ha : a ≤ a+1 := by linarith
  have hd := hi.sub (hh.const_mul (l:ℂ))
  have hd' := intervalIntegral.norm_integral_le_integral_norm ha
    (f:=fun x => (k x:ℂ) * f x - l * f x) (μ:=volume)
  erw [intervalIntegral.integral_sub hi (hh.const_mul (l:ℂ)),intervalIntegral.integral_const_mul,
    h,mul_zero,sub_zero] at hd'
  refine hd'.trans ?_
  rw [size,← he,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ha hd.norm (hh.norm.const_mul _)
  intro x hx
  rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (hk x hx).1)]
  exact mul_le_mul_of_nonneg_right (sub_le_sub (hk x hx).2 le_rfl) (norm_nonneg _)



lemma symmetric_block (hp : Function.Periodic f 1) (hf : IntervalIntegrable f volume 0 1)
    (hz : (∫ x in (0:ℝ)..1, f x) = 0)
    (hi : Integrable (fun x => (k x:ℂ) * f x))
    (hk : ∀ x y, |x| ≤ |y| → k y ≤ k x) (n : ℕ) :
    ‖∫ x in -(n:ℝ)..n, (k x:ℂ) * f x‖ ≤ 2 * (k 0 - k n) * size f := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have hn : 0 ≤ (n:ℝ) := by positivity
    have hr := block hp hf hz n (k (n+1)) (k n) (hi.intervalIntegrable) (by
      intro x hx
      have hx' : 0 ≤ x := hn.trans hx.1
      exact ⟨hk x _ (by rw [abs_of_nonneg hx',abs_of_nonneg (by positivity : (0:ℝ) ≤ n+1)]; exact hx.2),
        hk _ x (by rw [abs_of_nonneg hx',abs_of_nonneg hn]; exact hx.1)⟩)
    have hl := block hp hf hz (-(n+1)) (k (n+1)) (k n) (hi.intervalIntegrable) (by
      intro x hx
      have hx' : x ≤ 0 := by linarith [hx.2]
      rw [show -(↑n+1:ℝ)+1 = -n by ring] at hx
      exact ⟨hk x _ (by rw [abs_of_nonpos hx',abs_of_nonneg (by positivity : (0:ℝ) ≤ n+1)]; linarith [hx.1]),
        hk _ x (by rw [abs_of_nonpos hx',abs_of_nonneg hn]; linarith [hx.2])⟩)
    rw [show -(↑n+1:ℝ)+1 = -n by ring] at hl
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=(n:ℝ))) hi.intervalIntegrable,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi.intervalIntegrable (b:=-(n:ℝ))) hi.intervalIntegrable]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((norm_add_le _ _).trans (add_le_add hl ih)) hr).trans
    exact le_of_eq (by ring)



theorem cancellation (hp : Function.Periodic f 1) (hf : IntervalIntegrable f volume 0 1)
    (hz : (∫ x in (0:ℝ)..1, f x) = 0)
    (hi : Integrable (fun x => (k x:ℂ) * f x))
    (hk : ∀ x y, |x| ≤ |y| → k y ≤ k x) (hpos : ∀ x, 0 ≤ k x) :
    ‖∫ x, (k x:ℂ) * f x‖ ≤ 2 * k 0 * size f := by
  have ht := intervalIntegral_tendsto_integral hi
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R:=ℝ))) tendsto_natCast_atTop_atTop
  apply le_of_tendsto ht.norm
  exact Eventually.of_forall fun n => (symmetric_block hp hf hz hi hk n).trans
    (mul_le_mul_of_nonneg_right (by linarith [hpos n]) (size_nonneg _))

lemma gaussian_mono {a y z : ℝ} (ha : 0 < a) (hy : 0 < y) (hz : 0 < z)
    (x w : ℝ) (hle : |x| ≤ |w|) : Radial.gaussian a y z w ≤ Radial.gaussian a y z x := by
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg a)
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (mul_neg_of_neg_of_pos (neg_neg_of_pos pi_pos) ha).le
  exact add_le_add_right (div_le_div_of_nonneg_right (sq_le_sq.mpr hle) (by positivity)) _

#print axioms cancellation



open HorizontalL2 Radial

lemma shifted_zero {W : Wave} {v : levelCusp} (hw : ⇑v.val =ᵐ[quotientArea] W.f) (w x : ℝ) :
    (∫ d in (0:ℝ)..1, W (exp w,x+d)) = 0 := by
  have hz := (levelCusp_iff_zero hw).mp v.property _ (exp_pos w)
  have hh := congrArg (starRingEnd ℂ) hz
  erw [Wave.coeff,← integral_conj (𝕜:=ℂ)] at hh
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [add_comm x]
  rw [shift_period (W.periodic (exp_pos w)) x]
  simpa [e] using hh

lemma shifted_size (W : Wave) (w x : ℝ) :
    size (fun d => W (exp w,x+d)) = average W w := by
  have hp : Function.Periodic (fun d => ‖W (exp w,d)‖) 1 :=
    fun d => congrArg norm (W.periodic (exp_pos _) d)
  rw [size,intervalIntegral.integral_of_le zero_le_one]
  simp_rw [add_comm x]
  exact shift_period hp x

lemma slice_bound {W : Wave} {v : levelCusp} (hw : ⇑v.val =ᵐ[quotientArea] W.f)
    (u t w x : ℝ)
    (hi : Integrable (fun d => (Radial.density u t w d:ℂ) * W (exp w,x+d))) :
    ‖∫ d, (Radial.density u t w d:ℂ) * W (exp w,x+d)‖ ≤
      2 * Radial.density u t w 0 * average W w := by
  have hp : Function.Periodic (fun d => W (exp w,x+d)) 1 := by
    intro a
    dsimp only
    rw [← add_assoc]
    exact W.periodic (exp_pos w) _
  have hc : Continuous (fun d => W (exp w,x+d)) :=
    (W.horizontal (exp_pos _)).comp (continuous_const.add continuous_id)
  rw [← shifted_size W w x]
  refine cancellation hp (hc.intervalIntegrable _ _) (shifted_zero hw _ _) hi
    (fun a b hab => ?_) (fun _ => (density_pos _ _ _ _).le)
  exact div_le_div_of_nonneg_right
    (gaussian_mono (exp_pos u) (exp_pos t) (exp_pos w) a b hab) (exp_pos w).le

#print axioms slice_bound

end Cancellation

end Maass.Kuz
