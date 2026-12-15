import Maass.RadialCoefficient

/-!
# The first mode of Gaussian convolution

Use log height and horizontal displacement on the upper half-plane.
The factor exp(-w) in the density converts hyperbolic area to these
coordinates.
-/
noncomputable section
set_option autoImplicit false
open Real Set MeasureTheory Filter Topology
namespace Maass.Kuz
namespace Radial
open HorizontalL2

def convolution (u : ℝ) (f : Plane → ℂ) (t x : ℝ) :=
  ∫ p : Plane, (density u t p.1 p.2:ℂ) * f (exp p.1,x+p.2)

lemma shifted (W : Wave) (u t w d : ℝ) :
    (∫ x, integrand W u t (w,d) x ∂μ) =
      (e d * (gaussian (exp u) (exp t) (exp w) d:ℂ)) *
        ((Gap.mode W 1 w * (√(exp w):ℂ)) / (exp w:ℂ)) := by
  have he (x : ℝ) : integrand W u t (w,d) x = (density u t w d:ℂ) *
      (e (-x) * W (exp w,x+d)) := by unfold integrand; rw [mul_left_comm]
  simp_rw [he]
  erw [integral_const_mul,shift_mode]
  rw [density,Complex.ofReal_div]
  ring

lemma slice (W : Wave) (u t w : ℝ) :
    (∫ d, ∫ x, integrand W u t (w,d) x ∂μ) =
      (√(exp t):ℂ) * applyWeight weight (Gap.mode W 1) u t w := by
  simp_rw [shifted]
  erw [integral_mul_const,horizontal,applyWeight,swap u t w]
  simp only [Complex.ofReal_mul]
  have hs : (↑(√(exp w)):ℂ)^2 = exp w := by
    exact_mod_cast Real.sq_sqrt (exp_pos w).le
  have hn : (exp w:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  field_simp
  ring_nf
  rw [hs]
  ring



variable {W : Wave} {v : Surface}

theorem transform_convolution (hw : ⇑v =ᵐ[quotientArea] W.f) (u t : ℝ) :
    (∫ x, e (-x) * convolution u W.f t x ∂μ) =
      (√(exp t):ℂ) * transform (Gap.mode W 1) u t := by
  have ha := abs_integrable hw u t
  have hp := ha.integral_prod_left
  rw [Measure.volume_eq_prod] at hp
  have he (x : ℝ) : e (-x) * convolution u W.f t x = ∫ p, integrand W u t p x := by
    unfold integrand convolution
    erw [integral_const_mul]
    rfl
  simp_rw [he]
  rw [← integral_integral_swap ha]
  have hf := integral_prod _ hp
  rw [← Measure.volume_eq_prod] at hf
  simp only [Function.uncurry] at hf
  rw [hf]
  simp only [slice,transform]
  erw [integral_const_mul]
  rfl

theorem eigen_convolution (hw : ⇑v =ᵐ[quotientArea] W.f) {χ : ℝ → ℂ}
    (h : ∀ u t, ∀ᵐ x ∂μ, convolution u W.f t x = χ u * W (exp t,x)) :
    Eigen χ (Gap.mode W 1) := by
  intro u t
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (show √(exp t) ≠ 0 by positivity))
  rw [← transform_convolution hw]
  have hi := integral_congr_ae (show (fun x => e (-x) * convolution u W.f t x) =ᵐ[μ]
      fun x => χ u * (e (-x) * W (exp t,x)) by
    filter_upwards [h u t] with x hx
    rw [hx,mul_left_comm])
  rw [hi]
  erw [integral_const_mul,mode_period]
  ring

#print axioms transform_convolution
#print axioms eigen_convolution

end Radial


namespace Joint.Smoothing
open HorizontalL2

/-- The geometric prescription for smoothing a continuous cusp wave. -/
def GaussianAction (s : Smoothing ℝ) : Prop :=
  ∀ u (v : levelCusp) (W : Wave), ⇑v.val =ᵐ[quotientArea] W.f →
    ∃ V : Wave, ⇑(s.op u v).val =ᵐ[quotientArea] V.f ∧
      ∀ t, ∀ᵐ x ∂μ, Radial.convolution u W.f t x = V (exp t,x)

theorem of_gaussian (s : Smoothing ℝ) (h : s.GaussianAction) : Nonempty ModeBasis := by
  apply s.of_transform
  intro v χ _ he W hw
  apply Radial.eigen_convolution hw
  intro u t
  obtain ⟨V,hV,hc⟩ := h u v W hw
  rw [he u] at hV
  have hr : V.f =ᵐ[quotientArea] fun z => χ u * W z := by
    filter_upwards [hw,hV,Lp.coeFn_smul (χ u) v.val] with z hz hv hs
    exact hv.symm.trans (hs.trans (congrArg (χ u * ·) hz))
  filter_upwards [hc t] with x hx
  rw [hx]
  exact quotient_ext (g:=fun z => χ u * W z) V.cont_xy (continuous_const.mul W.cont_xy)
    V.automorphic (fun _ _ => by simp only [W.automorphic]) hr _ (exp_pos t)

#print axioms of_gaussian
end Joint.Smoothing

end Maass.Kuz
