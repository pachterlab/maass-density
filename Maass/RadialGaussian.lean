import Maass.RadialWeight
import Maass.HeatK

/-!
# The hyperbolic Gaussian in the horizontal variable

The Fourier integral at frequency one gives exactly the weight used in
the radial differential equation, with the square roots of the two
heights accounted for.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace Maass.Kuz
namespace Radial

def gaussian (a y v x : ℝ) : ℝ :=
  √a * exp (-π*a*(y/v+v/y+x^2/(y*v)))

lemma gaussian_split (a y v x : ℝ) :
    gaussian a y v x = (√a * exp (-π*a*(y/v+v/y))) * exp (-(π*a/(y*v))*x^2) := by
  rw [gaussian,mul_assoc (√a),← exp_add]
  congr 2
  ring

variable {a y v : ℝ}

lemma gaussian_int (ha : 0 < a) (hy : 0 < y) (hv : 0 < v) :
    Integrable (gaussian a y v) := by
  simp_rw [show gaussian a y v = fun x => _ from funext (gaussian_split a y v)]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

lemma sqrt_cancel (ha : 0 < a) (hy : 0 < y) (hv : 0 < v) :
    √a * √(π / (π*a/(y*v))) = √y * √v := by
  rw [← Real.sqrt_mul ha.le,← Real.sqrt_mul hy.le]
  congr 1
  field_simp

lemma gaussian_mass (ha : 0 < a) (hy : 0 < y) (hv : 0 < v) :
    (∫ x, gaussian a y v x) = √y * √v * exp (-π*a*(y/v+v/y)) := by
  simp_rw [gaussian_split]
  rw [integral_const_mul,integral_gaussian,mul_right_comm,sqrt_cancel ha hy hv]

theorem gaussian_fourier (ha : 0 < a) (hy : 0 < y) (hv : 0 < v) :
    (∫ x, e x * (gaussian a y v x:ℂ)) = (↑(√y * √v * macWeight y a v):ℂ) := by
  let d := π*a/(y*v)
  have hd : 0 < d := by unfold d; positivity
  have he (x : ℝ) : e x * (gaussian a y v x:ℂ) =
      (↑(√a * exp (-π*a*(y/v+v/y))):ℂ) * (e (1*x) * ↑(exp (-d*x^2))) := by
    rw [gaussian_split,Complex.ofReal_mul (_ * _),one_mul,mul_left_comm]
  simp_rw [he]
  erw [integral_const_mul,gaussian_phase hd,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [mul_mul_mul_comm,show d = π*a/(y*v) from rfl,sqrt_cancel ha hy hv,
    ← exp_add,macWeight]
  congr 2
  field_simp
  ring

theorem horizontal (u t w : ℝ) :
    (∫ x, e x * (gaussian (exp u) (exp t) (exp w) x:ℂ)) =
      (↑(√(exp t) * √(exp w) * weight u t w):ℂ) := by
  rw [gaussian_fourier (exp_pos _) (exp_pos _) (exp_pos _),swap,weight_eq]

#print axioms horizontal
end Radial

end Maass.Kuz
