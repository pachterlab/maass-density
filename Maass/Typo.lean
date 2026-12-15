import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Equation (3.9) of v2, at k = 1, T = 3. The middle denominator
subtracts identical exponentials. This is a sign typo and the subsequent
finite sum is consistent with the corrected negative exponent. -/
open Real Complex
namespace Maass

theorem denominator_zero :
    let z := Complex.exp ((Real.pi:ℂ) * I / (2 * 3))
    z - z = 0 ∧
    (↑(Real.sin (π/2) / Real.sin (π/(2*3))) : ℂ) ≠
      (Complex.exp ((π:ℂ)*I/2) - Complex.exp (-(π:ℂ)*I/2)) / (z - z) := by
  dsimp only
  rw [sub_self, div_zero, show (2:ℝ)*3=6 by norm_num, Real.sin_pi_div_two,
    Real.sin_pi_div_six]
  norm_num

#print axioms Maass.denominator_zero

end Maass
