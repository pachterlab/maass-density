import Maass.ModeRescaling

/-!
# Macdonald's kernel in logarithmic coordinates

The kernel is symmetric in the three variables. The one-dimensional
Schrödinger operator in either of the first two variables has the same
value on it.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set Filter Topology
namespace Maass.Kuz
namespace Radial

def part (u v w : ℝ) := π * exp (u+v-w)
def phase (u v w : ℝ) := part u v w + part u w v + part v w u
def slope (u v w : ℝ) := part u v w + part u w v - part v w u
def weight (u v w : ℝ) := exp (-phase u v w)
def first (u v w : ℝ) := -slope u v w * weight u v w
def second (u v w : ℝ) := (slope u v w ^ 2 - phase u v w) * weight u v w
def potential (u : ℝ) := (2*π*exp u)^2

lemma part_pos (u v w : ℝ) : 0 < part u v w := by unfold part; positivity
lemma phase_pos (u v w : ℝ) : 0 < phase u v w := by unfold phase part; positivity

lemma weight_eq (u v w : ℝ) :
    weight u v w = macWeight (exp u) (exp v) (exp w) := by
  unfold weight phase part macWeight
  apply congrArg Real.exp
  simp only [exp_sub,exp_add]
  ring

lemma swap_phase (u v w : ℝ) : phase u v w = phase v u w := by
  unfold phase part
  rw [add_comm u v]
  ring

lemma swap (u v w : ℝ) : weight u v w = weight v u w := by
  rw [weight,weight,swap_phase]

lemma square_diff (u v w : ℝ) : slope u v w ^ 2 - slope v u w ^ 2 =
    potential u - potential v := by
  have h (a b : ℝ) : 4 * part a b w * part a w b = potential a := by
    unfold part potential
    rw [mul_assoc, mul_mul_mul_comm π _ π _,← exp_add,
      show a + b - w + (a + w - b) = a + a by ring,exp_add]
    ring
  have he : part u v w = part v u w := by unfold part; rw [add_comm u v]
  rw [← h u v,← h v u,slope,slope,he]
  ring

theorem identity (u v w : ℝ) :
    second u v w - potential u * weight u v w =
    second v u w - potential v * weight v u w := by
  rw [second,second,swap u v,swap_phase u v]
  linear_combination weight v u w * square_diff u v w

lemma derivatives (u v w : ℝ) :
    HasDerivAt (fun t => phase t v w) (slope u v w) u ∧
    HasDerivAt (fun t => slope t v w) (phase u v w) u := by
  have h (a b : ℝ) : HasDerivAt (fun t => part t a b) (part u a b) u := by
    simpa [part] using ((((hasDerivAt_id' u).add_const a).sub_const b).exp.const_mul π)
  have hh : HasDerivAt (fun t => part v w t) (-part v w u) u := by
    simpa [part] using (((hasDerivAt_id' u).const_sub (v+w)).exp.const_mul π)
  constructor
  · simpa [phase,slope,sub_eq_add_neg] using ((h v w).add (h w v)).add hh
  · simpa [phase,slope] using ((h v w).add (h w v)).sub hh

lemma diff (u v w : ℝ) : HasDerivAt (fun t => weight t v w) (first u v w) u := by
  convert (derivatives u v w).1.neg.exp using 1
  simp only [Pi.neg_apply,first,weight,mul_comm]

lemma diff₂ (u v w : ℝ) : HasDerivAt (fun t => first t v w) (second u v w) u := by
  convert (derivatives u v w).2.neg.mul (diff u v w) using 1
  simp only [Pi.neg_apply,second,first]
  ring

#print axioms identity


def tail (d w : ℝ) := exp (-(d * (exp w + exp (-w))))
def rate (b v : ℝ) := min (π*exp (b+v)) (π*exp (b-v)) / 2

lemma rate_pos (b v : ℝ) : 0 < rate b v := by unfold rate; positivity

lemma phase_lower {u b : ℝ} (hub : b ≤ u) (v w : ℝ) :
    rate b v * (exp w + exp (-w)) ≤ phase u v w / 2 := by
  have h1 : (π*exp (b+v)) * exp (-w) ≤ part u v w := by
    rw [part,mul_assoc,← exp_add,sub_eq_add_neg]
    gcongr
  have h2 : (π*exp (b-v)) * exp w ≤ part u w v := by
    rw [part,mul_assoc,← exp_add,show b-v+w=b+w-v by ring]
    gcongr
  have h3 : 2*rate b v ≤ π*exp (b+v) := by rw [rate,mul_div_cancel₀ _ two_ne_zero]; exact min_le_left _ _
  have h4 : 2*rate b v ≤ π*exp (b-v) := by rw [rate,mul_div_cancel₀ _ two_ne_zero]; exact min_le_right _ _
  unfold phase
  linarith [mul_le_mul_of_nonneg_right h3 (exp_pos (-w)).le,
    mul_le_mul_of_nonneg_right h4 (exp_pos w).le,part_pos v w u]

lemma bounds {u b : ℝ} (hub : b ≤ u) (v w : ℝ) :
    ‖weight u v w‖ ≤ tail (rate b v) w ∧
    ‖first u v w‖ ≤ 10 * tail (rate b v) w ∧
    ‖second u v w‖ ≤ 10 * tail (rate b v) w := by
  have hp := phase_pos u v w
  have h := phase_lower hub v w
  have hw : 0 ≤ weight u v w := (exp_pos _).le
  have he : |slope u v w| ≤ phase u v w := by
    apply abs_le.mpr
    unfold phase slope
    constructor <;> linarith [part_pos u v w,part_pos u w v,part_pos v w u]
  have hb : (phase u v w ^ 2 + phase u v w) * weight u v w ≤ 10 * tail (rate b v) w := by
    apply (Schlafli.absorb hp.le).trans
    unfold tail
    gcongr
  rw [Real.norm_of_nonneg hw,first,second,norm_mul,norm_mul,Real.norm_of_nonneg hw,norm_neg]
  refine ⟨?_,(mul_le_mul_of_nonneg_right ?_ hw).trans hb,
    (mul_le_mul_of_nonneg_right ?_ hw).trans hb⟩
  · rw [weight,tail,exp_le_exp]
    linarith
  · exact he.trans (le_add_of_nonneg_left (sq_nonneg _))
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,Real.norm_of_nonneg hp.le,Real.norm_eq_abs]
    gcongr

lemma limit (v w : ℝ) : Tendsto (fun u => weight u v w) atTop (𝓝 0) := by
  have ht : Tendsto (fun u => part u v w) atTop atTop := by
    apply Tendsto.const_mul_atTop pi_pos
    simp only [sub_eq_add_neg]
    exact Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-w)
      (tendsto_atTop_add_const_right _ v tendsto_id))
  have hh : Tendsto (fun u => phase u v w) atTop atTop :=
    tendsto_atTop_mono (fun u => by unfold phase; linarith [part_pos u w v,part_pos v w u]) ht
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh)

#print axioms diff₂
#print axioms bounds

end Radial

end Maass.Kuz
