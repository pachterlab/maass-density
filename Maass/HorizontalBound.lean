import Maass.HeightDecay

/-!
# A bound up to the critical line for positive frequencies

Integration by parts trades the horizontal oscillation for one power
of the spectral parameter. The differentiated profile is bounded by
a multiple of 1/(1+x²) throughout Re s ≥ 1/2.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
namespace Maass.Kuz
open Maass.Density

def horWeight (s : ℂ) (x : ℝ) := (↑(1+x^2:ℝ):ℂ)^(-s)
def horSlope (s : ℂ) (x : ℝ) := -s * (↑(1+x^2:ℝ):ℂ)^(-s-1) * (2*x)
def horFreq (a : ℝ) := 2 * (π:ℂ) * Complex.I * a

variable {s : ℂ} {a : ℝ}

lemma horizontal_weight (s : ℂ) (a x : ℝ) :
    horizontal s a x = e (a*x)*horWeight s x := by
  unfold horizontal horWeight
  rw [one_div,Complex.inv_cpow_eq_ite,if_neg (by
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact pi_pos.ne),Complex.cpow_neg]

lemma horSlope_deriv (s : ℂ) (x : ℝ) :
    HasDerivAt (horWeight s) (horSlope s x) x := by
  have h : (1+(x:ℂ)^2) ∈ Complex.slitPlane := by
    simpa using Complex.ofReal_mem_slitPlane.mpr (by positivity : 0 < 1+x^2)
  have hh := (((hasDerivAt_id' (x:ℂ)).pow 2).const_add 1).cpow_const (c := -s) h
  unfold horWeight
  simpa [horSlope] using hh.comp_ofReal

lemma horSlope_bound (hs : 1/2 ≤ s.re) (x : ℝ) :
    ‖horSlope s x‖ ≤ (2*‖s‖) * bump x := by
  have hp : 0 < 1+x^2 := by positivity
  have he : (1+x^2)^(-s.re-1) * |x| ≤ (1+x^2)⁻¹ := by
    rw [Real.rpow_sub hp,Real.rpow_one,Real.rpow_neg hp.le]
    have hx : |x| ≤ (1+x^2)^s.re := by
      rw [← sqrt_sq_eq_abs]
      exact (sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)).trans
        (by rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le (by nlinarith) hs)
    rw [div_mul_eq_mul_div,div_le_iff₀ hp,inv_mul_cancel₀ hp.ne',inv_mul_eq_div,
      div_le_one (by positivity)]
    exact hx
  simp only [horSlope,norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos hp,
    Complex.sub_re,Complex.neg_re,Complex.one_re,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_ofNat,bump]
  convert mul_le_mul_of_nonneg_left he (show 0 ≤ 2*‖s‖ by positivity) using 1
  ring

lemma horFreq_deriv (a x : ℝ) :
    HasDerivAt (fun x => e (a*x)) (e (a*x) * horFreq a) x := by
  have h : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  simpa [e,horFreq] using ((h.const_mul (a:ℂ)).const_mul (2*(π:ℂ)*Complex.I)).cexp

lemma horFlux (hs : 1/2 ≤ s.re) (a : ℝ) :
    Integrable (fun x => e (a*x) * horSlope s x) ∧
    ‖∫ x, e (a*x) * horSlope s x‖ ≤ 2*‖s‖*π := by
  have he (x : ℝ) : ‖e (a*x) * horSlope s x‖ ≤ 2*‖s‖ * bump x := by
    simpa [norm_mul,e,Complex.norm_exp] using horSlope_bound hs x
  constructor
  · exact (bump_integrable.const_mul _).mono' (by unfold horSlope e; fun_prop)
      (ae_of_all _ he)
  · apply (norm_integral_le_integral_norm _).trans
    rw [← bump_integral,← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (bump_integrable.const_mul _) (ae_of_all _ he)

theorem horizontal_bound (hs : 1/2 < s.re) (ha : 0 < a) :
    ‖∫ x, horizontal s a x‖ ≤ ‖s‖ / a := by
  have hi : Integrable ((fun x => e (a*x)) * horWeight s) := by
    exact (horizontal_int a hs).congr (ae_of_all _ (horizontal_weight s a))
  have hv : Integrable ((fun x => e (a*x) * horFreq a) * horWeight s) := by
    simpa only [Pi.mul_apply,mul_right_comm,Pi.mul_def] using hi.mul_const (horFreq a)
  have ht := horFlux hs.le a
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => e (a*x)) (u' := fun x => e (a*x)*horFreq a)
    (v := horWeight s) (v' := horSlope s)
    (fun x _ => horFreq_deriv a x) (fun x _ => horSlope_deriv s x) ht.1 hv hi
  have hb := ht.2
  dsimp only at he
  erw [he,norm_neg] at hb
  simp_rw [mul_right_comm (e _) (horFreq a),← horizontal_weight,integral_mul_const] at hb
  rw [norm_mul,horFreq,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos pi_pos,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
    Complex.norm_ofNat] at hb
  rw [le_div_iff₀ ha]
  apply le_of_mul_le_mul_right _ (show 0 < 2*π by positivity)
  rw [mul_assoc,mul_comm a,mul_comm ‖s‖,mul_right_comm (2:ℝ) π ‖s‖]
  exact hb



lemma archMode_bound {n : ℕ} (hn : 0 < n) {σ : ℝ} (hs : 1/2 < σ)
    (hu : σ ≤ 1) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖archMode n (lineArg σ t) y‖ ≤ (1+y) * ((1+|t|) / (n*y)) := by
  have hs' : 1/2 < (lineArg σ t).re := by rwa [lineArg_re]
  have ha : 0 < (n:ℝ)*y := by positivity
  have hw : y^(1-σ) ≤ 1+y := by
    rcases le_total y 1 with h|h
    · exact (rpow_le_one hy.le h (by linarith)).trans (by linarith)
    exact (rpow_le_self_of_one_le h (by linarith)).trans (by linarith)
  have hz : ‖lineArg σ t‖ ≤ 1+|t| := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simpa [lineArg,abs_of_pos (show 0 < σ by linarith)] using hu
  rw [← archMode_eq hs' hy,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.sub_re,Complex.one_re,lineArg_re]
  exact mul_le_mul hw ((horizontal_bound hs' ha).trans
    (div_le_div_of_nonneg_right hz ha.le)) (norm_nonneg _) (by positivity)

theorem ramFactor_bound (n : ℕ) (hn : 0 < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 1 → ∀ t : ℝ,
      ‖ramFactor n (2*lineArg σ t)‖ ≤ B * (1+|t|)^10 := by
  obtain ⟨C,hC,h⟩ := reciprocal_strip
  refine ⟨((n.divisors.card:ℝ)+1)*C,by positivity,fun σ hs hu t => ?_⟩
  have hd : ‖∑ d ∈ n.divisors, (d:ℂ)^(1-2*lineArg σ t)‖ ≤ (n.divisors.card:ℝ)+1 := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one))
    have hh (d : ℕ) (hd : d ∈ n.divisors) : ‖(d:ℂ)^(1-2*lineArg σ t)‖ ≤ 1 := by
      have hp : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
      rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      exact rpow_le_one_of_one_le_of_nonpos hp (by simp; linarith)
    simpa using Finset.sum_le_sum hh
  rw [ramFactor,if_neg hn.ne',div_eq_mul_inv,norm_mul,mul_assoc]
  exact mul_le_mul hd (h σ hs hu t) (norm_nonneg _) (by positivity)

theorem lineMode_bound (G : SmoothHeight) {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1/2 < σ → σ ≤ 1 → ∀ y : ℝ, 0 < y → ∀ t : ℝ,
      ‖lineMode G n σ y t‖ ≤ C * (1+y) / (n*y) * bump t := by
  obtain ⟨B,hB,h⟩ := ramFactor_bound n hn
  obtain ⟨A,hA,h'⟩ := heightTransform_decay G 13
  refine ⟨A*B,by positivity,fun σ hs hu y hy t => ?_⟩
  have hv := h' σ hs.le (by linarith) t
  have hd : (1+t^2) ≤ (1+|t|)^2 := by nlinarith [sq_abs t,abs_nonneg t]
  have ht : 0 < 1+|t| := by positivity
  have he : ‖G.mellinLine σ t‖ * (1+|t|)^11 * (1+t^2) ≤ A := by
    apply le_trans _ hv
    rw [mul_assoc,show (13:ℕ) = 11+2 by rfl,pow_add]
    gcongr
  rw [lineMode,eisMode,norm_mul,norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (h σ hs.le hu t)
    (archMode_bound hn hs hu hy t) (norm_nonneg _) (by positivity)) (norm_nonneg _)) ?_
  unfold bump
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = (‖G.mellinLine σ t‖ * (1+|t|)^11 * (1+t^2)) * B * (1+y) / (n*y) := by ring
    _ ≤ _ := by gcongr

#print axioms horizontal_bound
#print axioms lineMode_bound

end Maass.Kuz
