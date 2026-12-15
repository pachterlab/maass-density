import Maass.FubiniK

/-!
# The Laplace integral as a function of hyperbolic distance

For a height profile the integral tends to zero at infinity. Its derivative
has no singular dy/y factor, so synthesis can be inserted there.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate
namespace Maass.Kuz
open Maass.Density

def abelTerm (F : ℝ → ℂ) (x y : ℝ) :=
  conj (F y) / (y*↑(√y):ℂ) * ↑(exp (-(2*π*cosh x)*y))

def abelK (F : ℝ → ℂ) (x : ℝ) := ∫ y in Ioi (0:ℝ), abelTerm F x y

def abelD (F : ℝ → ℂ) (x y : ℝ) :=
  conj (F y) / (√y:ℂ) * ↑(-(2*π*sinh x) * exp (-(2*π*cosh x)*y))

lemma abel_deriv (F : ℝ → ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun v => abelTerm F v y) (abelD F x y) x := by
  have h := ((((Real.hasDerivAt_cosh x).const_mul (2*π)).neg.mul_const y).exp).ofReal_comp
  have hn : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hn' : (↑(√y):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  convert h.const_mul (conj (F y) / (y*↑(√y):ℂ)) using 1
  unfold abelD
  simp only [Pi.neg_apply]
  push_cast
  field_simp

lemma abel_major {s : ℝ} (hs : -1 < s) (C : ℝ) :
    Integrable (fun y : ℝ => C * (y^s * exp (-(2*π)*y))) (volume.restrict (Ioi 0)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow hs (le_refl (1:ℝ)) (show 0 < 2*π by positivity)
  simp only [rpow_one] at h
  unfold IntegrableOn at h
  exact h.const_mul _

lemma abel_exp (x : ℝ) {y : ℝ} (hy : 0 < y) :
    exp (-(2*π*cosh x)*y) ≤ exp (-(2*π)*y) := by
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (le_mul_of_one_le_right (by positivity) (one_le_cosh x))) hy.le)

lemma abel_term_bound (F : Profile) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖abelTerm F x y‖ ≤ F.C * (y^(a-(1+1/2)) * exp (-(2*π)*y)) := by
  rw [abelTerm,norm_mul,norm_div,Complex.norm_conj,norm_mul,Complex.norm_real,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hy.le,
    Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg (exp_pos _).le,
    Real.sqrt_eq_rpow,Real.rpow_sub hy,Real.rpow_add hy,rpow_one]
  exact (mul_le_mul (div_le_div_of_nonneg_right (F.small y hy) (by positivity))
    (abel_exp x hy) (exp_pos _).le (by have h := F.pos; positivity)).trans_eq (by ring)

lemma abel_d_bound (F : Profile) {x y C : ℝ} (hy : 0 < y) (hx : |sinh x| ≤ C) :
    ‖abelD F x y‖ ≤ (F.C * (2*π*C)) * (y^(a-1/2) * exp (-(2*π)*y)) := by
  have h := F.pos
  rw [abelD,norm_mul,norm_div,Complex.norm_conj,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_eq_abs,abs_mul,abs_neg,abs_mul,
    abs_of_pos (show 0 < 2*π by positivity),abs_of_pos (exp_pos _),Real.sqrt_eq_rpow,
    Real.rpow_sub hy]
  exact (mul_le_mul (div_le_div_of_nonneg_right (F.small y hy) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity)) (abel_exp x hy)
      (exp_pos _).le (mul_nonneg (by positivity) ((abs_nonneg _).trans hx)))
    (by positivity) (by positivity)).trans_eq (by ring)

lemma abelK_deriv (F : Profile) (x : ℝ) :
    HasDerivAt (abelK F) (∫ y in Ioi (0:ℝ), abelD F x y) x := by
  have hf := F.cont
  let C := |sinh x|+1
  have hn : {v | |sinh v| < C} ∈ 𝓝 x :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (show |sinh x| < C by unfold C; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := abelTerm F) (F' := abelD F)
    hn (.of_forall fun _ => by unfold abelTerm; apply Measurable.aestronglyMeasurable; fun_prop)
    ?_ (by unfold abelD; apply Measurable.aestronglyMeasurable; fun_prop) ?_
    (abel_major (s := a-1/2) (by norm_num [a]) (F.C * (2*π*C))) ?_).2
  · refine (abel_major (s := a-(1+1/2)) (by norm_num [a]) F.C).mono'
      (by unfold abelTerm; apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using abel_term_bound F x hy
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact fun _ hv => abel_d_bound F hy (le_of_lt hv)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact fun v _ => abel_deriv _ v hy

lemma abelK_zero (F : Profile) : Tendsto (abelK F) atTop (𝓝 0) := by
  have hf := F.cont
  have he : Tendsto (fun x => cosh x) atTop atTop := by
    apply tendsto_atTop_mono (f := fun x => exp x/2)
    · intro x
      rw [cosh_eq]
      linarith [exp_pos (-x)]
    exact tendsto_exp_atTop.atTop_div_const (by norm_num)
  have h : Tendsto (abelK F) atTop (𝓝 (∫ _ : ℝ in Ioi 0, (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := abelTerm F)
      (f := fun _ => (0:ℂ)) _ (.of_forall fun _ => by
        unfold abelTerm; apply Measurable.aestronglyMeasurable; fun_prop)
      ?_ (abel_major (s := a-(1+1/2)) (by norm_num [a]) F.C) ?_
    · filter_upwards with x
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using abel_term_bound F x hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h' := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((he.const_mul_atTop (show 0 < 2*π by positivity)).atTop_mul_const (show 0 < y from hy)))
    simpa [Function.comp_def,abelTerm,neg_mul] using
      ((Complex.continuous_ofReal.tendsto _).comp h').const_mul (conj (F y) / (y*↑(√y):ℂ))
  simpa using h

#print axioms abelK_deriv
#print axioms abelK_zero


lemma abel_joint (F : Profile) :
    Integrable (fun p : ℝ × ℝ => abelTerm F p.2 p.1)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hf := F.cont
  apply (integrable_prod_iff (by unfold abelTerm; apply Measurable.aestronglyMeasurable; fun_prop)).mpr
  have h1 (y : ℝ) (_hy : 0 < y) (x : ℝ) :
      ‖abelTerm F x y‖ = ‖conj (F y) / (y*↑(√y):ℂ)‖ * ‖sch (π*y) 0 x‖ := by
    have hs : ‖sch (π*y) 0 x‖ = exp (-(π*y)*(exp x + exp (-x))) := by
      simpa [line] using sch_norm (π*y) 0 x 0
    rw [abelTerm,norm_mul,hs,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,cosh_eq]
    ring_nf
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hi : Integrable (fun x : ℝ => sch (π*y) 0 x) := by
      have H := sch_integrable (mul_pos pi_pos (show 0 < y from hy)) le_rfl
        (show 0 < π/2 by positivity) (y := 0) (by simp)
      simpa [show line (sch (π*y) 0) 0 = (fun x : ℝ => sch (π*y) 0 x) by ext; simp [line]] using H
    exact (hi.norm.const_mul _).mono' (by unfold abelTerm; apply Measurable.aestronglyMeasurable; fun_prop)
      (ae_of_all _ fun x => (h1 y hy x).le)
  have hi := weighted_int 0
  unfold IntegrableOn at hi
  refine (hi.norm.const_mul (2*F.C)).mono' ?_ ?_
  · apply StronglyMeasurable.aestronglyMeasurable
    apply StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => ‖abelTerm F p.2 p.1‖)
    apply Measurable.stronglyMeasurable
    unfold abelTerm
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp_rw [h1 y hy]
  rw [integral_const_mul]
  have he (x : ℝ) : ‖sch (π*y) 0 x‖ = exp (-(π*y)*(exp x + exp (-x))) := by
    simpa [line] using sch_norm (π*y) 0 x 0
  simp_rw [he]
  rw [sch_pos_integral,norm_div,Complex.norm_conj,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hy.le,Real.norm_of_nonneg (sqrt_nonneg _),weightedK,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hy,wave_integral _ hy,norm_mul,norm_div,norm_one,
    Complex.norm_ofNat,Complex.sub_re,Complex.ofReal_re,Complex.one_re]
  rw [mu,Real.rpow_sub hy,Real.rpow_sub hy,Real.rpow_one,Real.sqrt_eq_rpow]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (F.small y hy)
    (by positivity)) (norm_nonneg _)).trans_eq
  ring

lemma abelK_int (F : Profile) : Integrable (abelK F) := (abel_joint F).integral_prod_right

#print axioms abelK_int

end Maass.Kuz
