import Maass.CuspContraction

/-!
# A maximum principle for the exceptional Bessel equation

In logarithmic height u the equation is F'' = ((a exp u)² + q) F.
For q nonnegative, comparison with exp(-a exp u) bounds every decaying
solution, including complex scalar multiples.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology
open scoped InnerProductSpace
namespace Maass.Kuz
namespace Gap

lemma nonpositive_second {f g : ℝ → ℝ} {x c : ℝ}
    (h : IsLocalMax f x) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : HasDerivAt g c x) : c ≤ 0 := by
  have he : deriv f = g := funext fun t => (hf t).deriv
  by_contra! hc
  have hd : deriv (deriv f) x > 0 := by rw [he,hg.deriv]; exact hc
  have hm := isLocalMin_of_deriv_deriv_pos hd h.deriv_eq_zero (hf x).continuousAt
  have eq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [h,hm] with y h1 h2
    exact le_antisymm h1 h2
  have hzero := eq.deriv.deriv_eq
  simp only [deriv_const'] at hzero
  exact hd.ne' hzero

lemma maximum {f g : ℝ → ℝ} {x y : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, 0 < f t → ∃ c : ℝ, 0 < c ∧ HasDerivAt g c t)
    (hx : f x ≤ 0) (hxy : x ≤ y) (hy : ∀ b : ℝ, 0 < b → ∀ᶠ t in atTop, f t < b) :
    f y ≤ 0 := by
  by_contra! h
  obtain ⟨z,hz,hz'⟩ := ((eventually_ge_atTop y).and (hy (f y) h)).exists
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc x z).Nonempty from ⟨y,hxy,hz⟩) hc.continuousOn
  have he : f y ≤ f u := hm ⟨hxy,hz⟩
  have hxu : x < u := lt_of_le_of_ne hu.1 (by rintro rfl; linarith)
  have huz : u < z := lt_of_le_of_ne hu.2 (by rintro rfl; linarith)
  obtain ⟨c,hc',hd⟩ := hg u (h.trans_le he)
  exact hc'.not_ge (nonpositive_second (hm.isLocalMax (Icc_mem_nhds hxu huz)) hf hd)

def barrier (a C : ℝ) (u : ℝ) := C * exp (-(a * exp u))

lemma barrier_deriv (a C u : ℝ) :
    HasDerivAt (barrier a C) (-(a * exp u) * barrier a C u) u := by
  unfold barrier
  convert ((((Real.hasDerivAt_exp u).const_mul a).neg).exp).const_mul C using 1
  simp only [Pi.neg_apply]
  ring

lemma barrier_second (a C u : ℝ) :
    HasDerivAt (fun t => -(a * exp t) * barrier a C t)
      (((a * exp u)^2 - a * exp u) * barrier a C u) u := by
  convert (((Real.hasDerivAt_exp u).const_mul a).neg).mul (barrier_deriv a C u) using 1
  simp only [Pi.neg_apply]
  ring



lemma comparison {f g : ℝ → ℝ} {x y a C q : ℝ} (ha : 0 < a) (hq : 0 ≤ q)
    (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (((a*exp t)^2 + q)*f t) t)
    (ht : Tendsto f atTop (𝓝 0)) (hC : 0 ≤ C) (hx : f x ≤ C) (hxy : x ≤ y) :
    f y ≤ C * exp (a*(exp x - exp y)) := by
  let b := C * exp (a*exp x)
  have hb (u : ℝ) : barrier a b u = C * exp (a*(exp x - exp u)) := by
    rw [barrier,show a*(exp x-exp u) = a * exp x + -(a * exp u) by ring,Real.exp_add]
    dsimp [b]
    ring
  have hpos (u : ℝ) : 0 ≤ barrier a b u := by rw [hb]; positivity
  rw [← hb,← sub_nonpos]
  refine maximum (f:=fun t => f t - barrier a b t)
    (g:=fun t => g t - (-(a * exp t) * barrier a b t))
    (fun t => (hf t).sub (barrier_deriv a b t)) ?_ ?_ hxy ?_
  · intro t h
    refine ⟨_,?_,(hg t).sub (barrier_second a b t)⟩
    have hp : 0 < a * exp t := by positivity
    have h1 := hpos t
    have h2 : 0 < f t := by linarith
    nlinarith [mul_pos (sq_pos_of_pos hp) h,mul_nonneg hq h2.le,mul_nonneg hp.le h1]
  · simpa [hb] using hx
  · intro d hd
    filter_upwards [ht.eventually (gt_mem_nhds hd)] with t h
    exact (sub_le_self _ (hpos t)).trans_lt h

/-- Equation in logarithmic height. The parameter q is minus the
square of the usual real spectral parameter. -/
structure Decaying (F : ℝ → ℂ) (a q : ℝ) : Prop where
  zero : Tendsto F atTop (𝓝 0)
  first : ∀ t, HasDerivAt F (deriv F t) t
  second : ∀ t, HasDerivAt (deriv F) (((a*exp t)^2 + q) • F t) t

theorem Decaying.bound {F : ℝ → ℂ} {a q x y : ℝ} (h : Decaying F a q)
    (ha : 0 < a) (hq : 0 ≤ q) (hxy : x ≤ y) :
    ‖F y‖ ≤ ‖F x‖ * exp (a*(exp x - exp y)) := by
  have hh := comparison (x:=x) (y:=y) (f:=fun t => ⟪F y,F t⟫_ℝ) (g:=fun t => ⟪F y,deriv F t⟫_ℝ)
    (C:=‖F y‖ * ‖F x‖) ha hq
    (by intro t; simpa using (hasDerivAt_const t (F y)).inner ℝ (h.first t))
    (by
      intro t
      have hd := (hasDerivAt_const t (F y)).inner ℝ (h.second t)
      rw [inner_zero_left,add_zero] at hd
      erw [real_inner_smul_right] at hd
      exact hd)
    (by simpa using (tendsto_const_nhds (x:=F y)).inner (𝕜:=ℝ) h.zero)
    (by positivity) ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜:=ℝ) (F y) (F x)))) hxy
  dsimp only at hh
  rw [real_inner_self_eq_norm_sq,pow_two,mul_assoc] at hh
  rcases (norm_nonneg (F y)).eq_or_lt with he|he
  · rw [← he]
    positivity
  exact le_of_mul_le_mul_left hh he

#print axioms Decaying.bound



def mode (W : Wave) (k : ℤ) (u : ℝ) : ℂ :=
  _root_.fourierCoeff (W.circle (exp_pos u)) k / (√(exp u):ℂ)

lemma mode_norm (W : Wave) (k : ℤ) {y : ℝ} (hy : 0 < y) :
    ‖mode W k (log y)‖ = ‖_root_.fourierCoeff (W.circle hy) k‖ / √y := by
  unfold mode
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
  simp only [exp_log hy]

def ModeEquation (W : Wave) (q : ℝ) : Prop :=
  ∀ k : ℤ, k ≠ 0 → Decaying (mode W k) (2*π*k.natAbs) q

lemma ModeEquation.fast {W : Wave} {q : ℝ} (h : ModeEquation W q) (hq : 0 ≤ q) :
    Fast W := by
  intro y hy k hk
  have hy' := half_pos hy
  have hp : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hb := (h k hk).bound (by positivity) hq
    (Real.log_le_log hy' (show y/2 ≤ y by linarith))
  rw [mode_norm W k hy,mode_norm W k hy',exp_log hy',exp_log hy,div_le_iff₀ (by positivity),
    show 2*π*k.natAbs*(y/2-y) = -π*k.natAbs*y by ring,Real.sqrt_div hy.le] at hb
  apply hb.trans
  have hs : 0 < √y := by positivity
  apply le_of_eq
  field_simp

/-- In the normalization λ = 1/4 − q, every nonzero cuspidal
eigenfunction with decaying Fourier modes satisfies λ > 1/4. -/
theorem spectral_gap {v : levelCusp} {W : Wave} {q : ℝ} (hv : v ≠ 0)
    (hw : ⇑v.val =ᵐ[quotientArea] W.f) (h : ModeEquation W q) : q < 0 :=
  lt_of_not_ge fun hq => not_fast hv hw (h.fast hq)

theorem real_parameter {v : levelCusp} {W : Wave} {q : ℝ} (hv : v ≠ 0)
    (hw : ⇑v.val =ᵐ[quotientArea] W.f) (h : ModeEquation W q) :
    ∃ t : ℝ, 0 < t ∧ q = -(t^2) := by
  have hq := spectral_gap hv hw h
  exact ⟨√(-q),Real.sqrt_pos_of_pos (by linarith),by rw [Real.sq_sqrt (by linarith),neg_neg]⟩

#print axioms spectral_gap
#print axioms real_parameter

end Gap

end Maass.Kuz
