import Maass.ScatteringPole

/-!
# Growth for the damped scattering contour

The completed numerator is bounded on high horizontal segments by
absolute Mellin integrals. Reflection bounds the reciprocal gamma by
an exponential, which suffices in the presence of Gaussian damping.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
namespace Maass.Kuz

lemma bounded_mellin {f : ℝ → ℂ} {a b : ℂ}
    (ha : MellinConvergent f a) (hb : MellinConvergent f b) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a.re ≤ s.re → s.re ≤ b.re → ‖mellin f s‖ ≤ C := by
  let g (s : ℂ) (x : ℝ) := (x:ℂ)^(s-1) • f x
  let w (x : ℝ) := ‖g a x‖ + ‖g b x‖
  have hi : IntegrableOn w (Ioi 0) := ha.norm.add hb.norm
  have hp : 0 ≤ ∫ x in Ioi (0:ℝ), w x :=
    integral_nonneg fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨(∫ x in Ioi (0:ℝ), w x) + 1,by positivity, fun s hs hu => ?_⟩
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one))
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  dsimp only [w]
  rcases le_total x 1 with h|h
  · refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _))
    simp only [g,norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos hx',Complex.sub_re,Complex.one_re]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_ge hx' h (by linarith)) (norm_nonneg _)
  · refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
    simp only [g,norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos hx',Complex.sub_re,Complex.one_re]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le h (by linarith)) (norm_nonneg _)

theorem completed_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 2 → 1 ≤ |w.im| →
      ‖completedRiemannZeta w‖ ≤ C := by
  let P := (HurwitzZeta.hurwitzEvenFEPair 0).toStrongFEPair
  obtain ⟨C,hC,h⟩ := bounded_mellin (P.hasMellin 0).1 (P.hasMellin 1).1
  refine ⟨C / 2+1+1,by positivity,fun w hl hu hi => ?_⟩
  have hb : ‖completedRiemannZeta₀ w‖ ≤ C/2 := by
    change ‖mellin P.f (w/2) / 2‖ ≤ C/2
    rw [norm_div,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (h _ (by simp; linarith) (by simp; linarith)) (by norm_num)
  have h₁ : ‖1/w‖ ≤ 1 := by
    rw [norm_div,norm_one]
    exact div_le_self zero_le_one (hi.trans (Complex.abs_im_le_norm _))
  have h₂ : ‖1/(1-w)‖ ≤ 1 := by
    rw [norm_div,norm_one]
    exact div_le_self zero_le_one (le_trans (by simpa using hi) (Complex.abs_im_le_norm _))
  rw [completedRiemannZeta_eq]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hb h₁)) h₂)

lemma gamma_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 1/2 ≤ w.re → w.re ≤ 3/2 → ‖Complex.Gamma w‖ ≤ C := by
  let f (x : ℝ) : ℂ := ↑(exp (-x))
  have hh (w : ℂ) (hw : 0 < w.re) : MellinConvergent f w ∧ mellin f w = Complex.Gamma w := by
    rw [MellinConvergent,mellin,Complex.Gamma_eq_integral hw,Complex.GammaIntegral]
    simpa only [f,smul_eq_mul,mul_comm,Complex.ofReal_exp,and_true] using
      Complex.GammaIntegral_convergent hw
  obtain ⟨C,hC,h⟩ := bounded_mellin (hh (1/2) (by norm_num)).1 (hh (3/2) (by norm_num)).1
  refine ⟨C,hC,fun w hl hu => ?_⟩
  rw [← (hh w (by linarith)).2]
  exact h _ (by norm_num; linarith) (by norm_num; linarith)



lemma sin_exp_bound (s : ℂ) :
    ‖Complex.sin (π*s)‖ ≤ exp (π*|s.im|) := by
  let z : ℂ := ↑π*s
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ exp (π*|s.im|) := by
    rw [Complex.norm_exp]
    simp [z,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) pi_pos.le
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ exp (π*|s.im|) := by
    rw [Complex.norm_exp]
    simp [z,Real.exp_le_exp]
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) pi_pos.le
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat]
  exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h1 h2))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem reciprocal_gamma_strip :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 3/2 → 1 ≤ |s.im| →
      ‖(Complex.Gammaℝ (2*s))⁻¹‖ ≤ B * exp (π*|s.im|) := by
  obtain ⟨C,hC,h⟩ := gamma_strip
  refine ⟨π^2 * (C/π),by positivity,fun s hl hu hi => ?_⟩
  have hm : 1 ≤ ‖1-s‖ :=
    le_trans (by simpa using hi) (Complex.abs_im_le_norm _)
  have hn : 1-s ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hm)
  have hs := Complex.Gamma_ne_zero_of_re_pos (show 0 < s.re by linarith)
  have hg : Complex.Gamma (1-s) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n he
    have hu := congrArg Complex.im he
    simp at hu
    norm_num [hu] at hi
  have hG : ‖Complex.Gamma (1-s)‖ ≤ C := by
    have he := h (2-s) (by norm_num; linarith) (by norm_num; linarith)
    rw [show (2:ℂ)-s = 1-s+1 by ring,Complex.Gamma_add_one _ hn,norm_mul] at he
    exact (le_mul_of_one_le_left (norm_nonneg _) hm).trans he
  have hf := Complex.Gamma_mul_Gamma_one_sub s
  have hp := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hsin : Complex.sin (π*s) ≠ 0 := by
    intro he
    rw [he,div_zero] at hf
    exact mul_ne_zero hs hg hf
  have he : (Complex.Gamma s)⁻¹ = Complex.Gamma (1-s) * Complex.sin (π*s) / π := by
    exact (inv_eq_of_mul_eq_one_right (by rw [← mul_div_assoc,← mul_assoc,hf,
      div_mul_cancel₀ _ hsin,div_self hp]))
  have hz : ‖(π:ℂ)^s‖ ≤ π^2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos pi_pos,← Real.rpow_two]
    exact rpow_le_rpow_of_exponent_le (by linarith [pi_gt_three]) (by linarith)
  rw [Complex.Gammaℝ_def,show -(2*s)/2 = -s by ring,show 2*s/2 = s by ring,
    Complex.cpow_neg,mul_inv,inv_inv,he,norm_mul,norm_div,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  refine (mul_le_mul hz (div_le_div_of_nonneg_right
    (mul_le_mul hG (sin_exp_bound s) (norm_nonneg _) hC.le) pi_pos.le)
    (by positivity) (by positivity)).trans_eq ?_
  ring


lemma reciprocal_far {s : ℂ} (hs : 2 ≤ s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ ∑' n, ‖LSeries.term 1 2 n‖ := by
  have hs' : 1 < s.re := by linarith
  have h := LSeries_one_mul_Lseries_moebius hs'
  rw [LSeries_one_eq_riemannZeta hs'] at h
  rw [inv_eq_of_mul_eq_one_right h,LSeries]
  have h1 : Summable (LSeries.term 1 2) := LSeriesSummable_one_iff.mpr (by norm_num)
  have hn (n : ℕ) :
      ‖LSeries.term Maass.Dirichlet.mu s n‖ ≤ ‖LSeries.term 1 2 n‖ := by
    rw [LSeries.norm_term_eq,LSeries.norm_term_eq]
    by_cases h0 : n = 0
    · simp [h0]
    rw [if_neg h0,if_neg h0,Pi.one_apply,norm_one]
    have hp : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    apply div_le_div₀ zero_le_one (Maass.Dirichlet.mu_bound _) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hp (by simpa using hs)
  have ht := Summable.of_norm_bounded h1.norm hn
  exact (norm_tsum_le_tsum_norm ht.norm).trans (ht.norm.tsum_le_tsum hn h1.norm)

lemma reciprocal_extended :
    ∃ B : ℝ, 0 < B ∧ ∀ σ : ℝ, 1/2 ≤ σ → ∀ t : ℝ,
      ‖(riemannZeta (2*lineArg σ t))⁻¹‖ ≤ B * (1+|t|)^10 := by
  obtain ⟨C,hC,h⟩ := reciprocal_strip
  refine ⟨max C (∑' n, ‖LSeries.term 1 2 n‖),lt_max_of_lt_left hC,fun σ hl t => ?_⟩
  rcases le_total σ 1 with hu|hu
  · exact (h σ hl hu t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact (reciprocal_far (s := 2*lineArg σ t) (by simp; linarith)).trans
    ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))))

theorem scatter_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 3/2 → ∀ t : ℝ, 1 ≤ |t| →
      ‖scatterRatio (lineArg σ t)‖ ≤ B * exp (π*|t|) * (1+|t|)^10 := by
  obtain ⟨A,hA,ha⟩ := completed_strip
  obtain ⟨B,hB,hb⟩ := reciprocal_gamma_strip
  obtain ⟨C,hC,hc⟩ := reciprocal_extended
  refine ⟨A*B*C,by positivity,fun σ hl hu t ht => ?_⟩
  let s := lineArg σ t
  have hre : s.re = σ := lineArg_re _ _
  have him : s.im = t := by simp [s,lineArg]
  have hne : 2*s ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    simp [him] at hi
    norm_num [hi] at ht
  have hp : s ≠ 1 := by
    intro he
    rw [← him,he] at ht
    norm_num at ht
  have h1 : 1 ≤ (2*s).re := by simp [hre]; linarith
  have hn : 2*s ≠ 0 := by intro he; norm_num [he] at h1
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans_le h1)
  have hh := riemannZeta_def_of_ne_zero hn
  have hz : completedRiemannZeta (2*s) = Complex.Gammaℝ (2*s) * riemannZeta (2*s) := by
    rw [hh,mul_div_cancel₀ _ hg]
  have h₂ := ha (2*s-1) (by simp [hre]; linarith) (by simp [hre]; linarith)
    (by simp [him,abs_mul]; linarith)
  have h₃ := hb s (by rwa [hre]) (by rwa [hre]) (by rwa [him])
  rw [him] at h₃
  rw [scatter_identity (by rwa [hre]) hne hp,hz,div_eq_mul_inv,mul_inv,norm_mul,norm_mul]
  refine (mul_le_mul h₂ (mul_le_mul h₃ (hc σ hl t) (norm_nonneg _) (by positivity))
    (by positivity) hA.le).trans_eq ?_
  ring

#print axioms completed_strip
#print axioms reciprocal_gamma_strip
#print axioms scatter_bound

end Maass.Kuz
