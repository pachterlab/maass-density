import Maass.Fourier

/-! # Contour shift inside the pole-free strip

For the Fourier variable used by mathlib the first pole of tanh is at
distance 1/(2π). A shift of 15/(32π) gives the exponential moment we
need without crossing that pole.
-/

noncomputable section
set_option autoImplicit false
open Filter Topology Real MeasureTheory FourierTransform
open scoped ContDiff
namespace Maass.Density

def line (H : ℂ → ℂ) (y x : ℝ) := H (x + y*Complex.I)

def tails (H : ℂ → ℂ) (s : ℝ) :=
  ∀ᶠ R : ℝ in atTop, ∀ x : ℝ, |x| = R → ∀ y ∈ Set.Icc (-s) 0, ‖line H y x‖ ≤ 1/R

lemma side_limit {H : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s) (h : tails H s)
    (u : ℝ → ℝ) (hu : ∀ R, 0 < R → |u R| = R) :
    Tendsto (fun R : ℝ => ∫ y in (0:ℝ)..-s, line H y (u R)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have he : Tendsto (fun R : ℝ => 1/R * |-s-0|) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)).mul_const |-s-0|
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with R hR hp
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  rw [Set.uIoc_of_ge (by linarith : -s ≤ 0)] at hy
  exact hR _ (hu R hp) y ⟨hy.1.le,hy.2⟩

lemma contour {H : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s) (h : tails H s)
    (hd : DifferentiableOn ℂ H {z | z.im ∈ Set.Icc (-s) 0})
    (h0 : Integrable (line H 0)) (h1 : Integrable (line H (-s))) :
    (∫ x, line H 0 x) = ∫ x, line H (-s) x := by
  have hp := side_limit hs h id (by intro R hR; exact abs_of_pos hR)
  have hm := side_limit hs h (fun R => -R) (by intro R hR; simp [abs_of_pos hR])
  have hb : Tendsto (fun R : ℝ => -R) atTop atBot := tendsto_neg_atTop_atBot
  have hl := (((intervalIntegral_tendsto_integral h0 hb tendsto_id).sub
    (intervalIntegral_tendsto_integral h1 hb tendsto_id)).add
    (hp.const_smul Complex.I)).sub (hm.const_smul Complex.I)
  simp only [smul_zero,add_zero,sub_zero] at hl
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
  filter_upwards with R
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
    (↑(-R):ℂ) (R+↑(-s)*Complex.I) (hd.mono (by
      intro z hz
      have hz' := hz.2
      simp only [Complex.ofReal_im,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,zero_add,
        Set.uIcc_of_ge (show -s ≤ 0 by linarith)] at hz'
      exact hz'))
  simp only [Complex.ofReal_im,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,zero_add,
    Complex.add_re,Complex.mul_I_re,neg_zero,add_zero] at he
  exact he.symm


def phase (v : ℝ) (z : ℂ) := Complex.exp ((-2:ℂ) * π * v * z * Complex.I)

lemma phase_norm (v x y : ℝ) : ‖phase v (x + y*Complex.I)‖ = exp (2*π*v*y) := by
  rw [phase,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

lemma phase_int (v : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun x : ℝ => phase v x * f x) := by
  apply hf.norm.mono' ((by unfold phase; fun_prop :
    Continuous (fun x : ℝ => phase v x)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with x
  have h : ‖phase v x‖ = 1 := by simpa using phase_norm v x 0
  rw [Pi.mul_apply,norm_mul,h,one_mul]

lemma phase_ft (v : ℝ) (f : ℝ → ℂ) :
    (∫ x : ℝ, phase v x * f x) = 𝓕 f v := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  change phase v x * f x = Complex.exp (↑(-2*π*(v*x):ℝ) * Complex.I) * f x
  unfold phase
  push_cast
  ring_nf

lemma shift_line (H : ℂ → ℂ) (v y x : ℝ) :
    line (phase v * H) y x = ↑(exp (2*π*v*y)) * (phase v x * line H y x) := by
  unfold line phase
  rw [Pi.mul_apply,← mul_assoc,Complex.ofReal_exp,← Complex.exp_add]
  push_cast
  congr 2
  ring_nf
  simp [Complex.I_sq]

lemma contour_fourier {H : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s) (h : tails H s)
    (hd : DifferentiableOn ℂ H {z | z.im ∈ Set.Icc (-s) 0})
    (h0 : Integrable (line H 0)) (h1 : Integrable (line H (-s))) {v : ℝ} (hv : 0 ≤ v) :
    ‖𝓕 (line H 0) v‖ * exp (2*π*v*s) = ‖𝓕 (line H (-s)) v‖ := by
  have htail : tails (phase v * H) s := by
    filter_upwards [h] with R hr
    intro x hx y hy
    unfold line
    rw [Pi.mul_apply,norm_mul,phase_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hy.2))).trans
        (hr _ hx y hy)
  have hi (y : ℝ) (hy : Integrable (line H y)) : Integrable (line (phase v * H) y) := by
    simp_rw [show line (phase v * H) y =
      (fun x : ℝ => (exp (2*π*v*y):ℂ) * (phase v x * line H y x)) from funext (shift_line H v y)]
    exact (phase_int v hy).const_mul _
  have he := contour hs htail ((by unfold phase; fun_prop :
    DifferentiableOn ℂ (phase v) _).mul hd) (hi 0 h0) (hi _ h1)
  simp_rw [shift_line] at he
  erw [integral_const_mul,integral_const_mul,phase_ft,phase_ft] at he
  simp only [mul_zero,exp_zero,Complex.ofReal_one,one_mul,mul_neg,exp_neg] at he
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp


def depth := 15 / (32 * π)

def StripBounds (w : ℝ → ℝ) (m : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, ∃ H : ℂ → ℂ,
    line H 0 = scaled w T ∧
    DifferentiableOn ℂ H {z | z.im ∈ Set.Icc (-depth) 0} ∧ tails H depth ∧
    let f := line H (-depth)
    ContDiff ℝ ∞ f ∧
    (∀ j ≤ 2*(m+1), Integrable (iteratedDeriv j f)) ∧
    (∫ x, ‖f x‖) ≤ A*T^2 ∧
    (∫ x, ‖iteratedDeriv (2*(m+1)) f x‖) ≤ A/T^(2*m)

lemma ft_bound (f : ℝ → ℂ) (v : ℝ) : ‖𝓕 f v‖ ≤ ∫ x, ‖f x‖ := by
  rw [← phase_ft]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with x
  have h : ‖phase v x‖ = 1 := by simpa using phase_norm v x 0
  rw [norm_mul,h,one_mul]

lemma fourier_saving {m : ℕ} {A T : ℝ} (ht : 0 < T) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hi : ∀ j ≤ 2*(m+1), Integrable (iteratedDeriv j f))
    (h0 : (∫ x, ‖f x‖) ≤ A*T^2)
    (h1 : (∫ x, ‖iteratedDeriv (2*(m+1)) f x‖) ≤ A/T^(2*m)) (v : ℝ) :
    ‖𝓕 f v‖ ≤ (2^(m+1)*A) * T^2 * bump (T*v)^(m+1) := by
  let k := 2*(m+1)
  have he := (ft_bound (iteratedDeriv k f) v).trans h1
  have hd : ContDiff ℝ (k:ℕ∞) f :=
    hf.of_le (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤))
  rw [Real.fourier_iteratedDeriv hd
    (fun j hj => hi j (ENat.coe_le_coe.mp hj)) le_rfl] at he
  dsimp only at he
  rw [smul_eq_mul,norm_mul,norm_pow,
    norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,Complex.norm_real,Real.norm_eq_abs] at he
  have hp : |v|^k * ‖𝓕 f v‖ ≤ A/T^(2*m) := by
    have hl : |v| ≤ 2*π*|v| := le_mul_of_one_le_left (abs_nonneg _) (by linarith [pi_gt_three])
    refine le_trans ?_ he
    gcongr
  rw [bump,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rcases le_total ((T*v)^2) 1 with hl|hl
  · have h2 := pow_le_pow_left₀ (by positivity) (show 1+(T*v)^2 ≤ 2 by linarith) (m+1)
    exact (mul_le_mul ((ft_bound f v).trans h0) h2 (by positivity)
      ((norm_nonneg _).trans ((ft_bound f v).trans h0))).trans (le_of_eq (by ring))
  · have h2 := pow_le_pow_left₀ (by positivity) (show 1+(T*v)^2 ≤ 2*(T*v)^2 by linarith) (m+1)
    have hv := (le_div_iff₀ (by positivity)).mp hp
    refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (2:ℝ)^(m+1))) (sq_nonneg T))
    apply le_of_eq
    unfold k
    rw [pow_mul |v|,sq_abs]
    ring


theorem transform_decay {w : ℝ → ℝ} {m : ℕ} (hw : Admissible w) (he : Function.Even w)
    (hb : StripBounds w m) : TransformDecay w m := by
  obtain ⟨A,ha,h⟩ := hb
  refine ⟨2^(m+1)*A,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with T hT ht
  obtain ⟨H,hreal,hd,hv,hf,hi,h0,h1⟩ := hT
  intro v
  have hI : Integrable (line H (-depth)) := by simpa using hi 0 (by omega)
  have hs : 0 ≤ depth := by unfold depth; positivity
  have hc := contour_fourier hs hv hd (by rw [hreal]; exact scaled_int hw ht) hI (abs_nonneg v)
  have hp : 2*π*|v| * depth = |v| * (15/16) := by unfold depth; field_simp; ring
  have he' : transform w T |v| = transform w T v := by
    rcases le_total 0 v with h'|h'
    · rw [abs_of_nonneg h']
    · rw [abs_of_nonpos h']
      unfold transform
      simp only [mul_neg,cos_neg]
  rw [hreal,transform_eq hw he ht,he',Complex.norm_real,Real.norm_eq_abs,hp] at hc
  have hb' : bump (T*|v|) = bump (T*v) := by simp only [bump,mul_pow,sq_abs]
  rw [hc,← hb']
  exact fourier_saving ht hf hi h0 h1 |v|

#print axioms contour_fourier
#print axioms transform_decay

end Maass.Density
