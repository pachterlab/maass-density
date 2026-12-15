import Maass.ReciprocalStrip

/-!
# Uniform vertical decay of smooth height data
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology FourierTransform
open scoped ContDiff
namespace Maass.Kuz
open Maass.Density

lemma log_bound (G : Test) : ∃ b : ℝ, 0 ≤ b ∧ tsupport (logProfile G) ⊆ Icc (-b) b := by
  obtain ⟨a,ha⟩ := (logProfile_support G).isCompact.bddBelow
  obtain ⟨b,hb⟩ := (logProfile_support G).isCompact.bddAbove
  refine ⟨max |a| |b|,by positivity,fun x hx => ?_⟩
  exact ⟨le_trans (neg_le.mpr ((neg_le_abs a).trans (le_max_left _ _))) (ha hx),
    (hb hx).trans ((le_abs_self b).trans (le_max_right _ _))⟩

lemma laplace_rapid (k : ℕ) (R : ℝ) {b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : tsupport f ⊆ Icc (-b) b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ R → ‖laplace f z‖ * (1+‖z‖)^k ≤ C := by
  induction k generalizing f with
  | zero =>
    have hn : 0 ≤ lOne f := integral_nonneg (fun _ => norm_nonneg _)
    refine ⟨lOne f * exp (b*R)+1,by positivity,fun z hz => ?_⟩
    rw [pow_zero,mul_one]
    refine (laplace_bound hf.continuous hc z).trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one))
    gcongr
  | succ k ih =>
    obtain ⟨A,ha,ha'⟩ := ih hf hc
    obtain ⟨B,hb',hb''⟩ := ih (contDiff_infty_iff_deriv.mp hf).2 (tsupport_deriv_subset.trans hc)
    refine ⟨A+B,by positivity,fun z hz => ?_⟩
    have hs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
      isCompact_Icc (Subset.trans subset_closure hc)
    have he : ‖laplace (deriv f) z‖ = ‖laplace f z‖ * ‖z‖ := by
      rw [← norm_mul,laplace_parts hf hs,norm_neg]
    have ht := hb'' z hz
    rw [he] at ht
    rw [pow_succ]
    linarith only [ha' z hz,ht]

def heightTransform (G : SmoothHeight) (s : ℂ) :=
  laplace (logProfile G.val) ((1-2*s)*π) / ↑(√(2*π))

lemma heightTransform_entire (G : SmoothHeight) : Differentiable ℂ (heightTransform G) := by
  obtain ⟨b,_,hb⟩ := log_bound G.val
  exact ((Explicit.laplace_entire (logProfile_cont _) hb).comp (show
    Differentiable ℂ (fun s : ℂ => (1-2*s)*π) by fun_prop)).div_const _

theorem heightTransform_eq (G : SmoothHeight) (σ t : ℝ) :
    heightTransform G (lineArg σ t) = G.mellinLine σ t := by
  rw [heightTransform,laplace,SmoothHeight.mellinLine,Real.fourier_real_eq_integral_exp_smul]
  erw [← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [SmoothHeight.weighted,smul_eq_mul,Complex.ofReal_exp]
  have he : (x:ℂ) * ((1-2*lineArg σ t)*π) =
      ↑(-2*π*x*t:ℝ)*Complex.I + ↑((1-2*σ)*π*x:ℝ) := by
    unfold lineArg
    push_cast
    ring
  rw [he,Complex.exp_add]
  ring

theorem heightTransform_decay (G : SmoothHeight) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 2 → ∀ t : ℝ,
      ‖G.mellinLine σ t‖ * (1+|t|)^k ≤ C := by
  obtain ⟨b,hb,h⟩ := log_bound G.val
  obtain ⟨C,hC,hc⟩ := laplace_rapid k (3*π) hb G.property h
  refine ⟨C / √(2*π),by positivity,fun σ hs hs' t => ?_⟩
  let z := (1-2*lineArg σ t)*π
  have hp : |z.re| ≤ 3*π := by
    simp [z]
    rw [abs_of_pos pi_pos]
    gcongr
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ht : |t| ≤ ‖z‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    simp [z,lineArg,abs_mul,abs_of_pos pi_pos]
    nlinarith [abs_nonneg t,Real.pi_gt_three]
  rw [← heightTransform_eq,heightTransform,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  refine le_trans ?_ (hc z hp)
  gcongr

#print axioms heightTransform_decay


end Maass.Kuz
