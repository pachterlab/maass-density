import Maass.ZeroEdges

/-!
# Incomplete Eisenstein pairings on the logarithmic height axis

For a fixed second argument the two sides are integrals against locally
integrable functions of log-height. This lets us pass from smooth tests
to arbitrary compact continuous tests without continuity estimates for
the residual functional in the L² norm.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real FourierTransform
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
namespace Maass.Kuz

def profileScale (x : ℝ) := √(2*π)*exp (-π*x)
def constantProfile (F : Test) (x : ℝ) : ℂ :=
  profileScale x * conj ((incompleteWave F).coeff 0 (exp (2*π*x)))

lemma constantProfile_cont (F : Test) : Continuous (constantProfile F) := by
  have h := (incompleteWave F).constant_cont.comp_continuous
    (show Continuous fun x : ℝ => exp (2*π*x) by fun_prop) (fun x => exp_pos _)
  unfold constantProfile profileScale
  exact Continuous.mul (by fun_prop) (continuous_star.comp h)

lemma scale_sq (x : ℝ) :
    (2*π*exp (2*π*x)) / exp (2*π*x)^2 = profileScale x * profileScale x := by
  unfold profileScale
  rw [mul_mul_mul_comm,← sq,sq_sqrt (by positivity),← exp_add]
  rw [show -π*x + -π*x = -(2*π*x) by ring, Real.exp_neg]
  field_simp

theorem surface_log (G F : Test) :
    ⟪incomplete G,incomplete F⟫_ℂ = ∫ x, conj (logProfile G x) * constantProfile F x := by
  rw [← inner_conj_symm,incomplete_inner,integral_log_height]
  erw [← integral_conj (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards with x
  have he := congrArg Complex.ofReal (scale_sq x)
  simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul] at he
  change _ = conj ((profileScale x:ℂ) * G _) * ((profileScale x:ℂ) * conj _)
  simp only [Complex.real_smul,map_mul,map_div₀,Complex.conj_ofReal,map_pow,Complex.ofReal_mul]
  rw [mul_mul_mul_comm (↑(profileScale x):ℂ),← he]
  ring



def spectralProfile (w : Line) (r : ℂ) (x : ℝ) : ℂ :=
  (𝓕⁻ w : Line) x + residualWeight x • r

lemma spectralProfile_loc (w : Line) (r : ℂ) :
    LocallyIntegrable (spectralProfile w r) volume := by
  have hr : Continuous (fun x => residualWeight x • r) := by
    simp only [residualWeight,Complex.real_smul]
    fun_prop
  exact ((Lp.memLp (𝓕⁻ w : Line)).locallyIntegrable (by norm_num)).add hr.locallyIntegrable

lemma line_log (G : Test) (w : Line) :
    ⟪critical G,w⟫_ℂ = ∫ x, conj (logProfile G x) * (𝓕⁻ w : Line) x := by
  have he := Lp.inner_fourier_eq (physical G) (𝓕⁻ w : Line)
  rw [fourier_fourierInv_eq] at he
  rw [critical,he,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [physical_ae G] with x hx
  rw [RCLike.inner_apply,hx,mul_comm]

theorem spectral_log (G : Test) (w : Line) (r : ℂ) :
    ⟪critical G,w⟫_ℂ + ⟪pole G,r⟫_ℂ =
      ∫ x, conj (logProfile G x) * spectralProfile w r x := by
  have hc : Continuous (fun x => conj (logProfile G x)) :=
    continuous_star.comp (logProfile_cont G)
  have hs := (logProfile_support G).comp_left (g := conj) (by simp)
  have hv := (Lp.memLp (𝓕⁻ w : Line)).locallyIntegrable (by norm_num)
  have hr : Continuous (fun x => residualWeight x • r) := by
    simp only [residualWeight,Complex.real_smul]
    fun_prop
  rw [line_log,RCLike.inner_apply,pole]
  erw [← integral_conj (𝕜 := ℂ),← integral_const_mul]
  simp only [spectralProfile,mul_add]
  erw [integral_add (hv.integrable_smul_left_of_hasCompactSupport hc hs)
    (hr.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc hs)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [Complex.real_smul,map_mul,Complex.conj_ofReal]
  ring


lemma profiles_eq {f g : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume)
    (h : ∀ G : SmoothHeight,
      (∫ x, conj (logProfile G.val x) * f x) = ∫ x, conj (logProfile G.val x) * g x) :
    f =ᵐ[volume] g := by
  suffices hz : ∀ᵐ x, (f - g) x = 0 by
    filter_upwards [hz] with x hx
    exact sub_eq_zero.mp hx
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg)
  intro φ hφ hs
  obtain ⟨G,hG⟩ := smooth_real_test hφ hs
  simp only [Pi.sub_apply,smul_sub]
  rw [integral_sub (hf.integrable_smul_left_of_hasCompactSupport hφ.continuous hs)
    (hg.integrable_smul_left_of_hasCompactSupport hφ.continuous hs),sub_eq_zero]
  simpa only [hG,Function.comp_apply,Complex.conj_ofReal,Complex.real_smul] using h G

lemma extend_surface (F : Test) (w : Line) (r : ℂ)
    (h : ∀ G : SmoothHeight, ⟪incomplete G.val,incomplete F⟫_ℂ =
      ⟪critical G.val,w⟫_ℂ + ⟪pole G.val,r⟫_ℂ) (G : Test) :
    ⟪incomplete G,incomplete F⟫_ℂ = ⟪critical G,w⟫_ℂ + ⟪pole G,r⟫_ℂ := by
  simp_rw [surface_log,spectral_log] at h ⊢
  apply integral_congr_ae
  filter_upwards [profiles_eq (constantProfile_cont F).locallyIntegrable
    (spectralProfile_loc w r) h] with x hx
  rw [hx]

#print axioms extend_surface

end Maass.Kuz
