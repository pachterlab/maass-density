import Maass.Scattering

/-!
# Recovering spectral coefficients from weak Mellin identities

Translate compactly supported smooth tests on the log-height axis. At
the pole their translates grow exponentially in one direction. On the
critical line translation gives Fourier characters of modulus one.
This separates the pole and reduces uniqueness to the Fourier transform
of integrable functions, before any L² estimate on the candidate.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real FourierTransform
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
namespace Maass.Kuz

theorem fourier_unique_ae {u : ℝ → ℂ} (hi : Integrable u) (h : ∀ a, 𝓕 u a = 0) :
    ∀ᵐ t : ℝ, u t = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
  intro g hg hs
  let G : 𝓢(ℝ,ℂ) := (hs.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have he : (∫ t : ℝ, 𝓕 (𝓕⁻ G) t • u t) = ∫ a : ℝ, (𝓕⁻ G) a • 𝓕 u a := by
    rw [SchwartzMap.fourier_coe]
    simpa using VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume)
        Real.continuous_fourierChar continuous_inner (𝓕⁻ G).integrable hi
  rw [FourierTransform.fourier_fourierInv_eq] at he
  simp_rw [h,smul_zero,integral_zero] at he
  exact (integral_congr_ae (ae_of_all _ fun x => show g x • u x = G x • u x from
    Complex.real_smul)).trans he

abbrev SmoothHeight := {G : Test // ContDiff ℝ ∞ (logProfile G)}

def SmoothHeight.transform (G : SmoothHeight) : ℝ → ℂ := 𝓕 (logProfile G.val)

lemma SmoothHeight.cont (G : SmoothHeight) : Continuous G.transform := by
  let f := (logProfile_support G.val).toSchwartzMap G.property
  change Continuous (𝓕 (f : ℝ → ℂ))
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 f).continuous

theorem SmoothHeight.critical_ae (G : SmoothHeight) :
    ⇑(critical G.val) =ᵐ[volume] G.transform := by
  let f := (logProfile_support G.val).toSchwartzMap G.property
  have he : physical G.val = f.toLp 2 volume :=
    Lp.ext ((physical_ae G.val).trans (f.coeFn_toLp 2).symm)
  rw [critical,he,SchwartzMap.toLp_fourier_eq]
  exact ((𝓕 f).coeFn_toLp 2).trans (by rw [SchwartzMap.fourier_coe])

lemma smooth_real_test {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    ∃ G : SmoothHeight, logProfile G.val = Complex.ofReal ∘ g := by
  obtain ⟨G,hG⟩ := test_of_log (Complex.continuous_ofReal.comp hg.continuous)
    (hs.comp_left (g := Complex.ofReal) (by simp))
  refine ⟨⟨G,?_⟩,hG⟩
  rw [hG]
  exact Complex.ofRealCLM.contDiff.comp hg

def fourierChar (t a : ℝ) := Complex.exp (↑(-2*π*t*a) * Complex.I)

lemma detects_frequency (t : ℝ) : ∃ G : SmoothHeight, G.transform t ≠ 0 := by
  by_contra! hn
  have he : ∀ᵐ x : ℝ, fourierChar x t = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (show Continuous (fun x => fourierChar x t) by unfold fourierChar; fun_prop).locallyIntegrable
    intro g hg hs
    obtain ⟨G,hG⟩ := smooth_real_test hg hs
    refine Eq.trans ?_ (hn G)
    rw [SmoothHeight.transform,hG,Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with x
    exact (Complex.real_smul).trans (mul_comm _ _)
  obtain ⟨x,hx⟩ := he.exists
  exact Complex.exp_ne_zero _ hx

lemma weak_zero {f : ℝ → ℂ}
    (h : ∀ G : SmoothHeight, ∀ᵐ t : ℝ, conj (G.transform t) * f t = 0) :
    ∀ᵐ t : ℝ, f t = 0 := by
  let U (G : SmoothHeight) := {t | G.transform t ≠ 0}
  obtain ⟨S,hS,he⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun G => isOpen_ne_fun G.cont continuous_const)
  have hv : ∀ᵐ t : ℝ, ∀ G ∈ S, conj (G.transform t) * f t = 0 :=
    (ae_ball_iff hS).mpr (fun G _ => h G)
  filter_upwards [hv] with t ht
  have hm : t ∈ ⋃ G ∈ S, U G := by
    rw [he]
    exact mem_iUnion.mpr (detects_frequency t)
  obtain ⟨G,hG,hg⟩ := mem_iUnion₂.mp hm
  exact (mul_eq_zero.mp (ht G hG)).resolve_left ((map_ne_zero _).mpr hg)


lemma shift_smooth (G : SmoothHeight) (a : ℝ) : ∃ H : SmoothHeight,
    pole H.val = ↑(exp (π*a)) * pole G.val ∧
    ∀ t, conj (H.transform t) = fourierChar t a * conj (G.transform t) := by
  have hd := G.property
  let f := fun x => logProfile G.val (x+a)
  have he : ContDiff ℝ ∞ f := hd.comp (contDiff_id.add contDiff_const)
  have hs : HasCompactSupport f := (logProfile_support G.val).comp_homeomorph
    (Homeomorph.addRight a)
  obtain ⟨H,hH⟩ := test_of_log he.continuous hs
  refine ⟨⟨H,by rw [hH]; exact he⟩,?_,?_⟩
  · change pole H = _
    rw [pole,pole,← integral_add_right_eq_self
      (fun x => residualWeight x • logProfile G.val x) a]
    erw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hH,f,Complex.real_smul,residualWeight,Complex.ofReal_mul]
    rw [← mul_assoc,← mul_assoc,show (↑(exp (π*a)):ℂ)*↑(√6)*↑(exp (-π*(x+a))) =
      ↑(√6)*↑(exp (-π*x)) by rw [mul_right_comm,← Complex.ofReal_mul,← exp_add,
        show π*a + -π*(x+a) = -π*x by ring,mul_comm]]
  intro t
  change conj (𝓕 (logProfile H) t) = fourierChar t a * conj (𝓕 (logProfile G.val) t)
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,
    ← integral_add_right_eq_self (fun x : ℝ =>
      Complex.exp (↑(-2*π*x*t)*Complex.I) • logProfile G.val x) a]
  erw [← integral_conj (𝕜 := ℂ),← integral_conj (𝕜 := ℂ),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul,hH,f,map_mul,← Complex.exp_conj,Complex.conj_ofReal,
    Complex.conj_I,fourierChar]
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma fourier_no_exponential {u : ℝ → ℂ} (c : ℂ)
    (h : ∀ a : ℝ, 𝓕 u a = ↑(exp (π*a))*c) : c = 0 := by
  by_contra hc
  have hp := norm_pos_iff.mpr hc
  let M := ∫ t : ℝ, ‖u t‖
  obtain ⟨a,ha⟩ := (tendsto_exp_atTop.eventually (eventually_gt_atTop (M/‖c‖))).exists
  have he := (div_lt_iff₀ hp).mp ha
  have hb : ‖𝓕 u (a/π)‖ ≤ M := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply (norm_integral_le_integral_norm _).trans
    simp only [smul_eq_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact le_rfl
  rw [h,mul_div_cancel₀ _ pi_ne_zero,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le] at hb
  exact he.not_ge hb

lemma pole_separates {r : ℂ} (hr : ∀ G : SmoothHeight, ⟪pole G.val,r⟫_ℂ = 0) :
    r = 0 := by
  have hh : ∀ᵐ x : ℝ, residualWeight x • r = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (show Continuous (fun x => residualWeight x • r) by
        simp only [Complex.real_smul,residualWeight]; fun_prop).locallyIntegrable
    intro g hg hs
    obtain ⟨G,hG⟩ := smooth_real_test hg hs
    refine Eq.trans ?_ (hr G)
    rw [pole,RCLike.inner_apply]
    erw [← integral_conj (𝕜 := ℂ),← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hG,Function.comp_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
    erw [Complex.real_smul]
    ring
  obtain ⟨x,hx⟩ := hh.exists
  exact (smul_eq_zero.mp hx).resolve_left (show residualWeight x ≠ 0 by
    unfold residualWeight; positivity)

theorem weak_unique {q : ℝ → ℂ} {r : ℂ}
    (hi : ∀ G : SmoothHeight, Integrable (fun t => conj (G.transform t) * q t))
    (h : ∀ G : SmoothHeight,
      (∫ t, conj (G.transform t) * q t) = ⟪pole G.val,r⟫_ℂ) :
    (∀ᵐ t : ℝ, q t = 0) ∧ r = 0 := by
  have he (G : SmoothHeight) (a : ℝ) : 𝓕 (fun t => conj (G.transform t) * q t) a =
      ↑(exp (π*a)) * ⟪pole G.val,r⟫_ℂ := by
    obtain ⟨H,hp,ht⟩ := shift_smooth G a
    rw [← Complex.conj_ofReal (exp _),← inner_smul_left,smul_eq_mul,← hp,← h,
      Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [ht,mul_assoc (fourierChar t a)]
    rfl
  have hz (G : SmoothHeight) := fourier_no_exponential _ (he G)
  refine ⟨weak_zero fun G => fourier_unique_ae (hi G) fun a => ?_,pole_separates hz⟩
  rw [he,hz,mul_zero]

#print axioms weak_unique

end Maass.Kuz
