import Maass.LogPairing

/-!
# The scattering term as an inverse Fourier transform
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real FourierTransform
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
namespace Maass.Kuz

def reflected (q : ℝ → ℂ) (x : ℝ) := conj (𝓕 (fun t => conj (q t)) x)

/-- For an integrable representative the inverse Plancherel transform
agrees almost everywhere with the ordinary inverse Fourier integral. -/
lemma inverse_ae (w : Line) {q : ℝ → ℂ} (hw : ⇑w =ᵐ[volume] q) (hq : Integrable q) :
    ⇑(𝓕⁻ w : Line) =ᵐ[volume] reflected q := by
  have hi : Integrable (fun t => conj (q t)) := Complex.conjCLE.integrable_comp_iff.mpr hq
  have hc : Continuous (𝓕 (fun t => conj (q t))) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hi
  apply profiles_eq ((Lp.memLp (𝓕⁻ w : Line)).locallyIntegrable (by norm_num))
    (show Continuous (reflected q) from continuous_star.comp hc).locallyIntegrable
  intro G
  rw [← line_log,(smooth_product G w).2]
  have hg : Integrable (logProfile G.val) := (logProfile_cont G.val).integrable_of_hasCompactSupport (logProfile_support G.val)
  have he : (∫ t, G.transform t * conj (q t)) =
      ∫ x, logProfile G.val x * 𝓕 (fun t => conj (q t)) x := by
    simpa [SmoothHeight.transform] using VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) (μ := volume) Real.continuous_fourierChar continuous_inner hg hi
  have h := congrArg (conj : ℂ → ℂ) he
  erw [← integral_conj (𝕜 := ℂ),← integral_conj (𝕜 := ℂ)] at h
  simp only [map_mul,starRingEnd_self_apply] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [hw] with t ht
  rw [ht]

def scattered (F : SmoothHeight) (t : ℝ) := phaseE t * F.transform (-t)

lemma scattered_ae (F : SmoothHeight) :
    ⇑(scattering (critical F.val)) =ᵐ[volume] scattered F := by
  filter_upwards [scattering_ae (critical F.val),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae F.critical_ae] with t ht he
  rw [ht,scattered,he]

lemma scattered_int (F : SmoothHeight) : Integrable (scattered F) := by
  let f := (logProfile_support F.val).toSchwartzMap F.property
  have h : Integrable F.transform := by
    change Integrable (𝓕 (f : ℝ → ℂ))
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  refine h.comp_neg.norm.mono' ((Lp.memLp _).1.congr (scattered_ae F)) ?_
  filter_upwards with t
  simp [scattered,norm_phaseE]



lemma reflected_eq (q : ℝ → ℂ) (x : ℝ) :
    reflected q x = ∫ t : ℝ, fourierChar t x * q (-t) := by
  rw [reflected,Real.fourier_real_eq_integral_exp_smul]
  erw [← integral_conj (𝕜 := ℂ)]
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with t
  simp only [smul_eq_mul,map_mul,starRingEnd_self_apply,← Complex.exp_conj,
    Complex.conj_ofReal,Complex.conj_I,fourierChar]
  push_cast
  ring_nf

lemma left_scaled (F : SmoothHeight) (x : ℝ) :
    (profileScale x:ℂ) * (∫ t, leftMode F (exp (2*π*x)) t) = reflected (scattered F) x := by
  rw [reflected_eq]
  erw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have he : (↑(exp (-π*x)):ℂ) * (↑(exp (2*π*x)):ℂ)^(1-lineArg (1/2) t) =
      fourierChar t x := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos _).ne'),
      ← Complex.ofReal_log (exp_pos _).le,Real.log_exp,Complex.ofReal_exp,← Complex.exp_add]
    unfold fourierChar lineArg
    congr 1
    push_cast
    ring
  rw [profileScale,Complex.ofReal_mul,leftMode,F.mellinLine_half,scattered,neg_neg,← he]
  have hn : (↑(√(2*π)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp


lemma scaled_pole (x : ℝ) : profileScale x * √(3/π) = residualWeight x := by
  have he : √(2*π)*√(3/π) = √6 := by
    rw [← Real.sqrt_mul (by positivity),show 2*π*(3/π) = 6 by field_simp; ring]
  rw [profileScale,mul_right_comm,he,residualWeight]

theorem constant_expansion (F : SmoothHeight) (x : ℝ) :
    constantProfile F.val x = logProfile F.val x + reflected (scattered F) x +
      residualWeight x • pole F.val := by
  rw [constantProfile,critical_zero F (exp_pos _),starRingEnd_self_apply,
    mul_add,mul_add,left_scaled,← mul_assoc (↑(profileScale x):ℂ) (↑(√(3/π))),
    ← Complex.ofReal_mul,scaled_pole,Complex.real_smul]
  rfl

theorem smooth_profiles (F : SmoothHeight) :
    constantProfile F.val =ᵐ[volume]
      spectralProfile (critical F.val + scattering (critical F.val)) (pole F.val) := by
  have he : (𝓕⁻ (critical F.val + scattering (critical F.val)) : Line) =
      physical F.val + 𝓕⁻ (scattering (critical F.val)) := by
    rw [fourierInv_add,critical,fourierInv_fourier_eq]
  filter_upwards [physical_ae F.val,inverse_ae _ (scattered_ae F) (scattered_int F),
    Lp.coeFn_add (physical F.val) (𝓕⁻ (scattering (critical F.val)) : Line)] with x hx hq ha
  rw [constant_expansion,spectralProfile,he,ha,Pi.add_apply,hq,hx]

#print axioms smooth_profiles


lemma smooth_gram (G : Test) (F : SmoothHeight) :
    ⟪incomplete G,incomplete F.val⟫_ℂ =
      ⟪critical G,critical F.val + scattering (critical F.val)⟫_ℂ + ⟪pole G,pole F.val⟫_ℂ := by
  rw [surface_log,spectral_log]
  apply integral_congr_ae
  filter_upwards [smooth_profiles F] with x hx
  rw [hx]

/-- Full Gram identity for incomplete Eisenstein series, including the
one-dimensional contribution of the constant function. -/
theorem incomplete_gram : IncompleteGram := by
  intro G F
  refine extend_surface F _ _ ?_ G
  intro H
  have he := congrArg (conj : ℂ → ℂ) (smooth_gram F H)
  rw [map_add,inner_conj_symm,inner_conj_symm,inner_conj_symm,inner_add_left,
    scattering_symm,← inner_add_right] at he
  exact he

#print axioms incomplete_gram

open Maass.Density

/-- The prime-power formula from a discrete unit cusp basis with the
specified Fourier coefficients. All Eisenstein inputs are proved. -/
theorem cuspidal_kuznetsov {s : Spectrum} {b : HilbertBasis ℕ ℂ levelCusp}
    (hc : CuspModes s b) (hu : ∀ u, s.normSq u = 1) (hd : Discrete s)
    {g : ℂ → ℂ} {M : ℕ} (hw : PaleyWiener g M) (hm : 1 ≤ M) :
    PrimePowerKuznetsov s (window g) :=
  gram_kuznetsov incomplete_gram hc hu hd hw hm

#print axioms cuspidal_kuznetsov

open Maass.Density.Cuspidal
open scoped Function ContDiff

/-- The density limit on the concrete cusp space from the cuspidal operator, Fourier and L-function inputs. -/
theorem cuspidal_density (K : SurfaceKernel) (T : ℕ → levelCusp →L[ℂ] levelCusp)
    (hp : (cuspOperator K).IsPositive) (hi : Function.Injective (cuspOperator K))
    (hg : ‖cuspOperator K‖ ≤ 4/5)
    (hs : ∀ i, (T i).IsSymmetric)
    (ht : Pairwise (Commute on (fun i => (T i).toLinearMap)))
    (hc : ∀ i, Commute (cuspOperator K).toLinearMap (T i).toLinearMap)
    (first : levelCusp → ℂ) (zeros : levelCusp → ℕ → ℂ)
    {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hcont : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hsupp : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hcusp : ∀ b t a, Realizes (cuspOperator K) T b t a →
      CuspModes (spectrum b t a first zeros) b)
    (hl : ∀ b t a, Realizes (cuspOperator K) T b t a →
      Nonempty (Explicit.MellinData (spectrum b t a first zeros))) :
    ∃ (b : HilbertBasis ℕ ℂ levelCusp) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ),
      Realizes (cuspOperator K) T b t a ∧
      let spec := spectrum b t a first zeros
      Discrete spec ∧ (∀ᶠ Y : ℝ in atTop, trace spec (window h) Y 1 ≠ 0) ∧
      Tendsto (average spec (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
      Tendsto (fun n : ℕ => average spec (window h) F ((2*n+1:ℕ):ℝ))
        atTop (𝓝 (F 0 + test F 0 / 2)) :=
  gram_density K T hp hi hg hs ht hc first zeros hm hw hcont he hsupp incomplete_gram
    hcusp hl

#print axioms cuspidal_density

end Maass.Kuz
