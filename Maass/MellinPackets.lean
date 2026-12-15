import Maass.GramProjection

/-!
# Mellin packets and the residual line

The coordinate x = log(y)/(2π) converts critical-line Mellin transforms
to the unitary Fourier transform on the real line. Evaluation at the
residual pole gives an extra coordinate which is unbounded for this norm.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set Filter Topology FourierTransform
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace Maass.Kuz

def logProfile (G : Test) (x : ℝ) : ℂ :=
  (↑(√(2*π)*exp (-π*x)):ℂ) * G (exp (2*π*x))

lemma logProfile_cont (G : Test) : Continuous (logProfile G) := by
  have hg := G.cut.cont
  unfold logProfile
  fun_prop

lemma logProfile_support (G : Test) : HasCompactSupport (logProfile G) := by
  obtain ⟨a,ha,hl⟩ := G.cut.small
  obtain ⟨b,hb⟩ := G.bounded
  have hp : 0 < max b 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := log a / (2*π)) (b := log (max b 1) / (2*π)))
  intro x hx
  have he : G (exp (2*π*x)) ≠ 0 := right_ne_zero_of_mul hx
  have h1 : a ≤ exp (2*π*x) := le_of_not_gt (fun h => he (hl _ h))
  have h2 : exp (2*π*x) ≤ max b 1 :=
    (le_of_not_gt (fun h => he (hb _ h))).trans (le_max_left _ _)
  rw [mem_Icc,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity),mul_comm x,
    Real.log_le_iff_le_exp ha,Real.le_log_iff_exp_le hp]
  exact ⟨h1,h2⟩

def physical (G : Test) : Line :=
  ((logProfile_cont G).memLp_of_hasCompactSupport (logProfile_support G)).toLp _

lemma physical_ae (G : Test) : ⇑(physical G) =ᵐ[volume] logProfile G :=
  ((logProfile_cont G).memLp_of_hasCompactSupport (logProfile_support G)).coeFn_toLp

def critical (G : Test) : Line := 𝓕 (physical G)

def residualWeight (x : ℝ) : ℝ := √6 * exp (-π*x)
def pole (G : Test) : ℂ := ∫ x, residualWeight x • logProfile G x

abbrev Packet := Gram.SumSpace Line ℂ
def rawPacket (G : Test) : Packet := Gram.pair (critical G) (pole G)

/-- Every compactly supported continuous log-height function is represented
by a compact positive-height test. -/
lemma test_of_log {f : ℝ → ℂ} (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ G : Test, logProfile G = f := by
  obtain ⟨a,ha⟩ := hs.isCompact.bddBelow
  obtain ⟨b,hb⟩ := hs.isCompact.bddAbove
  let L (y : ℝ) := log y / (2*π)
  let g (y : ℝ) := if 0 < y then f (L y) / (↑(√(2*π)*exp (-π*L y)):ℂ) else 0
  have he (y : ℝ) (hy : g y ≠ 0) : y ∈ Icc (exp (2*π*a)) (exp (2*π*b)) := by
    have hp : 0 < y := by by_contra h; exact hy (if_neg h)
    have hf : f (L y) ≠ 0 := fun h => hy (by simp [g,hp,h])
    have ht : L y ∈ tsupport f := subset_closure (show L y ∈ Function.support f from hf)
    have h1 : a ≤ log y / (2*π) := ha ht
    have h2 : log y / (2*π) ≤ b := hb ht
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)] at h2
    rw [mem_Icc,← Real.le_log_iff_exp_le hp,← Real.log_le_iff_le_exp hp,mul_comm _ a,mul_comm _ b]
    exact ⟨h1,h2⟩
  have hl (y : ℝ) (hy : y < exp (2*π*a)) : g y = 0 := by
    by_contra h
    exact hy.not_ge (he _ h).1
  have hh (y : ℝ) (hy : exp (2*π*b) < y) : g y = 0 := by
    by_contra h
    exact hy.not_ge (he _ h).2
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : 0 < y
    · have hL : ContinuousAt L y := by unfold L; fun_prop (disch := exact hy.ne')
      apply ContinuousAt.congr (f := fun x => f (L x) / (↑(√(2*π)*exp (-π*L x)):ℂ))
        (by fun_prop (disch := exact Complex.ofReal_ne_zero.mpr (by positivity)))
      filter_upwards [lt_mem_nhds hy] with x hx
      exact (if_pos (show 0 < x from hx)).symm
    · have ht := (not_lt.mp hy).trans_lt (exp_pos (2*π*a))
      exact (continuousAt_const (y := (0:ℂ))).congr
        ((gt_mem_nhds ht).mono fun x hx => (hl x hx).symm)
  refine ⟨⟨g,⟨hg,_,exp_pos (2*π*a),hl⟩,_,hh⟩,?_⟩
  funext x
  have hr : L (exp (2*π*x)) = x := by
    unfold L
    rw [log_exp]
    field_simp
  change (↑(√(2*π)*exp (-π*x)):ℂ) * g (exp (2*π*x)) = f x
  rw [show g (exp (2*π*x)) = _ from if_pos (exp_pos _),hr,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))]


lemma no_residual {u : Line} {r : ℂ}
    (h : ∀ᵐ x : ℝ, u x + residualWeight x • r = 0) : r = 0 := by
  by_contra hr
  have hi : Integrable (fun _ : ℝ => ‖r‖^2) (volume.restrict (Iic 0)) := by
    apply ((line_int u).restrict (s := Iic 0)).mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Iic] with x hx hx'
    have hx' : x ≤ 0 := hx'
    have hw : 1 ≤ residualWeight x :=
      one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ √6)
        (Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (by linarith [pi_pos]) hx'))
    rw [Real.norm_of_nonneg (sq_nonneg _),eq_neg_of_add_eq_zero_left hx,norm_neg,
      Complex.real_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hw)]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hw) _
  have hu := (integrable_const_iff_isFiniteMeasure
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hr))).mp hi
  have := hu.measure_univ_lt_top
  simp [Measure.restrict_apply,Real.volume_Iic] at this

theorem rawPacket_total {w : Packet} (hw : w ∈ Gram.nullSpace rawPacket) : w = 0 := by
  let r := w.ofLp.2
  obtain ⟨u,hu⟩ := (Lp.fourierTransformₗᵢ ℝ ℂ).surjective w.ofLp.1
  change 𝓕 u = w.ofLp.1 at hu
  have h (G : Test) : ⟪physical G,u⟫_ℂ + ⟪pole G,r⟫_ℂ = 0 := by
    have hx := inner_eq_zero_symm.mp (Gram.null_iff.mp hw G)
    rw [WithLp.prod_inner_apply] at hx
    change ⟪𝓕 (physical G),w.ofLp.1⟫_ℂ + ⟪pole G,r⟫_ℂ = 0 at hx
    rwa [← hu,Lp.inner_fourier_eq] at hx
  let g := fun x : ℝ => residualWeight x • r
  have hv := (Lp.memLp u).locallyIntegrable (by norm_num)
  have hg : LocallyIntegrable g volume :=
    (show Continuous g by unfold g residualWeight; simp only [Complex.real_smul]; fun_prop).locallyIntegrable
  have hz : ∀ᵐ x : ℝ, u x + residualWeight x • r = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hv.add hg)
    intro f hf hs
    obtain ⟨G,hG⟩ := test_of_log (Complex.continuous_ofReal.comp hf.continuous)
      (hs.comp_left (g := Complex.ofReal) (by simp))
    refine Eq.trans ?_ (h G)
    rw [L2.inner_def,RCLike.inner_apply,pole]
    erw [← integral_conj (𝕜 := ℂ)]
    erw [← integral_const_mul]
    simp only [Pi.add_apply,smul_add]
    rw [integral_add (hv.integrable_smul_left_of_hasCompactSupport hf.continuous hs)
      (hg.integrable_smul_left_of_hasCompactSupport hf.continuous hs)]
    congr 1
    · apply integral_congr_ae
      filter_upwards [physical_ae G] with x hx
      rw [RCLike.inner_apply,hx,hG,Function.comp_apply,Complex.conj_ofReal]
      exact (Complex.real_smul).trans (mul_comm _ _)
    · apply integral_congr_ae
      filter_upwards with x
      simp only [g,hG,Function.comp_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
      erw [Complex.real_smul]
      ring
  have hr := no_residual hz
  have hu0 : u = 0 := by
    apply Lp.ext
    filter_upwards [hz,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx he
    rw [he]
    simpa [hr] using hx
  have h1 : w.ofLp.1 = 0 := by rw [← hu,hu0]; simp
  exact (WithLp.ofLp_injective 2) (Prod.ext h1 hr)

#print axioms rawPacket_total


lemma integral_log_height (f : ℝ → ℂ) :
    (∫ y in Ioi (0:ℝ), f y) =
    ∫ x : ℝ, (2*π*exp (2*π*x)) • f (exp (2*π*x)) := by
  have hp : 0 < 2*π := by positivity
  have hi : (fun x => exp (2*π*x)) '' univ = Ioi (0:ℝ) := by
    ext y
    constructor
    · rintro ⟨x,_,rfl⟩
      exact exp_pos _
    · intro hy
      exact ⟨log y/(2*π),mem_univ _,by dsimp only; rw [mul_div_cancel₀ _ hp.ne',exp_log hy]⟩
  have hd (x : ℝ) (_ : x ∈ (univ : Set ℝ)) :
      HasDerivWithinAt (fun u => exp (2*π*u)) (2*π*exp (2*π*x)) univ x := by
    simpa [mul_comm] using (((hasDerivAt_id' x).const_mul (2*π)).exp.hasDerivWithinAt
      (s := univ))
  have hm : MonotoneOn (fun u => exp (2*π*u)) univ :=
    fun _ _ _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hp.le)
  rw [← hi,integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ hd hm,
    setIntegral_univ]
  rfl

theorem pole_eq (G : Test) : pole G = ⟪constantVector,incomplete G⟫_ℂ := by
  have h1 (y : ℝ) : constant.coeff 0 y = 1 := by
    simp [constant,Wave.coeff,e,Real.volume_real_Ioc]
  have hc : (∫ z, incomplete G z ∂quotientArea) =
      ∫ y in Ioi (0:ℝ), G y / (y:ℂ)^2 := by
    have h := unfold_incomplete G constant
    simp only [h1,mul_one] at h
    simpa [probe,constant] using h
  have hk : (√(3/π)) * (2*π) = √6 * √(2*π) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow (√6),sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt (by positivity)]
    field_simp
    ring
  rw [constantVector_inner,hc,integral_log_height,pole]
  erw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he : exp (-π*x) * exp (-π*x) * exp (2*π*x) = 1 := by
    rw [← Real.exp_add,← Real.exp_add,show -π*x+-π*x+2*π*x = 0 by ring,exp_zero]
  have he' := congrArg Complex.ofReal he
  have hk' := congrArg Complex.ofReal hk
  simp only [residualWeight,logProfile,Complex.real_smul,Complex.ofReal_mul]
  simp only [Complex.ofReal_mul,Complex.ofReal_one] at he' hk'
  have hn : (exp (2*π*x):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  field_simp
  simp only [show π*x*2 = 2*π*x by ring,show π*2 = 2*π by ring,← neg_mul]
  linear_combination G (exp (2*π*x)) * (↑(√6):ℂ) * ↑(√(2*π)) * he' -
    G (exp (2*π*x)) * hk'

#print axioms pole_eq

end Maass.Kuz
