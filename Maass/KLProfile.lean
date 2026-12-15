import Maass.KLDeform

/-!
# The actual inverse integral is an admissible height profile

The bound proved by contour shift gives continuity at zero, both power
bounds and the absolute moment required by geometric unfolding. At
positive heights we use dominated convergence in the original integral.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate ContDiff
namespace Maass.Kuz
open Maass.Density

variable {g h : ℂ → ℂ} {M : ℕ} {T : ℝ}

lemma waveK_cont (t : ℝ) {y : ℝ} (hy : 0 < y) : ContinuousAt (waveK t) y := by
  let F := fun v x : ℝ => sch (π*v) t x
  have hi : ContinuousAt (fun v => ∫ x, F v x) y := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := F y)
      (fun x => exp (-(π*(y/2)/4)*x^2)) (.of_forall fun _ => by unfold F sch; fun_prop)
      ?_ (integrable_exp_neg_mul_sq (by positivity)) ?_
    · filter_upwards [lt_mem_nhds (show y/2 < y by linarith)] with v hv
      refine ae_of_all _ fun x => ?_
      have h (s : ℝ) := sch_norm (π*v) s x 0
      have h' : ‖F v x‖ = exp (-(π*v*(exp x + exp (-x)))) := by simpa [F,line] using h t
      rw [h',exp_le_exp]
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left (le_of_lt hv) pi_pos.le)
        (two_cosh x) (by positivity) (mul_nonneg pi_pos.le (by linarith))
      linarith
    filter_upwards with x
    exact (show Continuous (fun v => F v x) by unfold F sch; fun_prop).continuousAt
  apply (hi.const_mul (1/2:ℂ)).congr
  filter_upwards [lt_mem_nhds hy] with v hv
  exact (wave_integral t hv).symm

lemma inverse_cont_pos (hw : PaleyWiener h M) (hm : 1 ≤ M) (hg : Differentiable ℂ g)
    (he : Function.Even g) (hr : ∀ x : ℝ, conj (g x) = g x) (hs : ∀ z, h z = g z ^ 2)
    (ht : 1 ≤ T) {y : ℝ} (hy : 0 < y) :
    ContinuousAt (inverseKL (signedFactor g T)) y := by
  let A := signedFactor g T
  obtain ⟨C,d,b,hc,hd,hb0,hb,h⟩ :=
    spectral_decay ht (hw.data.fast hm) (signed_factor_eq hw hm hg he hr hs T)
  have hc' : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith,hb⟩
  let L := fun v : ℝ => C/π^2 * √v * ‖waveK 0 (v*cos b)‖
  have hl : ContinuousAt L y :=
    (by fun_prop : ContinuousAt (fun v : ℝ => C/π^2 * √v) y).mul
      ((waveK_cont 0 (mul_pos hy hc')).comp (f := fun v => v*cos b) (by fun_prop)).norm
  have hi : ContinuousAt (fun v => ∫ t, synthesis A v t) y := by
    refine tendsto_integral_filter_of_dominated_convergence (F := synthesis A)
      (f := synthesis A y) (fun t => (L y+1) * tailFactor d t) ?_ ?_
      ((tail_integral hd).const_mul _) ?_
    · filter_upwards [lt_mem_nhds hy] with v hv
      exact (inverse_converges hw hm hg he hr hs ht hv).aestronglyMeasurable
    · filter_upwards [lt_mem_nhds hy,hl.eventually (gt_mem_nhds
        (show L y < L y+1 by linarith))] with v hv hL
      exact ae_of_all _ fun t => (synthesis_bound hb0 hb h hv t).trans
        (mul_le_mul_of_nonneg_right (le_of_lt hL) (by unfold tailFactor; positivity))
    filter_upwards with t
    exact (show ContinuousAt (fun v : ℝ =>
        (↑(t*sinh (π*t)*A t/π^2):ℂ) * (√v:ℂ)) y by fun_prop).mul (waveK_cont t hy)
  have hc'' : ContinuousAt (fun v => conj (∫ t, synthesis A v t)) y :=
    (continuous_star.continuousAt.comp hi)
  refine hc''.congr ?_
  filter_upwards [lt_mem_nhds hy] with v hv
  exact (if_pos hv).symm

lemma inverse_cont (hw : PaleyWiener h M) (hm : 1 ≤ M) (hg : Differentiable ℂ g)
    (he : Function.Even g) (hr : ∀ x : ℝ, conj (g x) = g x) (hs : ∀ z, h z = g z ^ 2)
    (ht : 1 ≤ T) : Continuous (inverseKL (signedFactor g T)) := by
  obtain ⟨C,c,hC,hc,h⟩ := inverse_bound hw hg he hr hs ht
  refine continuous_iff_continuousAt.mpr fun y => ?_
  rcases lt_trichotomy y 0 with hy|rfl|hy
  · refine (continuousAt_const (y := (0:ℂ))).congr ?_
    filter_upwards [gt_mem_nhds hy] with v hv
    exact (if_neg (not_lt.mpr (le_of_lt hv))).symm
  · have hp : 0 < heightPower := by rw [heightPower_eq]; norm_num
    rw [ContinuousAt,show inverseKL (signedFactor g T) 0 = 0 by simp [inverseKL]]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have he' : Tendsto (fun v : ℝ => C * |v|^heightPower) (𝓝 0) (𝓝 0) := by
      simpa [zero_rpow hp.ne'] using
        ((Real.continuous_rpow_const hp.le).comp continuous_abs).continuousAt
          (x := (0:ℝ)) |>.tendsto.const_mul C
    refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_) he'
    by_cases hv : 0 < v
    · rw [abs_of_pos hv]
      exact (h v hv).trans (mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.mpr (by nlinarith)))
    simp only [inverseKL,if_neg hv,norm_zero]
    positivity
  exact inverse_cont_pos hw hm hg he hr hs ht hy


private lemma power_envelope {y c s : ℝ} (hy : 0 < y) (hc : 0 < c)
    (hs : s ≤ heightPower) (hs' : heightPower - s ≤ 1) :
    y^heightPower * exp (-c*y) ≤ (1+1/c) * y^s := by
  rcases le_total y 1 with hy'|hy'
  · have he := exp_le_one_iff.mpr (show -c*y ≤ 0 by nlinarith)
    rw [mul_comm (1+1/c)]
    exact mul_le_mul (rpow_le_rpow_of_exponent_ge hy hy' hs)
      (he.trans (by simp [hc.le])) (exp_pos _).le (by positivity)
  have he : y ≤ (1+1/c)*exp (c*y) := by
    have h1 : c*y ≤ exp (c*y) := by linarith [Real.add_one_le_exp (c*y)]
    have h2 := (le_div_iff₀ hc).mpr (show y*c ≤ exp (c*y) by rwa [mul_comm])
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith [exp_pos (c*y)]
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),
    mul_right_comm,← div_le_iff₀ (by positivity),← Real.rpow_sub hy]
  exact (rpow_le_rpow_of_exponent_le hy' hs').trans (by rwa [rpow_one])

theorem inverse_profile (hw : PaleyWiener h M) (hm : 1 ≤ M) (hg : Differentiable ℂ g)
    (he : Function.Even g) (hr : ∀ x : ℝ, conj (g x) = g x) (hs : ∀ z, h z = g z ^ 2)
    (ht : 1 ≤ T) : ∃ F : Profile, F.f = inverseKL (signedFactor g T) := by
  let F := inverseKL (signedFactor g T)
  have hF : Continuous F := inverse_cont hw hm hg he hr hs ht
  obtain ⟨C,c,hC,hc,h⟩ := inverse_bound hw hg he hr hs ht
  have he' (y s : ℝ) (hy : 0 < y) (hs : s ≤ heightPower) (hs' : heightPower - s ≤ 1) :
      ‖F y‖ ≤ C*(1+1/c) * y^s := by
    rw [mul_assoc]
    apply (h y hy).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (power_envelope hy hc hs hs') hC.le
  refine ⟨⟨F,hF,C*(1+1/c),by positivity,?_,?_,?_⟩,rfl⟩
  · intro y hy
    exact he' y a hy (by norm_num [heightPower_eq,a]) (by norm_num [heightPower_eq,a])
  · intro y hy
    simpa only [Real.rpow_sub hy,rpow_one] using he' y (1-a) hy
      (by norm_num [heightPower_eq,a]) (by norm_num [heightPower_eq,a])
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -1 < heightPower - (1+a) by norm_num [heightPower_eq,a]) (le_refl (1:ℝ)) hc
  simp only [rpow_one] at hi
  unfold IntegrableOn at *
  refine (hi.const_mul C).mono' (by unfold envelope; apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  rw [envelope,Real.norm_of_nonneg (by positivity),Real.rpow_sub hy,Real.rpow_add hy,rpow_one]
  apply (div_le_div_of_nonneg_right (h y hy) (by positivity)).trans_eq
  ring

#print axioms inverse_profile


/-- Pairing of the explicit inverse integral with its Weyl translate.
This expression takes no profile as input. -/
def inverseOrbit (A : ℝ → ℝ) (r : ℝ) :=
  (∫ y in Ioi (0:ℝ), conj (inverseKL A y) / (y:ℂ)^2 * radial (inverseKL A) r y) / (√r:ℂ)

def KernelIdentities (A : ℝ → ℝ) : Prop :=
  (∀ t, hat (inverseKL A) t = ↑(A t)) ∧
  (∀ r : ℝ, 0 < r → inverseOrbit A r = cosineKernel A r)

def KernelIdentitiesFor (h : ℂ → ℂ) : Prop :=
  ∀ g : ℂ → ℂ, Differentiable ℂ g → Function.Even g →
      (∀ x : ℝ, conj (g x) = g x) → (∀ z, h z = g z ^ 2) →
      ∀ᶠ T : ℝ in atTop, KernelIdentities (signedFactor g T)

theorem inversion_of_identities (hw : PaleyWiener h M) (hm : 1 ≤ M)
    (hi : KernelIdentitiesFor h) : InversionFor h := by
  intro g hg he hr hs
  filter_upwards [hi g hg he hr hs,eventually_ge_atTop (1:ℝ)] with T hT ht
  obtain ⟨F,hF⟩ := inverse_profile hw hm hg he hr hs ht
  refine ⟨⟨F,hF,hT.1,fun r hr' => ?_⟩⟩
  unfold pairF dualF
  rw [hF]
  exact hT.2 r hr'

#print axioms inversion_of_identities

end Maass.Kuz

open scoped ContDiff
namespace Maass.Density.Cuspidal
open Maass.Kuz

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {R : H →L[ℂ] H} {T : ℕ → H →L[ℂ] H}

/-- The only local inputs here are two integral identities. Admissibility
of the inverse integral is a consequence of the window hypotheses. -/
theorem KernelModel.from_identities (m : KernelModel μ R T)
    (first : H → ℂ) (zeros : H → ℕ → ℂ)
    {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hi : KernelIdentitiesFor h)
    (hp : ∀ b t a, Realizes R T b t a →
      Nonempty (Plancherel (spectrum b t a first zeros) b))
    (hl : ∀ b t a, Realizes R T b t a →
      Nonempty (Explicit.MellinData (spectrum b t a first zeros))) :
    ∃ (b : HilbertBasis ℕ ℂ H) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ),
      Realizes R T b t a ∧
      let s := spectrum b t a first zeros
      Discrete s ∧ (∀ᶠ Y : ℝ in atTop, trace s (window h) Y 1 ≠ 0) ∧
      Tendsto (average s (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
      Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
        atTop (𝓝 (F 0 + test F 0 / 2)) := by
  exact m.from_inversion first zeros hm hw hc he hs
    (inversion_of_identities hw (by omega) hi) hp hl

#print axioms KernelModel.from_identities

end Maass.Density.Cuspidal
