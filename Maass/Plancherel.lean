import Maass.Domain
import Maass.Archimedean

/-!
# Square-integrable modular lifts and the remaining spectral input
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set ModularGroup Filter Topology
open scoped UpperHalfPlane InnerProductSpace ComplexConjugate
namespace Maass.Kuz
open Maass.Density

variable (F : Test) {n : ℕ}

lemma high_zero (hn : 0 < n) : ∃ B : ℝ, ∀ y > B, ∀ x, poincare F n y x = 0 := by
  obtain ⟨a,ha,h⟩ := F.cut.small
  obtain ⟨B,hB⟩ := F.bounded
  refine ⟨max B (n/a),fun y hy x => ?_⟩
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hy
  have hy' := lt_trans (by positivity : (0:ℝ) < n/a) h2
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs (m : ℕ) (u : (ZMod (m+1))ˣ) (k : ℤ) :
      seed F n (frac (rep u k) (point x y)) = 0 := by
    by_contra hne
    have he := ne_elt F n (y,x) hy' m u k hne
    have hle : y ≤ |radiusSq n (m+1)|/a := (orb_bound F ha h hy' he).2
    unfold radiusSq at hle
    rw [abs_of_nonneg (by positivity)] at hle
    have h3 : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by simp
    exact h2.not_ge (hle.trans (div_le_div_of_nonneg_right
      (div_le_self (by positivity) (one_le_pow₀ h3)) ha.le))
  have he : B < n*y := h1.trans_le (le_mul_of_one_le_left hy'.le hn')
  simp only [poincare,shell,hs,tsum_zero,Finset.sum_const_zero,add_zero]
  simp [seed,hB _ he]

lemma rect_meas (B : ℝ) : MeasurableSet (rect (1/2) B) :=
  measurableSet_Icc.prod measurableSet_Icc

def truncated (F : Test) (n : ℕ) (B : ℝ) :=
  (rect (1/2) B).indicator (lift F n)

lemma trunc_mem (n : ℕ) (B : ℝ) : MemLp (truncated F n B) 2 area := by
  have hc : ContinuousOn (lift F n) (rect (1/2) B) := by
    have he : Continuous (fun z : Plane => e (-z.2)) := by unfold e; fun_prop
    have hh := (lift_cont F n (by norm_num : (0:ℝ) < 1/2) B).div he.continuousOn
      (fun z _ => Complex.exp_ne_zero _)
    unfold lift
    apply ContinuousOn.div_const
    apply hh.congr
    intro z _
    exact (mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)).symm
  have hm : AEStronglyMeasurable (truncated F n B) area :=
    (aestronglyMeasurable_indicator_iff (rect_meas B)).mpr
      (hc.aestronglyMeasurable (rect_meas B))
  rw [memLp_two_iff_integrable_sq_norm hm,area,
    integrable_withDensity_iff_integrable_smul' jac_meas jac_lt,flat,Measure.prod_restrict]
  have h0 : ContinuousOn (fun z : Plane => 1/z.1^2) (rect (1/2) B) :=
    continuousOn_const.div (by fun_prop) fun z hz =>
      pow_ne_zero _ (by linarith [hz.1.1] : z.1 ≠ 0)
  have hi := ((h0.mul (hc.norm.pow 2)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    (μ := volume.prod volume))
  apply Integrable.mono_measure _ Measure.restrict_le_self
  apply (integrable_indicator_iff (rect_meas B)).mpr hi |>.congr
  filter_upwards with z
  rw [jac,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,truncated]
  by_cases hz : z ∈ rect (1/2) B
  · rw [indicator_of_mem hz,indicator_of_mem hz,Pi.mul_apply]
  rw [indicator_of_notMem hz,indicator_of_notMem hz]
  simp


lemma chart_bottom :
    ∀ᵐ z ∂quotientArea, 1/2 ≤ (chart (.inl ()) z).1 ∧
      (chart (.inl ()) z).2 ∈ Icc (0:ℝ) 1 := by
  rw [quotientArea,ae_map_iff xy_meas.aemeasurable]
  · filter_upwards [ae_restrict_mem isOpen_fdo.measurableSet] with z hz
    have hv := three_lt_four_mul_im_sq_of_mem_fdo hz
    rw [chart_xy,deck_xy]
    constructor
    · simp only [mat,one_smul]
      nlinarith [z.im_pos]
    simp only [mat,one_smul,mem_Icc,Int.cast_sub,Int.cast_one]
    constructor <;> linarith [Int.le_ceil z.re,Int.ceil_lt_add_one z.re]
  have hm := chart_meas (.inl ())
  exact (measurableSet_le measurable_const hm.fst).inter (measurableSet_Icc.preimage hm.snd)

theorem lift_mem (hn : 0 < n) : MemLp (lift F n) 2 quotientArea := by
  let i : Cell := .inl ()
  have hm : quotientArea.map (chart i) ≤ area :=
    (Measure.le_sum (fun j => quotientArea.map (chart j)) i).trans_eq fundamental.covers
  obtain ⟨B,hB⟩ := high_zero F hn
  have hl := ((trunc_mem F n B).mono_measure hm).comp_of_map (chart_meas i).aemeasurable
  refine hl.ae_eq ?_
  filter_upwards [chart_bottom,chart_invariant fundamental F n i] with z hz hi
  change (1/2 ≤ (chart i z).1 ∧ (chart i z).2 ∈ Icc (0:ℝ) 1) at hz
  rw [Function.comp_apply,truncated,lift,← hi]
  by_cases hh : (chart i z).1 ≤ B
  · rw [indicator_of_mem (show chart i z ∈ rect (1/2) B from ⟨⟨hz.1,hh⟩,hz.2⟩)]
    rfl
  rw [indicator_of_notMem (show chart i z ∉ rect (1/2) B from fun h => hh h.1.2),
    hB _ (not_le.mp hh),zero_div]

abbrev Surface := Lp ℂ 2 quotientArea

def vector {n : ℕ} (hn : 0 < n) : Surface :=
  (lift_mem F hn).toLp (lift F n)

theorem vector_pair (G : Test) (hn : 0 < n) :
    ⟪vector G Nat.one_pos,vector F hn⟫_ℂ = strip G F n := by
  rw [L2.inner_def,← quotient_pair]
  apply integral_congr_ae
  filter_upwards [(lift_mem F hn).coeFn_toLp,(lift_mem G Nat.one_pos).coeFn_toLp]
    with z hz hz'
  rw [RCLike.inner_apply,vector,vector,hz,hz']
  rfl

#print axioms lift_mem
#print axioms vector_pair


/-- An automorphic function, with no global L² requirement. This also
allows non-square-integrable Eisenstein waves. -/
structure Wave where
  f : Plane → ℂ
  cont : ContinuousOn f (Ioi 0 ×ˢ univ)
  invariant : ∀ i z, 0 < z.1 → f (chart i z) = f z

instance : CoeFun Wave (fun _ => Plane → ℂ) := ⟨Wave.f⟩

def Wave.coeff (u : Wave) (n : ℕ) (y : ℝ) :=
  ∫ x in Ioc (0:ℝ) 1, e (n*x) * conj (u (y,x))

def probe (u : Wave) (f : Surface) := ∫ z, f z * conj (u z) ∂quotientArea

def against (F : Test) (n : ℕ) (u : Wave) (z : Plane) :=
  seed F n (point z.2 z.1) * conj (u z)

lemma against_int (u : Wave) (hn : 0 < n) : Integrable (against F n u) area := by
  rw [area,integrable_withDensity_iff_integrable_smul' jac_meas jac_lt]
  let f : Plane → ℂ := fun z => ((1/z.1^2:ℝ):ℂ) * against F n u z
  have he (z : Plane) : (jac z).toReal • against F n u z = f z := by
    rw [jac,ENNReal.toReal_ofReal (by positivity),Complex.real_smul]
  erw [funext he]
  obtain ⟨b,hb,h⟩ := F.cut.small
  obtain ⟨B,hB⟩ := F.bounded
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hx : 0 < b/n := by positivity
  have hc : ContinuousOn f (rect (b/n) (B/n)) := by
    have hd : ContinuousOn (fun z : Plane => 1/z.1^2) (rect (b/n) (B/n)) :=
      continuousOn_const.div (by fun_prop) fun z hz => pow_ne_zero _ (hx.trans_le hz.1.1).ne'
    have hu : ContinuousOn u.f (rect (b/n) (B/n)) :=
      u.cont.mono fun z hz => ⟨hx.trans_le hz.1.1,mem_univ _⟩
    have hf := F.cut.cont
    unfold f against seed point e
    fun_prop
  rw [flat,Measure.prod_restrict]
  refine (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).of_forall_diff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioc) ?_
  intro z hz
  have hv : F (n*z.1) = 0 := by
    by_cases hl : z.1 < b/n
    · exact h _ (by rw [mul_comm]; exact (lt_div_iff₀ hn').mp hl)
    have hh : B/n < z.1 := lt_of_not_ge fun hh =>
      hz.2 ⟨⟨le_of_not_gt hl,hh⟩,hz.1.2.1.le,hz.1.2.2⟩
    exact hB _ (by rw [mul_comm]; exact (div_lt_iff₀ hn').mp hh)
  simp [f,against,seed,hv]

theorem unfold_wave (u : Wave) (hn : 0 < n) :
    probe u (vector F hn) =
    (∫ y in Ioi (0:ℝ), F (n*y) * u.coeff n y / (y:ℂ)^2) / (√(n:ℝ):ℂ) := by
  have hh : probe u (vector F hn) = (∫ z, against F n u z ∂area) / (√(n:ℝ):ℂ) := by
    rw [probe,fundamental.integral (against_int F u hn)]
    erw [← integral_div]
    apply integral_congr_ae
    filter_upwards [fundamental.upper,(lift_mem F hn).coeFn_toLp] with z hz hv
    rw [vector,hv]
    simp only [against,seed_chart,u.invariant _ z hz,tsum_mul_right,cell_sum F n z hz,lift]
    ring
  rw [hh]
  congr 1
  have hi := (integrable_withDensity_iff_integrable_smul' jac_meas jac_lt).mp (against_int F u hn)
  rw [area,integral_withDensity_eq_integral_toReal_smul jac_meas jac_lt,flat,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with y
  unfold Wave.coeff
  erw [← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  erw [jac,ENNReal.toReal_ofReal (by positivity),Complex.real_smul,against,seed,
    im_point,re_point]
  push_cast
  ring

lemma probe_eq (u : Wave) (hn : 0 < n) (A : ℂ) (t : ℝ)
    (h : ∀ y : ℝ, 0 < y → u.coeff n y = A * (√y:ℂ) * waveK t (n*y)) :
    probe u (vector F hn) = A * modeIntegral F n t := by
  rw [unfold_wave,modeIntegral,← mul_div_assoc]
  erw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [h y hy]
  ring

#print axioms unfold_wave


def constant : Wave := ⟨fun _ => 1, continuousOn_const, fun _ _ _ => rfl⟩

lemma constant_zero (hn : 0 < n) (y : ℝ) : constant.coeff n y = 0 := by
  have hh := (parabolic (fun _ => 1) (n+1) y).2
  rw [if_neg (by omega : n+1 ≠ 1)] at hh
  have he (x : ℝ) : e (-x) * seed (fun _ => 1) (n+1) (point x y) = e (n*x) := by
    rw [seed,re_point,one_mul,← e_add]
    push_cast
    ring_nf
  simp only [he] at hh
  simpa [Wave.coeff,constant] using hh

lemma mean_zero (hn : 0 < n) : (∫ z, vector F hn z ∂quotientArea) = 0 := by
  have h := unfold_wave F constant hn
  simp only [constant_zero hn,mul_zero,zero_div,integral_zero,probe] at h
  simpa [constant] using h

def BoundedHeight (v : Surface) : Prop :=
  ∃ B : ℝ, ∀ᵐ z ∂quotientArea, B < z.1 → v z = 0

lemma vector_height (hn : 0 < n) : BoundedHeight (vector F hn) := by
  obtain ⟨B,hB⟩ := high_zero F hn
  refine ⟨B,?_⟩
  filter_upwards [(lift_mem F hn).coeFn_toLp] with z hz
  intro hy
  rw [vector,hz,lift,hB _ hy,zero_div]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {s : Spectrum} {b : HilbertBasis ℕ ℂ H}

/-- A spectral decomposition on the entire surface. The ordinary integral
against an Eisenstein wave is requested only below a bounded height.
The constant eigenfunction occupies a separate one-dimensional summand. -/
structure Plancherel (s : Spectrum) (b : HilbertBasis ℕ ℂ H) where
  analysis : Surface →ₗᵢ[ℂ] WithLp 2 (Space H × ℂ)
  cusp : ℕ → Wave
  eis : ℝ → Wave
  amp : ℝ → ℂ
  amp_sq : ∀ᵐ t : ℝ, ‖amp t‖^2 = density t
  constant_coord : ∀ v, (∫ z, v z ∂quotientArea) = (0:ℂ) →
    (analysis v).ofLp.2 = 0
  cusp_coord : ∀ v u, ⟪b u,(analysis v).ofLp.1.ofLp.1⟫_ℂ = probe (cusp u) v
  eis_coord : ∀ v, BoundedHeight v →
    ∀ᵐ t : ℝ, (analysis v).ofLp.1.ofLp.2 t = probe (eis t) v
  cusp_fourier : ∀ u n, 0 < n → ∀ y : ℝ, 0 < y →
    (cusp u).coeff n y = conj (s.first u) * eig s u n * (√y:ℂ) * waveK (s.t u) (n*y)
  eis_fourier : ∀ p, p.Prime → ∀ j : ℕ, ∀ᵐ t : ℝ, ∀ y : ℝ, 0 < y →
    (eis t).coeff (p^j) y = amp t * divisorWave p j t * (√y:ℂ) * waveK t ((p^j:ℕ)*y)

def Plancherel.image (d : Plancherel s b) (F : Test) (n : ℕ) : Space H :=
  if h : 0 < n then (d.analysis (vector F h)).ofLp.1 else 0

lemma Plancherel.image_eq (d : Plancherel s b) (hn : 0 < n) :
    d.image F n = (d.analysis (vector F hn)).ofLp.1 := dif_pos hn

def Plancherel.resolution (d : Plancherel s b) (hu : ∀ u, s.normSq u = 1) :
    Resolution s b where
  P := d.image
  amp := d.amp
  amp_sq := d.amp_sq
  unit := hu
  unfold_one G F n hn := by
    have h := d.analysis.inner_map_map (vector G Nat.one_pos) (vector F hn)
    rw [WithLp.prod_inner_apply,d.constant_coord _ (mean_zero F hn),
      inner_zero_right,add_zero,vector_pair] at h
    rw [d.image_eq _ hn,d.image_eq _ Nat.one_pos]
    exact h
  cuspidal F n hn u := by
    rw [d.image_eq _ hn,d.cusp_coord]
    exact probe_eq F (d.cusp u) hn _ _ (d.cusp_fourier u n hn)
  continuous_part F p hp j := by
    have hn := pow_pos hp.pos j
    rw [d.image_eq _ hn]
    filter_upwards [d.eis_coord _ (vector_height F hn),d.eis_fourier p hp j] with t ht h
    rw [ht]
    exact probe_eq F (d.eis t) hn _ _ h

#print axioms mean_zero
#print axioms Plancherel.resolution


variable [CompleteSpace H]

/-- The level-one identity from a spectral decomposition and local
integral identities. No trace formula is required as a hypothesis. -/
theorem Plancherel.kuznetsov {w : ℝ → ℝ} (d : Plancherel s b)
    (hu : ∀ u, s.normSq u = 1) (hd : Discrete s)
    (ht : ∀ᶠ Y in atTop, Nonempty (Transforms w Y)) :
    PrimePowerKuznetsov s w := by
  apply Maass.Kuz.kuznetsov (d.resolution hu) hd
  filter_upwards [ht] with Y h
  exact h.map Transforms.localFormula

#print axioms Plancherel.kuznetsov

end Maass.Kuz

open scoped ContDiff
namespace Maass.Density.Cuspidal
open Maass.Kuz

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {R : H →L[ℂ] H} {T : ℕ → H →L[ℂ] H}

/-- The density theorem with the geometric side unfolded on the modular
surface. The two spectral inputs are required on the same eigenbasis. -/
theorem KernelModel.from_plancherel (m : KernelModel μ R T)
    (first : H → ℂ) (zeros : H → ℕ → ℂ)
    {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (ht : ∀ᶠ Y in atTop, Nonempty (Transforms (window h) Y))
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
  apply m.from_mellin first zeros hm hw hc he hs _ hl
  intro b t a hr
  obtain ⟨d⟩ := hp b t a hr
  apply d.kuznetsov _ (hr.discrete m.compact first zeros) ht
  intro u
  simp [spectrum,b.orthonormal.1 u]

#print axioms KernelModel.from_plancherel

end Maass.Density.Cuspidal
