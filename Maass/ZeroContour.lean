/-
The dominated differentiation argument adapts an idea from Anthropic's
zeta23, under Apache-2.0. See THIRD_PARTY.md for the source and changes.
-/
import Maass.Contour
import Maass.TracePowers

/-!
# A weighted contour for the zeros in the one-level statistic

The vertical parameter in the test is complex. The finite and infinite sum
identities below allow zeros anywhere in the closed critical strip.
-/

noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset MeasureTheory
open scoped ContDiff
open Maass.Contour
namespace Maass.Density.Explicit

variable {F : ℝ → ℂ} {b T : ℝ}

/-- The weight in the per-form zero statistic, written as a Laplace transform. -/
def weight (F : ℝ → ℂ) (T : ℝ) (z : ℂ) :=
  laplace F (↑(2*log T : ℝ) * (z - 1/2))

theorem weight_eq_test (F : ℝ → ℂ) (T : ℝ) (z : ℂ) :
    weight F T z = test F (↑(2*log T : ℝ) * (z - 1/2) / (2*π*Complex.I)) := by
  unfold weight laplace test
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  field_simp [Complex.I_ne_zero,Real.pi_ne_zero]

/-- Differentiate the compactly supported Laplace integral. -/
theorem laplace_entire (hc : Continuous F) (hf : tsupport F ⊆ Set.Icc (-b) b) :
    Differentiable ℂ (laplace F) := by
  have hcs : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc (Set.Subset.trans subset_closure hf)
  intro w
  let D := |b| * Real.exp (|b| * (‖w‖ + 1))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Metric.ball w 1) (x₀ := w)
    (F := fun z (v : ℝ) => F v * Complex.exp (v*z))
    (F' := fun z (v : ℝ) => F v * (Complex.exp (v*z) * v))
    (bound := fun v : ℝ => ‖F v‖ * D)
    (Metric.ball_mem_nhds w one_pos)
    (Eventually.of_forall fun z => (Continuous.aestronglyMeasurable (by fun_prop)))
    ((Continuous.integrable_of_hasCompactSupport (by fun_prop) hcs.mul_right))
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun v => fun z hz => ?_)
    ((hc.norm.integrable_of_hasCompactSupport hcs.norm).mul_const D)
    (Eventually.of_forall fun v => fun z _ => ?_)
  · exact h.2.differentiableAt
  · by_cases hv : F v = 0
    · simp [hv]
    have hvb : |v| ≤ |b| := (abs_le.mpr (hf (subset_closure
      (show v ∈ Function.support F from hv)))).trans (le_abs_self _)
    have hw : ‖z‖ ≤ ‖w‖ + 1 := by
      rw [Metric.mem_ball,Complex.dist_eq] at hz
      linarith [norm_sub_norm_le z w]
    have hre : ((v:ℂ)*z).re ≤ |b| * (‖w‖+1) := by
      apply (Complex.re_le_norm _).trans
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      gcongr
    rw [norm_mul,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,mul_comm _ |v|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hvb (Real.exp_le_exp.mpr hre)
      (Real.exp_pos _).le (abs_nonneg _)) (norm_nonneg _)
  · simpa using (((hasDerivAt_id' z).const_mul (v:ℂ)).cexp.const_mul (F v))

theorem weight_analytic (hc : Continuous F) (hf : tsupport F ⊆ Set.Icc (-b) b) :
    AnalyticOnNhd ℂ (weight F T) Set.univ :=
  entire_analytic ((laplace_entire hc hf).comp (show Differentiable ℂ
    (fun z : ℂ => (↑(2*log T : ℝ) : ℂ) * (z-1/2)) by fun_prop))

lemma weight_shift (F : ℝ → ℂ) (T : ℝ) (z : ℂ) :
    weight F T z = shift F T (z.re-1/2) z.im := by
  have he : z - 1/2 = ↑(z.re-1/2 : ℝ) + Complex.I*z.im := by
    apply Complex.ext <;> simp
  unfold weight shift
  rw [he]

theorem weight_reflect (he : Function.Even F) (T : ℝ) (z : ℂ) :
    weight F T (1-z) = weight F T z := by
  unfold weight laplace
  rw [← integral_neg_eq_self (fun v : ℝ => F v * Complex.exp
    (v * (↑(2*log T : ℝ) * (1-z-1/2))))]
  apply integral_congr_ae
  filter_upwards with v
  rw [he,Complex.ofReal_neg]
  congr 2
  ring

/-- The same list of zeros (with repetitions) is used on every rectangle.
The multiplicity is the order of the analytic function at the point. -/
structure ZeroList (L : ℂ → ℂ) (ρ : ℕ → ℂ) where
  entire : Differentiable ℂ L
  strip : ∀ z, L z = 0 → z.re ∈ Set.Icc (0:ℝ) 1
  zero : ∀ j, L (ρ j) = 0
  cutoff : ℝ → Finset ℕ
  mem : ∀ j Y, j ∈ cutoff Y ↔ |(ρ j).im| ≤ Y
  mult : ∀ z : ℂ, ∀ Y : ℝ, |z.im| ≤ Y →
    #{j ∈ cutoff Y | ρ j = z} = analyticOrderNatAt L z

variable {L : ℂ → ℂ} {ρ : ℕ → ℂ}

/-- The right edge is at c > 1 and the left edge is its reflection. -/
def lo (c Y : ℝ) : ℂ := ↑(1-c : ℝ) + ↑(-Y)*Complex.I
def hi (c Y : ℝ) : ℂ := ↑c + ↑Y*Complex.I

def integrand (L : ℂ → ℂ) (F : ℝ → ℂ) (T : ℝ) (z : ℂ) :=
  weight F T z * logDeriv L z

variable {c Y : ℝ}

lemma re_edges (hc : 1 < c) (Y : ℝ) : (lo c Y).re ≤ (hi c Y).re := by
  simp [lo,hi]; linarith

lemma im_edges (hy : 0 < Y) (c : ℝ) : (lo c Y).im ≤ (hi c Y).im := by
  simp [lo,hi]; linarith

lemma in_box (hc : 1 < c) (hy : 0 < Y) (z : ℂ) :
    z ∈ Complex.Rectangle (lo c Y) (hi c Y) ↔
      z.re ∈ Set.Icc (1-c) c ∧ |z.im| ≤ Y := by
  rw [Complex.Rectangle,Complex.mem_reProdIm,Set.uIcc_of_le (re_edges hc Y),
    Set.uIcc_of_le (im_edges hy c),abs_le]
  simp [lo,hi,Set.mem_Icc]

/-- A finite contour counts every occurrence in the zero list, including
multiplicities. No convergence of the infinite zero sum is assumed. -/
theorem ZeroList.rectangle (q : ZeroList L ρ) (hF : Continuous F)
    (hf : tsupport F ⊆ Set.Icc (-b) b) (hc : 1 < c) (hy : 0 < Y)
    (hB : ∀ z ∈ RectangleBorder (lo c Y) (hi c Y), L z ≠ 0) (T : ℝ) :
    RectangleIntegral' (integrand L F T) (lo c Y) (hi c Y) =
      ∑ j ∈ q.cutoff Y, weight F T (ρ j) := by
  classical
  have hL := (entire_analytic q.entire).mono
    (Set.subset_univ (Complex.Rectangle (lo c Y) (hi c Y)))
  have h0 : lo c Y ∈ RectangleBorder (lo c Y) (hi c Y) :=
    Or.inl (Or.inl (Or.inl ⟨Set.left_mem_uIcc,rfl⟩))
  let Z := (Zeta23.Analytic.finite_zeros_rectangle hL
    (rectangleBorder_subset_rectangle _ _ h0) (hB _ h0)).toFinset
  have hz (z : ℂ) : z ∈ Z ↔ z ∈ Complex.Rectangle (lo c Y) (hi c Y) ∧ L z = 0 := by
    simp [Z]
  have hm : ∀ j ∈ q.cutoff Y, ρ j ∈ Z := by
    intro j hj
    obtain ⟨ha,hb⟩ := q.strip _ (q.zero j)
    exact (hz _).mpr ⟨(in_box hc hy _).mpr ⟨⟨by linarith,by linarith⟩,
      (q.mem _ _).mp hj⟩,q.zero j⟩
  unfold integrand
  rw [Zeta23.Analytic.rectangleIntegral'_mul_logDeriv (re_edges hc _) (im_edges hy _) hL
    ((weight_analytic hF hf).mono (Set.subset_univ _)) hB Z
    (fun z h => by simp [hz,h]) (fun z h => ((hz _).mp h).1)]
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro z h
  have hc' := q.mult z Y ((in_box hc hy _).mp ((hz z).mp h).1).2
  rw [← hc',← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

theorem ZeroList.exhausts (q : ZeroList L ρ) : Tendsto q.cutoff atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro X Y h j hj
    exact (q.mem j Y).mpr (((q.mem j X).mp hj).trans h)
  · exact fun j => ⟨_, (q.mem j _).mpr le_rfl⟩

/-- Quadratic growth suffices. The constant may depend on the form. -/
def ZeroList.Quadratic (q : ZeroList L ρ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ V : ℝ, 1 ≤ V → ((q.cutoff V).card : ℝ) ≤ C * V^2

/-- Finite sums of absolute values are uniformly bounded. On the shell
k ≤ |Im ρ| < k+1 the transform decays as k⁻⁴, while the entire box
contains at most C(k+1)² zeros. The central box is kept separate. -/
theorem ZeroList.summable (q : ZeroList L ρ) (hq : q.Quadratic)
    (hc : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hb : 0 < b) (hr : b < 2) (ht : 1 < T) (hl : 1 < log T) :
    Summable (fun j => weight F T (ρ j)) := by
  obtain ⟨C,hC,hcount⟩ := hq
  let W := fun j => ‖weight F T (ρ j)‖
  let N := fun j => ⌊|(ρ j).im|⌋₊
  let D := 16 * shiftSize (deriv (deriv F)) * T^2
  have hD : 0 ≤ D := by
    have := shiftSize_nonneg (deriv (deriv F))
    unfold D
    positivity
  have bound (s : Finset ℕ) (k : ℕ) (hk : k ≠ 0) :
      ∑ j ∈ s.filter (fun j => N j = k), W j ≤ 4*C*D * (1 / (k:ℝ)^2) := by
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have hsub : s.filter (fun j => N j = k) ⊆ q.cutoff (2*k) := by
      intro j hj
      have h := Nat.lt_floor_add_one |(ρ j).im|
      rw [← show N j = ⌊|(ρ j).im|⌋₊ from rfl,(mem_filter.mp hj).2] at h
      exact (q.mem _ _).mpr (by linarith)
    have hsize : ((s.filter (fun j => N j = k)).card : ℝ) ≤ C * (2*k:ℝ)^2 :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans (hcount _ (by linarith))
    refine le_trans (sum_le_sum (g := fun _ => D / (k:ℝ)^4) ?_) ?_
    · intro j hj
      have hk0 := (mem_filter.mp hj).2
      have hy : (k:ℝ) ≤ |(ρ j).im| := hk0 ▸ Nat.floor_le (abs_nonneg _)
      obtain ⟨ha,hb'⟩ := q.strip _ (q.zero j)
      unfold W
      rw [weight_shift]
      exact fourth_decay hc hf hb hr ht hl (abs_le.mpr ⟨by linarith,by linarith⟩)
        (by linarith) (by linarith [abs_nonneg (ρ j).im])
    · rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ D / (k:ℝ)^4)).trans_eq ?_
      field_simp
      ring
  have hmaj := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (4*C*D)
  apply Summable.of_norm
  refine summable_of_sum_le (fun i => norm_nonneg _) (c :=
    ∑ j ∈ q.cutoff 1, W j + ∑' k : ℕ, 4*C*D * (1 / (k:ℝ)^2)) ?_
  intro s
  change ∑ j ∈ s, W j ≤ _
  have hmap : ∀ j ∈ s, N j ∈ insert 0 (s.image N) :=
    fun j hj => mem_insert_of_mem (mem_image_of_mem N hj)
  rw [← sum_fiberwise_of_maps_to hmap,← add_sum_erase _ _ (mem_insert_self _ _)]
  apply add_le_add
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => norm_nonneg _)
    intro j hj
    have h := Nat.lt_floor_add_one |(ρ j).im|
    change |(ρ j).im| < (N j : ℝ) + 1 at h
    rw [(mem_filter.mp hj).2,Nat.cast_zero,zero_add] at h
    exact (q.mem _ _).mpr h.le
  · exact (sum_le_sum fun k hk => bound s k (mem_erase.mp hk).1).trans
      (hmaj.sum_le_tsum _ (fun k _ => by positivity))

/-- The functional equation for a self-dual completion. -/
def Symmetry (L : ℂ → ℂ) : Prop := ∃ ε : ℂ, ε ≠ 0 ∧ ∀ z, L (1-z) = ε * L z

lemma integrand_reflect (hd : Differentiable ℂ L) (hs : Symmetry L)
    (he : Function.Even F) (T : ℝ) (z : ℂ) :
    integrand L F T (1-z) = -integrand L F T z := by
  obtain ⟨ε,hε,hs⟩ := hs
  have heq : L ∘ (fun w : ℂ => 1-w) = (fun w => ε * L w) := funext hs
  have h := logDeriv_comp (f := L) (g := fun w : ℂ => 1-w) (x := z)
    (hd _) (by fun_prop)
  rw [heq,logDeriv_const_mul z ε hε,((hasDerivAt_id' z).const_sub 1).deriv,
    mul_neg_one] at h
  rw [integrand,integrand,weight_reflect he,h,mul_neg,neg_neg]

def vertical (L : ℂ → ℂ) (F : ℝ → ℂ) (T c t : ℝ) :=
  integrand L F T (c + t*Complex.I)

lemma reflect_edge (hd : Differentiable ℂ L) (hs : Symmetry L)
    (he : Function.Even F) (T c Y : ℝ) :
    VIntegral (integrand L F T) (1-c) (-Y) Y =
      -VIntegral (integrand L F T) c (-Y) Y := by
  have h : (fun y : ℝ => integrand L F T (↑(1-c:ℝ) + y*Complex.I)) =
      fun y : ℝ => -vertical L F T c (-y) := by
    funext y
    unfold vertical
    rw [← integrand_reflect hd hs he]
    push_cast
    congr 1
    ring
  unfold VIntegral
  rw [h,intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg,neg_neg,smul_neg]
  rfl

/-- It suffices to stay away from zeros at a sequence of heights.
Both the heights and the implied constant may depend on the completion. -/
def AtHeight (L : ℂ → ℂ) (c K Y : ℝ) : Prop :=
  ∀ z : ℂ, z.re ∈ Set.Icc (1-c) c → |z.im| = Y →
    L z ≠ 0 ∧ ‖logDeriv L z‖ ≤ K * Y

def GoodHeights (L : ℂ → ℂ) (c : ℝ) : Prop :=
  ∃ (K : ℝ) (ys : ℕ → ℝ), 0 < K ∧ Tendsto ys atTop atTop ∧
    ∀ᶠ n in atTop, AtHeight L c K (ys n)

lemma ZeroList.boundary (q : ZeroList L ρ) (hc : 1 < c) (hy : 0 < Y)
    {K : ℝ} (h : AtHeight L c K Y) :
    ∀ z ∈ RectangleBorder (lo c Y) (hi c Y), L z ≠ 0 := by
  intro z hz hz0
  have hx := ((in_box hc hy z).mp (rectangleBorder_subset_rectangle _ _ hz)).1
  obtain ⟨ha,hb⟩ := q.strip z hz0
  apply (h z hx ?_).1 hz0
  simp only [RectangleBorder,Set.mem_union,Complex.mem_reProdIm,Set.mem_singleton_iff,
    lo,hi,Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,
    Complex.ofReal_re,Complex.add_im,Complex.mul_I_im,zero_add] at hz
  rcases hz with (((⟨_,h1⟩|⟨h1,_⟩)|⟨_,h1⟩)|⟨h1,_⟩)
  · rw [h1,abs_neg,abs_of_pos hy]
  · linarith
  · rw [h1,abs_of_pos hy]
  · linarith

lemma weight_bound (hF : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hb : 0 < b) (ht : 1 < T) (hl : 1 < log T)
    {z : ℂ} (hx : z.re ∈ Set.Icc (1-c) c) :
    ‖weight F T z‖ ≤ shiftSize F * T^(2*b*c) * bump z.im := by
  rw [weight_shift]
  refine (shift_decay hF hf hl (one_pos.trans ht) _ _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by unfold bump; positivity)
  apply mul_le_mul_of_nonneg_left _ (shiftSize_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le ht.le
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    (by positivity)

lemma horizontal_limit (hF : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hb : 0 < b) (ht : 1 < T) (hl : 1 < log T) (hc : 1 < c)
    {K : ℝ} (hK : 0 < K) {ys : ℕ → ℝ} (hy : Tendsto ys atTop atTop)
    (hg : ∀ᶠ n in atTop, AtHeight L c K (ys n)) (u : ℝ → ℝ)
    (hu : ∀ y, 0 < y → |u y| = y) :
    Tendsto (fun n => HIntegral (integrand L F T) (1-c) c (u (ys n))) atTop (𝓝 0) := by
  let D := shiftSize F * T^(2*b*c)
  have hD : 0 ≤ D := mul_nonneg (shiftSize_nonneg _) (by positivity)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have he : Tendsto (fun n => D * K / ys n * |c-(1-c)|) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_const_nhds (x := D*K)).div_atTop hy).mul_const |c-(1-c)|
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [hg,hy.eventually (eventually_gt_atTop 0)] with n hn hn'
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le (by linarith : 1-c ≤ c)] at hx
  let z : ℂ := x + u (ys n)*Complex.I
  have hx' : z.re ∈ Set.Icc (1-c) c := by
    simpa [z] using (show x ∈ Set.Icc (1-c) c from ⟨hx.1.le,hx.2⟩)
  have him : |z.im| = ys n := by simpa [z] using hu _ hn'
  change ‖integrand L F T z‖ ≤ _
  rw [integrand,norm_mul]
  refine (mul_le_mul (weight_bound hF hf hb ht hl hx') (hn z hx' him).2
    (norm_nonneg _) (mul_nonneg hD (by unfold bump; positivity))).trans ?_
  change D * bump z.im * (K * ys n) ≤ _
  rw [bump,← sq_abs z.im,him]
  field_simp
  nlinarith [mul_nonneg hD hK.le]

/-- The oriented vertical integrals contribute equally. The horizontal
integrals tend to zero. This is the only source of the factor 1/π. -/
theorem ZeroList.hasSum (q : ZeroList L ρ) (hq : q.Quadratic)
    (hs : Symmetry L) (hc : 1 < c) (hg : GoodHeights L c)
    (hF : ContDiff ℝ ∞ F) (he : Function.Even F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hb : 0 < b) (hr : b < 2) (ht : 1 < T) (hl : 1 < log T)
    (hi' : Integrable (vertical L F T c)) :
    HasSum (fun j => test F (↑(2*log T : ℝ) * (ρ j - 1/2) / (2*π*Complex.I)))
      ((π:ℂ)⁻¹ * ∫ y, vertical L F T c y) := by
  obtain ⟨K,ys,hK,hy,hg⟩ := hg
  have hbot := horizontal_limit hF hf hb ht hl hc hK hy hg (fun y => -y)
    (by intro y h; simp [abs_of_pos h])
  have htop := horizontal_limit hF hf hb ht hl hc hK hy hg id (fun _ h => abs_of_pos h)
  have hv := (intervalIntegral_tendsto_integral hi'
    (tendsto_neg_atTop_atBot.comp hy) hy).const_smul Complex.I
  have hlim := ((((hbot.sub htop).add hv).sub hv.neg).const_smul (1 / (2*π*Complex.I)))
  have hzero := q.summable hq hF hf hb hr ht hl
  have hc' : Tendsto (fun n => ∑ j ∈ q.cutoff (ys n), weight F T (ρ j))
      atTop (𝓝 (∑' j, weight F T (ρ j))) := hzero.hasSum.comp (q.exhausts.comp hy)
  have heq := tendsto_nhds_unique hc' (hlim.congr' (show ∀ᶠ n in atTop, _ = _ from by
    filter_upwards [hg,hy.eventually (eventually_gt_atTop 0)] with n hn hn'
    rw [← q.rectangle hF.continuous hf hc hn' (q.boundary hc hn' hn) T]
    simp only [RectangleIntegral',RectangleIntegral,lo,hi,Complex.add_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,add_zero,Complex.ofReal_re,Complex.add_im,
      Complex.mul_I_im,zero_add,reflect_edge q.entire hs he,Function.comp_apply,id_eq]
    rfl))
  have heq' : (∑' j, weight F T (ρ j)) = (π:ℂ)⁻¹ * ∫ y, vertical L F T c y := by
    rw [heq]
    simp only [smul_eq_mul]
    field_simp [Complex.I_ne_zero,Real.pi_ne_zero]
    ring
  rw [← heq']
  simpa only [weight_eq_test] using hzero.hasSum

/-- The completion and its zeros are shared across all tests and scales.
The right line can be taken far enough right for absolute convergence. -/
structure Completion (s : Spectrum) where
  L : ℕ → ℂ → ℂ
  c : ℝ
  right : 1 < c
  zeros : ∀ u, ZeroList (L u) (s.rho u)
  count : ∀ u, (zeros u).Quadratic
  fe : ∀ u, Symmetry (L u)
  heights : ∀ u, GoodHeights (L u) c

#print axioms ZeroList.rectangle
#print axioms ZeroList.summable
#print axioms ZeroList.hasSum
end Maass.Density.Explicit
