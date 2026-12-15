import Maass.Theorem12

/-! # Recovering cumulative and smoothed bounds from the weighted mass -/

noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real MeasureTheory

namespace Maass.Density

/-- Basic properties of an enumeration of the spectrum, with bounded
eigenvalues for each fixed Hecke index. No growth rate for t is required. -/
structure Discrete (s : Spectrum) : Prop where
  nonnegative : ∀ u, 0 ≤ s.t u
  escapes : Tendsto s.t atTop atTop
  norm_pos : ∀ u, 0 < s.normSq u
  bounded : ∀ n, ∃ B : ℝ, ∀ u, ‖s.hecke u n‖ ≤ B

variable {s : Spectrum} {w : ℝ → ℝ}

lemma Discrete.weight (hd : Discrete s) (u : ℕ) : 0 ≤ harmonic s u :=
  div_nonneg (sq_nonneg _) (mul_pos (cosh_pos _) (hd.norm_pos u)).le

def MassLaw (s : Spectrum) (w : ℝ → ℝ) :=
  Tendsto (fun T : ℝ => trace s w T 1 / (T:ℂ)^2) atTop (𝓝 (massConst w:ℂ))

lemma weight_interval (hw : Admissible w) (he : Function.Even w) :
    ∃ a d δ : ℝ, 0 < a ∧ a < d ∧ 0 < δ ∧ ∀ x ∈ Set.Icc a d, δ ≤ w x := by
  obtain ⟨x,hx⟩ := hw.nonzero
  have h0 : x ≠ 0 := by
    intro h
    obtain ⟨A,_,hA⟩ := hw.decay
    exact hx (by simpa [h] using hA x)
  have hy : 0 < |x| := abs_pos.mpr h0
  have hp : 0 < w |x| := by
    have hx' := lt_of_le_of_ne (hw.nonneg x) (Ne.symm hx)
    rcases le_total 0 x with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h,he]
  have ht : ∀ᶠ y in 𝓝 |x|, w |x| / 2 < w y :=
    hw.continuous.continuousAt.eventually (lt_mem_nhds (by linarith))
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨|x|,|x|+ε/2,w |x|/2,hy,by linarith,by linarith,fun y h' => (h ?_).le⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h'.1)]
  linarith [h'.2]

def CutoffMass (s : Spectrum) (w : ℝ → ℝ) (T : ℝ) (u : ℕ) :=
  harmonic s u * w (s.t u / T)

lemma finite_mass (hd : Discrete s) (hw : Admissible w) (hl : MassLaw s w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ f : Finset ℕ,
      ∑ u ∈ f, CutoffMass s w T u ≤ C*T^2 := by
  have hp := hw.positive
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  have ht : Tendsto (fun T : ℝ => ‖trace s w T 1 / (T:ℂ)^2‖) atTop (𝓝 (massConst w)) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] using
      (show Tendsto _ _ _ from hl).norm
  refine ⟨massConst w + 1,by positivity,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one _)),
    hl.eventually (eventually_ne_nhds hn),eventually_gt_atTop (0:ℝ)] with T h h' hT
  intro f
  have he : trace s w T 1 = ((∑' u, CutoffMass s w T u):ℝ) := by
    simp only [trace,CutoffMass,if_true,mul_one,Complex.ofReal_tsum]
  have hs : Summable (CutoffMass s w T) := by
    by_contra hns
    exact h' (by rw [he,tsum_eq_zero_of_not_summable hns,Complex.ofReal_zero,zero_div])
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,he,
    Complex.norm_real,Real.norm_eq_abs] at h
  exact (hs.sum_le_tsum f (fun i _ => mul_nonneg (hd.weight i) (hw.nonneg _))).trans
    ((le_abs_self _).trans ((div_lt_iff₀ (by positivity)).mp h).le)


def Shells (s : Spectrum) (q B : ℝ) : Prop :=
  ∀ᶠ V : ℝ in atTop, ∀ f : Finset ℕ, (∀ i ∈ f, q*V < s.t i ∧ s.t i ≤ V) →
    ∑ i ∈ f, harmonic s i ≤ B * V^2

lemma shell_bound (hd : Discrete s) (hw : Admissible w) (he : Function.Even w)
    (hl : MassLaw s w) :
    ∃ q B : ℝ, 0 < q ∧ q < 1 ∧ 0 < B ∧ Shells s q B := by
  obtain ⟨a,d,δ,ha,had,hδ,h⟩ := weight_interval hw he
  obtain ⟨C,hc,hh⟩ := finite_mass hd hw hl
  have hd' := ha.trans had
  refine ⟨a/d,C/(δ*d^2),by positivity,(div_lt_one hd').mpr had,by positivity,?_⟩
  have ht : Tendsto (fun V : ℝ => V/d) atTop atTop := by
    simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr hd')
  filter_upwards [ht.eventually hh,eventually_gt_atTop (0:ℝ)] with V hV hp
  intro f hf
  apply le_of_mul_le_mul_left _ hδ
  calc
    _ ≤ ∑ i ∈ f, CutoffMass s w (V/d) i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      obtain ⟨h₁,h₂⟩ := hf i hi
      rw [mul_comm,CutoffMass]
      apply mul_le_mul_of_nonneg_left _ (hd.weight i)
      apply h
      constructor
      · rw [le_div_iff₀ (by positivity)]
        exact le_trans (le_of_eq (by ring)) h₁.le
      · rw [div_le_iff₀ (by positivity)]
        exact h₂.trans (le_of_eq (by field_simp))
    _ ≤ _ := (hV f).trans (le_of_eq (by field_simp))

def Cumulative (s : Spectrum) (C : ℝ) :=
  ∀ V : ℝ, 0 ≤ V → ∀ f : Finset ℕ, (∀ i ∈ f, s.t i ≤ V) →
    ∑ i ∈ f, harmonic s i ≤ C * (1 + V^2)

theorem cumulative_bound (hd : Discrete s) (hw : Admissible w) (he : Function.Even w)
    (hl : MassLaw s w) : ∃ C : ℝ, 0 < C ∧ Cumulative s C := by
  obtain ⟨q,B,hq,hq',hB,h⟩ := shell_bound hd hw he hl
  obtain ⟨Y,hY⟩ := eventually_atTop.mp h
  let y := max 1 Y
  have hy : 0 < y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.escapes.eventually (eventually_gt_atTop y))
  let D := ∑ i ∈ range N, harmonic s i
  have hD : 0 ≤ D := sum_nonneg fun i _ => hd.weight i
  have hr : 0 < 1-q^2 := by nlinarith
  let C := D + B/(1-q^2)
  have hc : 0 < C := by unfold C; positivity
  have hbc : B ≤ C * (1-q^2) := (div_le_iff₀ hr).mp (le_add_of_nonneg_left hD)
  have base (V : ℝ) (hv : V ≤ y) (f : Finset ℕ) (hf : ∀ i ∈ f, s.t i ≤ V) :
      ∑ i ∈ f, harmonic s i ≤ C * (1+V^2) := by
    have hfn : f ⊆ range N := by
      intro i hi
      exact mem_range.mpr (lt_of_not_ge (fun h' => (hN i h').not_ge ((hf i hi).trans hv)))
    refine (sum_le_sum_of_subset_of_nonneg hfn (fun i _ _ => hd.weight i)).trans ?_
    have hdc : D ≤ C := le_add_of_nonneg_right (by positivity)
    exact hdc.trans (le_mul_of_one_le_right hc.le (by nlinarith))
  refine ⟨C,hc,?_⟩
  intro V hp f hf
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const V
    |>.eventually (gt_mem_nhds (by simpa using hy : 0*V < y))).exists
  change q^k*V < y at hk
  induction k generalizing V f with
  | zero =>
    rw [pow_zero,one_mul] at hk
    exact base V hk.le f hf
  | succ k ih =>
    by_cases hv : V ≤ y
    · exact base V hv f hf
    let P := fun i => s.t i ≤ q*V
    have h1 := ih (q*V) (by positivity) (f.filter P)
      (fun i hi => (mem_filter.mp hi).2) (by rwa [← mul_assoc,← pow_succ])
    have h2 := hY V ((le_max_right 1 Y).trans (not_le.mp hv).le) (f.filter fun i => ¬ P i)
      (fun i hi => ⟨not_le.mp (mem_filter.mp hi).2,hf i (mem_filter.mp hi).1⟩)
    rw [← sum_filter_add_sum_filter_not f P]
    exact (add_le_add h1 h2).trans (by nlinarith [mul_le_mul_of_nonneg_right hbc (sq_nonneg V)])


lemma envelope_nonneg (s : Spectrum) (T : ℝ) (u : ℕ) : 0 ≤ envelope s T u :=
  mul_nonneg (abs_nonneg _) (sq_nonneg _)

lemma envelope_le (hd : Discrete s) (T : ℝ) (u : ℕ) : envelope s T u ≤ harmonic s u := by
  rw [envelope,abs_of_nonneg (hd.weight _)]
  exact mul_le_of_le_one_right (hd.weight _)
    (pow_le_one₀ (bump_pos _).le (bump_le _))

lemma envelope_large {T : ℝ} (ht : 0 < T) (i : ℕ) (hi : 3*T < s.t i) :
    envelope s T i ≤ (1/8:ℝ) * envelope s (2*T) i := by
  have h : 3 < s.t i / T := (lt_div_iff₀ ht).mpr hi
  rw [envelope,envelope,mul_left_comm (1/8:ℝ),show s.t i / (2*T) = s.t i / T / 2 by ring]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  generalize s.t i / T = x at *
  unfold bump
  field_simp
  nlinarith [show 0 ≤ (x^2-9)*(x^2+1) by apply mul_nonneg <;> nlinarith]

lemma smooth_finite (hd : Discrete s) {C : ℝ} (hc : 0 < C) (h : Cumulative s C)
    {T : ℝ} (ht : 1 ≤ T) (f : Finset ℕ) :
    ∑ i ∈ f, envelope s T i ≤ 20*C*T^2 := by
  have hT : 0 < T := by linarith
  have near (U : ℝ) (hu : 1 ≤ U) (g : Finset ℕ) (hg : ∀ i ∈ g, s.t i ≤ 3*U) :
      ∑ i ∈ g, envelope s U i ≤ 10*C*U^2 := by
    refine (sum_le_sum (fun i _ => envelope_le hd U i)).trans
      ((h (3*U) (by positivity) g hg).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ U^2 by nlinarith) hc.le]
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
    |>.atTop_mul_const hT).eventually
    (eventually_ge_atTop (∑ i ∈ f, s.t i))).exists
  have hu : ∀ i ∈ f, s.t i ≤ 2^k*T := fun i hi =>
    (single_le_sum (f := s.t) (fun j _ => hd.nonnegative j) hi).trans hk
  clear hk
  induction k generalizing T f with
  | zero =>
    simp only [pow_zero,one_mul] at hu
    refine (near T ht f (fun i hi => by linarith [hu i hi])).trans ?_
    gcongr; norm_num
  | succ k ih =>
    let P := fun i => s.t i ≤ 3*T
    let g := f.filter (fun i => ¬ P i)
    have hp := near T ht (f.filter P) (fun i hi => (mem_filter.mp hi).2)
    have hq : ∑ i ∈ g, envelope s T i ≤ 1/8*(20*C*(2*T)^2) := by
      have hg := ih (T := 2*T) (by linarith) g (by positivity)
        (fun i hi => by rw [← mul_assoc,← pow_succ]; exact hu i (mem_filter.mp hi).1)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 1/8))
      rw [mul_sum]
      exact sum_le_sum (fun i hi => envelope_large hT i (not_le.mp (mem_filter.mp hi).2))
    rw [← sum_filter_add_sum_filter_not f P]
    exact (add_le_add hp hq).trans (le_of_eq (by ring))




theorem weyl_upper (hd : Discrete s) (hw : Admissible w) (he : Function.Even w)
    (hl : MassLaw s w) : WeylUpper s := by
  obtain ⟨C,hc,h⟩ := cumulative_bound hd hw he hl
  refine ⟨20*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
  exact ⟨summable_of_sum_le (envelope_nonneg s T) (smooth_finite hd hc h ht),
    Real.tsum_le_of_sum_le (envelope_nonneg s T) (smooth_finite hd hc h ht)⟩

theorem trace_summable (hd : Discrete s) (hw : WindowBound w) (hy : WeylUpper s) :
    SpectralSummability s w := by
  obtain ⟨C,_,h⟩ := hy
  obtain ⟨A,ha,hw'⟩ := hw
  filter_upwards [h] with T hT
  intro n
  obtain ⟨B,hb⟩ := hd.bounded n
  have heig (u : ℕ) : ‖eig s u n‖ ≤ max B 1 := by
    unfold eig
    split
    · simp
    · exact (hb _).trans (le_max_left _ _)
  have hv (v : ℝ) : |w v| ≤ A * bump v ^ 2 := by
    refine (hw' v).trans ?_
    unfold bump
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show v^2 ≤ (1+v^2)^2 by nlinarith [sq_nonneg (v^2)]) ha.le]
  apply Summable.of_norm_bounded (hT.1.mul_left (A * max B 1))
  intro i
  rw [norm_mul,coeff,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hv _) (abs_nonneg _))
    (heig i) (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by unfold envelope; ring)

lemma even_window {h : ℂ → ℂ} (he : Function.Even h) : Function.Even (window h) := by
  intro v
  unfold window
  rw [Complex.ofReal_neg,neg_mul (v:ℂ),he,mul_neg,sinh_neg,neg_mul,neg_div_neg_eq]

#print axioms cumulative_bound
#print axioms weyl_upper
#print axioms trace_summable
end Maass.Density
