import Maass.Orbital

/-!
# Unfolding the inner product

Use height first, then horizontal coordinate. A chart applies the
coset representative and reduces the real part into (0,1].
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter Topology Finset
open scoped ComplexConjugate InnerProductSpace
namespace Maass.Kuz

abbrev Plane := ℝ × ℝ
abbrev Positive := Σ m : ℕ, (ZMod (m+1))ˣ × ℤ
abbrev Cell := Unit ⊕ Positive

def mat : Cell → Gamma
  | .inl _ => 1
  | .inr ⟨_,u,k⟩ => rep u k

def fold (x : ℝ) := x + (↑(1-⌈x⌉:ℤ):ℝ)
def chart (i : Cell) (z : Plane) : Plane :=
  let w := frac (mat i) (point z.2 z.1)
  (w.im,fold w.re)

lemma chart_meas (i : Cell) : Measurable (chart i) := by
  unfold chart fold frac point
  fun_prop

variable (G F : Test)

def onCell (F : Test) (n : ℕ) (z : Plane) (i : Cell) :=
  seed F n (frac (mat i) (point z.2 z.1))

lemma e_shift (x : ℝ) (k : ℤ) (n : ℕ) : e (n*(x+k)) = e (n*x) := by
  rw [mul_add,e_add,show (n:ℝ)*k = (↑((n:ℤ)*k):ℝ) by push_cast; rfl,e_int,mul_one]

lemma seed_chart (n : ℕ) (z : Plane) (i : Cell) :
    seed F n (point (chart i z).2 (chart i z).1) = onCell F n z i := by
  simp only [chart,seed,onCell,im_point,re_point,fold,e_shift]

lemma ne_elt (n : ℕ) (z : Plane) (hy : 0 < z.1) (m : ℕ) (u : (ZMod (m+1))ˣ) (k : ℤ)
    (hne : onCell F n z (.inr ⟨m,u,k⟩) ≠ 0) :
    orbital F (radiusSq n (m+1)) z.1 (z.2+k+u.val.val/((m+1:ℕ):ℝ)) ≠ 0 := by
  intro he
  have h := translate F n u k z.2 hy
  rw [he,mul_zero] at h
  exact hne ((mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _))

lemma cell_sum (n : ℕ) (z : Plane) (hy : 0 < z.1) :
    (∑' i, onCell F n z i) = poincare F n z.1 z.2 := by
  let f := onCell F n z
  obtain ⟨a,ha,h⟩ := F.cut.small
  have hs : Summable (f ∘ (Sum.inr : Positive → Cell)) := by
    apply Summable.of_norm
    refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨?_,?_⟩
    · intro m
      refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun u => ?_,(hasSum_fintype _).summable⟩
      let t := z.2 + u.val.val/((m+1:ℕ):ℝ)
      obtain ⟨N,hN⟩ := exists_nat_gt (|radiusSq n (m+1)|/a + |t|)
      refine summable_of_ne_finset_zero (s := Icc (-(N:ℤ)) (N:ℤ)) ?_
      intro k hk
      rw [norm_eq_zero]
      by_contra hne
      obtain ⟨hl,hu⟩ := abs_le.mp (orb_bound F ha h hy (ne_elt F n z hy m u k hne)).1
      have h' : -(N:ℝ) ≤ (k:ℝ) ∧ (k:ℝ) ≤ N := by
        unfold t at *
        constructor <;> linarith [le_abs_self (z.2+u.val.val/((m+1:ℕ):ℝ)),
          neg_le_abs (z.2+u.val.val/((m+1:ℕ):ℝ))]
      exact hk (mem_Icc.mpr (by exact_mod_cast h'))
    · obtain ⟨N,hN⟩ := exists_nat_gt (n/(z.1*a))
      refine summable_of_ne_finset_zero (s := range N) ?_
      intro m hm
      refine Eq.trans (tsum_congr (g := fun _ => (0:ℝ)) ?_) (by simp)
      rintro ⟨u,k⟩
      rw [norm_eq_zero]
      by_contra hne
      have hle := (orb_bound F ha h hy (ne_elt F n z hy m u k hne)).2
      unfold radiusSq at hle
      rw [abs_of_nonneg (by positivity),le_div_iff₀ ha,le_div_iff₀ (by positivity),
        mul_comm,← le_div_iff₀ (by positivity : 0 < z.1*a)] at hle
      have h1 : (N:ℝ) ≤ m := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hm))
      push_cast at hle
      nlinarith [hN.trans_le h1]
  rw [Summable.tsum_sum (f := f) ((hasSum_fintype _).summable) hs,tsum_fintype]
  have h0 : frac 1 (point z.2 z.1) = point z.2 z.1 := by simp [frac]
  simp only [Fintype.sum_unique,f,onCell,mat,h0,poincare]
  congr 1
  change ∑' p : Positive, (f ∘ Sum.inr) p = _
  rw [hs.tsum_sigma]
  apply tsum_congr
  intro m
  rw [(hs.sigma_factor m).tsum_prod,tsum_fintype]
  rfl


def rect (b B : ℝ) := Set.Icc b B ×ˢ Set.Icc (0:ℝ) 1

lemma period_cont {b : ℝ} (hb : 0 < b) (B r t : ℝ) :
    ContinuousOn (fun z : Plane => ∑' k : ℤ, orbital F r z.1 (z.2 + k + t)) (rect b B) := by
  obtain ⟨a,ha,h⟩ := F.cut.small
  obtain ⟨N,hN⟩ := exists_nat_gt (|r|/a + |t| + 1)
  let s := Icc (-(N:ℤ)) (N:ℤ)
  refine ContinuousOn.congr (f := fun z : Plane => ∑ k ∈ s,
    orbital F r z.1 (z.2+k+t)) (continuousOn_finset_sum s ?_) ?_
  · intro k _
    have hf := F.cut.cont
    have hd : ContinuousOn (fun z : Plane => -(r:ℂ)/point (z.2+k+t) z.1) (rect b B) :=
      continuousOn_const.div (by unfold point; fun_prop)
        fun z hz => point_ne _ (hb.trans_le hz.1.1)
    unfold orbital e
    fun_prop
  · intro z hz
    refine tsum_eq_sum fun k hk => ?_
    by_contra hne
    obtain ⟨hl,hu⟩ := abs_le.mp (orb_bound F ha h (hb.trans_le hz.1.1) hne).1
    have h' : -(N:ℝ) ≤ (k:ℝ) ∧ (k:ℝ) ≤ N := by
      constructor <;> linarith [hz.2.1,hz.2.2,le_abs_self t,neg_le_abs t]
    exact hk (mem_Icc.mpr (by exact_mod_cast h'))

lemma lift_cont (n : ℕ) {b : ℝ} (hb : 0 < b) (B : ℝ) :
    ContinuousOn (fun z : Plane => e (-z.2) * poincare F n z.1 z.2) (rect b B) := by
  obtain ⟨N,hN⟩ := large_c F n F.cut hb
  refine ContinuousOn.congr (f := fun z : Plane => e (-z.2)*seed F n (point z.2 z.1) +
    ∑ m ∈ range N, e (-z.2)*shell F n (m+1) z.1 z.2) (ContinuousOn.add ?_ ?_) ?_
  · have hf := F.cut.cont
    unfold seed point e
    fun_prop
  · refine continuousOn_finset_sum _ ?_
    intro m _
    refine ContinuousOn.congr (f := fun z => ∑ u : (ZMod (m+1))ˣ, phase n u *
      ∑' k : ℤ, orbital F (radiusSq n (m+1)) z.1 (z.2 + k + u.val.val/((m+1:ℕ):ℝ)))
      ?_ ?_
    · apply continuousOn_finset_sum
      intro u _
      exact continuousOn_const.mul (period_cont F hb B (radiusSq n (m+1))
        (u.val.val/((m+1:ℕ):ℝ)))
    exact fun z hz => shell_elt (c := m+1) F n z.2 (hb.trans_le hz.1.1)
  · intro z hz
    simp only [poincare,mul_add,← tsum_mul_left]
    exact congrArg (_ + ·) (tsum_eq_sum fun m hm =>
      (hN m (by simpa using hm) _ hz.1.1).1 z.2)

def flat : Measure Plane :=
  (volume.restrict (Set.Ioi (0:ℝ))).prod (volume.restrict (Set.Ioc (0:ℝ) 1))

def jac (z : Plane) := ENNReal.ofReal (1 / z.1^2)
def area := flat.withDensity jac

lemma jac_meas : Measurable jac := by unfold jac; fun_prop
lemma jac_lt : ∀ᵐ z ∂flat, jac z < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top

def pairing (n : ℕ) (z : Plane) : ℂ :=
  conj (seed G 1 (point z.2 z.1)) * poincare F n z.1 z.2

lemma jac_pairing (n : ℕ) (z : Plane) :
    (jac z).toReal • pairing G F n z = dual G z.1 * (e (-z.2) * poincare F n z.1 z.2) := by
  have he : conj (e z.2) = e (-z.2) := by
    rw [e,e,← Complex.exp_conj]
    simp [show (starRingEnd ℂ) 2 = 2 by rw [map_ofNat]]
  simp only [jac,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/z.1^2),
    Complex.real_smul,pairing,seed,re_point,im_point,Nat.cast_one,one_mul,
    map_mul,he,dual]
  push_cast
  ring


lemma pairing_integrable (n : ℕ) : Integrable (pairing G F n) area := by
  rw [area,integrable_withDensity_iff_integrable_smul' jac_meas jac_lt]
  erw [funext (jac_pairing G F n)]
  obtain ⟨b,hb,h⟩ := G.cut.small
  obtain ⟨B,hB⟩ := G.bounded
  have hd : ContinuousOn (fun z : Plane => dual G z.1) (rect b B) := by
    have hc := G.cut.cont
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun z hz =>
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hb.trans_le hz.1.1).ne'))
  have hc := hd.mul (lift_cont F n hb B)
  rw [flat,Measure.prod_restrict]
  refine (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).of_forall_diff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioc) ?_
  intro z hz
  have he : G z.1 = 0 := by
    by_cases hl : z.1 < b
    · exact h _ hl
    exact hB _ (lt_of_not_ge fun ht => hz.2 ⟨⟨le_of_not_gt hl,ht⟩,hz.1.2.1.le,hz.1.2.2⟩)
  simp [dual,he]

lemma pairing_eq (n : ℕ) :
    (∫ z, pairing G F n z ∂area) / (√(n:ℝ):ℂ) = strip G F n := by
  have hi := (integrable_withDensity_iff_integrable_smul' jac_meas jac_lt).mp
    (pairing_integrable G F n)
  rw [area,integral_withDensity_eq_integral_toReal_smul jac_meas jac_lt,
    flat,integral_prod _ hi,strip]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  unfold coeff
  erw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => jac_pairing G F n (y,x)

/-- A hyperbolic quotient measure tiles the strip once under the charts. -/
structure Tiling (μ : Measure Plane) : Prop where
  upper : ∀ᵐ z ∂μ, 0 < z.1
  covers : Measure.sum (fun i => μ.map (chart i)) = area

variable {μ : Measure Plane}

lemma Tiling.integral (q : Tiling μ) {h : Plane → ℂ} (hi : Integrable h area) :
    (∫ z, h z ∂area) = ∫ z, ∑' i, h (chart i z) ∂μ := by
  rw [← q.covers] at hi ⊢
  obtain ⟨hc,hs⟩ := integrable_sum_measure_iff.mp hi
  have hm (i : Cell) := (chart_meas i).aemeasurable (μ := μ)
  have ht (i : Cell) : (∫ z, ‖h z‖ ∂μ.map (chart i)) =
      ∫ z, ‖h (chart i z)‖ ∂μ := integral_map (hm i) (hc i).norm.1
  simp only [ht] at hs
  rw [integral_sum_measure hi,← integral_tsum_of_summable_integral_norm
    (F := fun i z => h (chart i z)) (fun i => (hc i).comp_aemeasurable (hm i)) hs]
  exact tsum_congr fun i => integral_map (hm i) (hc i).1

def invariant (μ : Measure Plane) (F : Test) (n : ℕ) :=
  ∀ i, ∀ᵐ z ∂μ, poincare F n (chart i z).1 (chart i z).2 = poincare F n z.1 z.2

def lift (F : Test) (n : ℕ) (z : Plane) := poincare F n z.1 z.2 / (√(n:ℝ):ℂ)

theorem unfold_quotient (q : Tiling μ) (n : ℕ) (hn : invariant μ F n) :
    (∫ z, lift F n z * conj (lift G 1 z) ∂μ) = strip G F n := by
  rw [← pairing_eq, q.integral (pairing_integrable G F n)]
  erw [← integral_div]
  apply integral_congr_ae
  filter_upwards [q.upper,ae_all_iff.mpr hn] with z hz hi
  simp only [pairing,seed_chart,hi,tsum_mul_right,← Complex.conj_tsum,
    cell_sum G 1 z hz,lift,Nat.cast_one,sqrt_one,Complex.ofReal_one,div_one]
  ring

#print axioms unfold_quotient

end Maass.Kuz
