import Maass.Eisenstein

/-!
# Bounded-height tests on the modular surface

Cutoffs are dense in the quotient L² space. Every continuous automorphic
wave, even one outside L², pairs linearly with these tests.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ComplexConjugate
namespace Maass.Kuz

def heightTests : Submodule ℂ Surface where
  carrier := {v | BoundedHeight v}
  zero_mem' := ⟨0, (Lp.coeFn_zero ℂ 2 quotientArea).mono fun _ h _ => h⟩
  add_mem' := by
    rintro v w ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b,?_⟩
    filter_upwards [ha,hb,Lp.coeFn_add v w] with z hv hw h
    intro hz
    rw [h,Pi.add_apply,hv ((le_max_left a b).trans_lt hz),
      hw ((le_max_right a b).trans_lt hz),add_zero]
  smul_mem' := by
    rintro c v ⟨a,ha⟩
    refine ⟨a,?_⟩
    filter_upwards [ha,Lp.coeFn_smul c v] with z hv h
    intro hz
    rw [h,Pi.smul_apply,hv hz,smul_zero]

theorem l2_square {X : Type} [MeasurableSpace X] {μ : Measure X} (v : Lp ℂ 2 μ) :
    ‖v‖^2 = ∫ z, ‖v z‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

def below (n : ℕ) : Set Plane := {z | z.1 ≤ n}

lemma below_meas (n : ℕ) : MeasurableSet (below n) :=
  measurableSet_le measurable_fst measurable_const

def heightCut (v : Surface) (n : ℕ) : Surface :=
  ((Lp.memLp v).indicator (below_meas n)).toLp _

lemma heightCut_ae (v : Surface) (n : ℕ) :
    ⇑(heightCut v n) =ᵐ[quotientArea] (below n).indicator v :=
  ((Lp.memLp v).indicator (below_meas n)).coeFn_toLp

lemma heightCut_mem (v : Surface) (n : ℕ) : heightCut v n ∈ heightTests := by
  refine ⟨n,?_⟩
  filter_upwards [heightCut_ae v n] with z h
  intro hz
  exact h.trans (indicator_of_notMem (show z ∉ below n from not_le.mpr hz) _)

theorem heightCut_tendsto (v : Surface) : Tendsto (heightCut v) atTop (𝓝 v) := by
  let F := fun (n : ℕ) (z : Plane) => (below n)ᶜ.indicator (fun w => ‖v w‖^2) z
  have hi : Integrable (fun w => ‖v w‖^2) quotientArea :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp v).1).mp (Lp.memLp v)
  have h := tendsto_integral_of_dominated_convergence (μ := quotientArea) (F := F)
    (f := fun _ => (0:ℝ)) _ (fun n => (hi.indicator (below_meas n).compl).1) hi
    (fun n => ae_of_all _ fun z => by
      simp only [F,indicator]
      split <;> simp [Real.norm_of_nonneg (sq_nonneg _)])
    (ae_of_all _ fun z => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z.1)] with n hn
      exact (indicator_of_notMem (show z ∉ (below n)ᶜ from not_not.mpr hn) _).symm)
  rw [integral_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (show Tendsto (fun n => √(∫ z, F n z ∂quotientArea)) atTop (𝓝 0) by
    simpa using h.sqrt).congr fun n => ?_
  have he : ‖heightCut v n - v‖^2 = ∫ z, F n z ∂quotientArea := by
    rw [l2_square]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (heightCut v n) v,heightCut_ae v n] with z hs hz
    rw [hs,Pi.sub_apply,hz]
    by_cases h : z ∈ below n <;> simp [F,h]
  rw [← he,sqrt_sq (norm_nonneg _)]

theorem heightTests_dense : DenseRange heightTests.subtype := by
  intro v
  exact mem_closure_of_tendsto (heightCut_tendsto v) (Eventually.of_forall fun n =>
    ⟨⟨heightCut v n,heightCut_mem v n⟩,rfl⟩)


lemma Wave.rect_mem (W : Wave) (B : ℝ) :
    MemLp ((rect (1/2) B).indicator W) 2 area := by
  have hc : ContinuousOn W (rect (1/2) B) :=
    W.cont.mono fun z hz => ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hz.1.1,mem_univ _⟩
  have hm := (aestronglyMeasurable_indicator_iff (μ := area) (rect_meas B)).mpr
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
  rw [jac,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  by_cases hz : z ∈ rect (1/2) B
  · rw [indicator_of_mem hz,indicator_of_mem hz,Pi.mul_apply]
  rw [indicator_of_notMem hz,indicator_of_notMem hz]
  simp

lemma Wave.low_mem (W : Wave) (B : ℝ) :
    MemLp ({z : Plane | z.1 ≤ B}.indicator W) 2 quotientArea := by
  let i : Cell := .inl ()
  have hm : quotientArea.map (chart i) ≤ area :=
    (Measure.le_sum (fun j => quotientArea.map (chart j)) i).trans_eq fundamental.covers
  apply (((W.rect_mem B).mono_measure hm).comp_of_map (chart_meas i).aemeasurable).ae_eq
  filter_upwards [chart_bottom,fundamental.upper] with z hz h
  change (1/2 ≤ (chart i z).1 ∧ (chart i z).2 ∈ Icc (0:ℝ) 1) at hz
  have he : (chart i z).1 = z.1 := by
    simp [chart,i,mat,frac,point]
  have hh : chart i z ∈ rect (1/2) B ↔ z.1 ≤ B :=
    ⟨fun h => he ▸ h.1.2,fun h => ⟨⟨hz.1,he ▸ h⟩,hz.2⟩⟩
  simp only [Function.comp_apply,indicator,hh,mem_setOf_eq,W.invariant i z h]
  rfl

lemma Wave.probe_integrable (W : Wave) {v : Surface} (hv : BoundedHeight v) :
    Integrable (fun z => v z * conj (W z)) quotientArea := by
  obtain ⟨B,hB⟩ := hv
  let w := (W.low_mem B).toLp _
  apply (L2.integrable_inner (𝕜 := ℂ) w v).congr
  filter_upwards [hB,(W.low_mem B).coeFn_toLp] with z hz he
  change w z = _ at he
  rw [RCLike.inner_apply,he]
  by_cases h : z.1 ≤ B
  · rw [indicator_of_mem (show z ∈ {z : Plane | z.1 ≤ B} from h)]
  rw [hz (lt_of_not_ge h),zero_mul,zero_mul]

def probeMap (W : Wave) : heightTests →ₗ[ℂ] ℂ where
  toFun v := probe W v
  map_add' v w := by
    unfold probe
    rw [← integral_add (W.probe_integrable v.property) (W.probe_integrable w.property)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add v.val w.val] with z hz
    simp only [Submodule.coe_add,hz,Pi.add_apply,add_mul]
  map_smul' c v := by
    simp only [probe,RingHom.id_apply,smul_eq_mul]
    erw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c v.val] with z hz
    simp only [Submodule.coe_smul_of_tower,hz,Pi.smul_apply,smul_eq_mul,mul_assoc]

#print axioms heightTests_dense
#print axioms probeMap


/-- Finiteness follows by comparison with the strip above height 1/2. -/
instance quotientArea_finite : IsFiniteMeasure quotientArea := by
  let S := Ici (1/2:ℝ) ×ˢ Icc (0:ℝ) 1
  have hs : MeasurableSet S := measurableSet_Ici.prod measurableSet_Icc
  have hj : IntegrableOn (fun y : ℝ => 1/y^2) (Ici (1/2)) volume := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) (by norm_num : (0:ℝ) < 1/2)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h : 0 ≤ y := by exact (by norm_num : (0:ℝ) ≤ 1/2).trans (le_of_lt hy)
    rw [rpow_neg h,one_div]
    norm_num
  have hi : Integrable (S.indicator fun _ => (1:ℝ)) area := by
    rw [area,integrable_withDensity_iff_integrable_smul' jac_meas jac_lt,flat,Measure.prod_restrict]
    apply Integrable.mono_measure _ Measure.restrict_le_self
    have hh : IntegrableOn (fun z : Plane => 1/z.1^2) S (volume.prod volume) := by
      rw [IntegrableOn,← Measure.prod_restrict]
      exact Integrable.comp_fst hj _
    apply ((integrable_indicator_iff hs).mpr hh).congr
    filter_upwards with z
    rw [jac,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    by_cases hz : z ∈ S <;> simp [hz]
  let i : Cell := .inl ()
  have hm : quotientArea.map (chart i) ≤ area :=
    (Measure.le_sum (fun j => quotientArea.map (chart j)) i).trans_eq fundamental.covers
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  apply ((hi.mono_measure hm).comp_measurable (chart_meas i)).congr
  filter_upwards [chart_bottom] with z hz
  exact indicator_of_mem (show chart i z ∈ S from hz) _

def constantVector : Surface :=
  (memLp_const (μ := quotientArea) (p := 2) (↑(√(3/π)):ℂ)).toLp _

theorem constantVector_inner (v : Surface) :
    ⟪constantVector,v⟫_ℂ = (√(3/π):ℂ) * ∫ z, v z ∂quotientArea := by
  erw [L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(memLp_const (μ := quotientArea) (p := 2) (↑(√(3/π)):ℂ)).coeFn_toLp] with z hz
  change constantVector z = _ at hz
  rw [RCLike.inner_apply,hz,Complex.conj_ofReal,mul_comm]

#print axioms constantVector_inner

end Maass.Kuz
