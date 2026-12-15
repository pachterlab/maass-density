import Maass.HeckeBounded

/-!
# Recovering the pointwise formula on continuous representatives

Square integrability of each summand follows from the two marginals of
the correspondence. No bound at the cusp is assumed for the wave.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Real Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Maass.Kuz
namespace Tri

variable {n : ℕ}

def eval (W : Wave) (z : Plane) : ℂ := if 0 < z.1 then W z else 0

lemma eval_eq (W : Wave) {z : Plane} (hz : 0 < z.1) : eval W z = W z := if_pos hz

lemma eval_meas (W : Wave) : Measurable (eval W) := by
  let S := {z : Plane | 0 < z.1}
  have hc : Continuous (fun z : S => W z) :=
    W.cont.comp_continuous continuous_subtype_val (fun z => ⟨z.property,mem_univ _⟩)
  apply measurable_of_restrict_of_restrict_compl (s := S)
    (measurableSet_lt measurable_const measurable_fst)
  · have he : S.restrict (eval W) = fun z : S => W z := funext fun z => eval_eq W z.property
    rw [he]
    exact hc.measurable
  · have he : Sᶜ.restrict (eval W) = fun _ => 0 := funext fun z => if_neg z.property
    rw [he]
    exact measurable_const

lemma act_meas (p : Rep n) : Measurable (act p) := by unfold act; fun_prop

lemma sheet_ae (p : Rep n) (W : Wave) :
    (eval W ∘ Prod.snd) =ᵐ[sheet p] (eval W ∘ act p) ∘ Prod.fst := by
  apply Measure.ae_sum_iff.mpr
  intro g
  have h := eval_meas W
  refine (ae_map_iff (graph_meas (p,g)).aemeasurable (measurableSet_eq_fun
    (h.comp measurable_snd) ((h.comp (act_meas p)).comp measurable_fst))).mpr ?_
  filter_upwards with z
  change eval W (xy (g • atH p z)) = eval W (act p (xy z))
  rw [← xy_atH,eval_eq W (z:=xy _) (g • atH p z).im_pos,
    eval_eq W (z:=xy (atH p z)) (atH p z).im_pos,W.automorphic]

variable {v : Surface} {W : Wave}

lemma sheet_pull (p : Rep n) (hw : ⇑v =ᵐ[quotientArea] W.f) :
    ⇑v ∘ Prod.snd =ᵐ[sheet p] (eval W ∘ act p) ∘ Prod.fst := by
  have h : ⇑v =ᵐ[quotientArea] eval W := by
    filter_upwards [hw,fundamental.upper] with z hz hp
    rw [eval_eq W hp,hz]
  have h' : ⇑v ∘ Prod.snd =ᵐ[law n] eval W ∘ Prod.snd :=
    by filter_upwards [(snd_preserving (n_pos p)).quasiMeasurePreserving.ae h] with z hz; exact hz
  have ha : sheet p ≪ law n := Measure.absolutelyContinuous_of_le_smul (sheet_le p)
  exact (h'.filter_mono ha.ae_le).trans (sheet_ae p W)

lemma summand_L2 (p : Rep n) (hw : ⇑v =ᵐ[quotientArea] W.f) :
    MemLp (eval W ∘ act p) 2 quotientArea := by
  have hl := (Lp.memLp v).comp_measurePreserving (snd_preserving (n_pos p))
  have hs := (memLp_congr_ae (sheet_pull p hw)).mp (hl.of_measure_le_smul (mult_ne_top n) (sheet_le p))
  have hm := (memLp_map_measure_iff
    ((eval_meas W).comp (act_meas p)).aestronglyMeasurable measurable_fst.aemeasurable).mpr hs
  rw [sheet_fst] at hm
  apply hm.of_measure_le_smul (by finiteness : (2:ℝ≥0∞)⁻¹ ≠ ⊤)
  rw [smul_smul,ENNReal.inv_mul_cancel (by norm_num) (by finiteness),one_smul]



def summand (p : Rep n) (hw : ⇑v =ᵐ[quotientArea] W.f) : Surface :=
  (summand_L2 p hw).toLp _

lemma summand_ae (p : Rep n) (hw : ⇑v =ᵐ[quotientArea] W.f) :
    ⇑(summand p hw) =ᵐ[quotientArea] W.f ∘ act p := by
  filter_upwards [(summand_L2 p hw).coeFn_toLp,fundamental.upper] with z hz h
  exact hz.trans (eval_eq _ (act_pos p h))

def integrand (v u : Surface) (z : Plane × Plane) := ⟪u z.1,v z.2⟫_ℂ

lemma sheet_integral (p : Rep n) (hw : ⇑v =ᵐ[quotientArea] W.f) (u : Surface) :
    ∫ z, integrand v u z ∂sheet p = 2 * ⟪u,summand p hw⟫_ℂ := by
  let f := fun z : Plane => ⟪u z,summand p hw z⟫_ℂ
  have hf : StronglyMeasurable f :=
    (Lp.stronglyMeasurable u).inner (Lp.stronglyMeasurable _)
  have he : integrand v u =ᵐ[sheet p] f ∘ Prod.fst := by
    have hs : ⇑(summand p hw) =ᵐ[(sheet p).map Prod.fst] eval W ∘ act p := by
      rw [sheet_fst]
      exact ((summand_L2 p hw).coeFn_toLp).filter_mono Measure.smul_absolutelyContinuous.ae_le
    filter_upwards [sheet_pull p hw,ae_of_ae_map measurable_fst.aemeasurable hs] with z h h'
    change ⟪u z.1,v z.2⟫_ℂ = ⟪u z.1,summand p hw z.1⟫_ℂ
    rw [h'.trans h.symm]
    rfl
  rw [integral_congr_ae he,show f ∘ Prod.fst = fun z : Plane × Plane => f z.1 from rfl,
    ← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,sheet_fst,integral_smul_measure,
    L2.inner_def]
  norm_num [f,two_smul,two_mul]
  rfl

lemma average_integral (hn : 0 < n) (v u : Surface) :
    Integrable (integrand v u) (law n) ∧
      ⟪u,average hn v⟫_ℂ = ∫ z, integrand v u z ∂law n := by
  have he : (fun z => ⟪left hn u z,right hn v z⟫_ℂ) =ᵐ[law n] integrand v u := by
    filter_upwards [Lp.coeFn_compMeasurePreserving u (fst_preserving hn),
      Lp.coeFn_compMeasurePreserving v (snd_preserving hn)] with z hu hv
    exact congrArg₂ (inner ℂ) hu hv
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) _ _).congr he,?_⟩
  rw [average,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    L2.inner_def]
  exact integral_congr_ae he

#print axioms summand_L2
#print axioms sheet_integral



lemma total_integral (hn : 0 < n) (hw : ⇑v =ᵐ[quotientArea] W.f) (u : Surface) :
    (Fintype.card (Rep n):ℂ) * ⟪u,average hn v⟫_ℂ =
      ∑ p : Rep n, ⟪u,summand p hw⟫_ℂ := by
  obtain ⟨hi,he⟩ := average_integral hn v u
  have ht : Integrable (integrand v u) (total n) := by
    rw [total_eq_law hn]
    exact hi.smul_measure (mult_ne_top n)
  have hh : ∫ z, integrand v u z ∂total n = 2 * ∑ p : Rep n, ⟪u,summand p hw⟫_ℂ := by
    rw [total] at ht ⊢
    rw [integral_sum_measure ht,tsum_fintype,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => sheet_integral p hw u
  rw [total_eq_law hn,integral_smul_measure,← he] at hh
  have hmul (x : ℂ) : (mult n).toReal • x = ((Fintype.card (Rep n):ℂ)*2) * x := by
    rw [Complex.real_smul]
    simp only [mult,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,
      Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  have hh' := (hmul ⟪u,average hn v⟫_ℂ).symm.trans hh
  apply mul_left_cancel₀ (two_ne_zero (α:=ℂ))
  rw [← hh']
  ring

lemma operator_eq (hn : 0 < n) (hw : ⇑v =ᵐ[quotientArea] W.f) :
    operator n v = (↑(√n):ℂ)⁻¹ • ∑ p : Rep n, summand p hw := by
  apply ext_inner_left ℂ
  intro u
  rw [operator,dif_pos hn,ContinuousLinearMap.smul_apply,inner_smul_right,inner_smul_right,
    inner_sum,mul_assoc,total_integral hn hw u]

lemma sum_ae {ι : Type} (s : Finset ι) (f : ι → Surface) :
    ⇑(∑ i ∈ s, f i) =ᵐ[quotientArea] fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero ℂ 2 quotientArea
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i),ih] with z hz h
    rw [hz,Pi.add_apply,h]

theorem operator_ae (n : ℕ) (hw : ⇑v =ᵐ[quotientArea] W.f) :
    ⇑(operator n v) =ᵐ[quotientArea] (W.hecke n).f := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [operator]
    filter_upwards [Lp.coeFn_zero ℂ 2 quotientArea] with z hz
    simp [Wave.hecke,heckeValue]
    exact hz
  rw [operator_eq hn hw]
  filter_upwards [Lp.coeFn_smul (↑(√n):ℂ)⁻¹ (∑ p : Rep n, summand p hw),
    sum_ae Finset.univ (fun p : Rep n => summand p hw),
    ae_all_iff.mpr (fun p : Rep n => summand_ae p hw)] with z h h' he
  change _ = heckeValue W n z.1 z.2
  rw [h,Pi.smul_apply,smul_eq_mul,h',heckeValue_sum]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun p _ => he p)

#print axioms operator_ae



theorem cuspHecke_ae (n : ℕ) (v : levelCusp) (W : Wave) (hw : ⇑v.val =ᵐ[quotientArea] W.f) :
    ⇑(cuspHecke n v).val =ᵐ[quotientArea] (W.hecke n).f := by
  have he := operator_ae n hw
  have hc : operator n v.val ∈ levelCusp := by
    apply (levelCusp_iff_zero he).mpr
    exact fun _ hy => W.hecke_zero ((levelCusp_iff_zero hw).mp v.property) n hy
  have eq : (cuspHecke n v).val = operator n v.val := by
    rw [cuspHecke,Submodule.adjoint_subtypeL]
    exact Submodule.starProjection_eq_self_iff.mpr hc
  rw [eq]
  exact he

#print axioms cuspHecke_ae

end Tri


theorem Joint.with_operators {ι : Type} (f : Family ι levelCusp) (j : ι)
    (hj : f.op j = cuspReflection) (k : ℕ → ι) (hk : ∀ n, 1 < n → f.op (k n) = Tri.cuspHecke n)
    (hm : ∀ (v : levelCusp) (χ : ι → ℂ), v ≠ 0 → (∀ i, f.op i v = χ i • v) →
      ∃ (W : Wave) (t : ℝ) (A : ℂ), ⇑v.val =ᵐ[quotientArea] W.f ∧
        0 ≤ t ∧ ∀ y : ℝ, 0 < y → W.coeff 1 y = conj A * (√y:ℂ) * waveK t y) :
    Nonempty ModeBasis := by
  refine with_hecke f j hj k ?_ hm
  intro n hn
  rw [hk n hn]
  exact Tri.cuspHecke_ae n

#print axioms Joint.with_operators

end Maass.Kuz
