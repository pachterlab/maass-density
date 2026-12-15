import Maass.AxisInversion

/-!
# A weighted strip estimate from square integrability on the surface

On the fundamental domain the translated heights have a summable
majorant to every real power σ > 1. Truncate the identity cell at
height b to avoid a growth requirement at the cusp.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology MeasureTheory ModularGroup UpperHalfPlane
open scoped ComplexConjugate InnerProductSpace UpperHalfPlane
namespace Maass.Kuz
namespace StripWeight

variable {σ b : ℝ}

lemma region : ∀ᵐ z ∂quotientArea, 1/2 ≤ z.1 ∧ |z.2| ≤ 1 := by
  rw [quotientArea,ae_map_iff xy_meas.aemeasurable]
  · filter_upwards [ae_restrict_mem isOpen_fdo.measurableSet] with z hz
    change 1/2 ≤ z.im ∧ |z.re| ≤ 1
    exact ⟨by nlinarith [three_lt_four_mul_im_sq_of_mem_fdo hz,z.im_pos],by linarith [hz.2]⟩
  exact (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le (measurable_snd.abs) measurable_const)

lemma cell_bound {x y : ℝ} (hy : 1/2 ≤ y) (hx : |x| ≤ 1)
    (m : ℕ) (u : (ZMod (m+1))ˣ) (k : ℤ) :
    (chart (.inr ⟨m,u,k⟩) (y,x)).1 ≤ 8 / ((↑(m+1:ℕ):ℝ)^2 * (|(k:ℝ)|+1)) := by
  let c : ℝ := ↑(m+1:ℕ)
  have hc : 0 < c := by unfold c; positivity
  have hy' : 0 < y := by linarith
  let v : ℝ := (u.val.val:ℝ)/c
  let w := point (x+k+v) y
  have he : (chart (.inr ⟨m,u,k⟩) (y,x)).1 = (-(↑(radiusSq 1 (m+1)):ℂ)/w).im := by
    have hh := congrArg Complex.im (scaled_frac 1 u k x hy')
    simp only [Nat.cast_one,one_mul,Complex.add_im,Complex.ofReal_im,zero_add] at hh
    exact hh
  have hv : |v| ≤ 1 := by
    unfold v; rw [abs_of_nonneg (by positivity),div_le_one hc]
    unfold c
    exact_mod_cast (ZMod.val_lt u.val).le
  have hw : y ≤ ‖w‖ := by simpa [w] using Complex.im_le_norm w
  have hw' : |x+k+v| ≤ ‖w‖ := by simpa [w] using Complex.abs_re_le_norm w
  have hk : |(k:ℝ)|+1 ≤ 8*‖w‖ := by
    obtain ⟨h1,h2⟩ := abs_le.mp hw'
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hv).1,(abs_le.mp hv).2]
  rw [he]
  refine (Complex.im_le_norm _).trans ?_
  rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,radiusSq,Nat.cast_one,
    abs_of_nonneg (by positivity)]
  have hpos : 0 < ‖w‖ := hy'.trans_le hw
  field_simp
  linarith




def vertical (σ : ℝ) (k : ℤ) := 1/(|(k:ℝ)|+1)^σ
def major (σ b : ℝ) : Cell → ℝ
  | .inl _ => b^σ
  | .inr ⟨m,_,k⟩ => 8^σ / (↑(m+1:ℕ):ℝ)^(2*σ) * vertical σ k

lemma vert_sum (hs : 1 < σ) : Summable (vertical σ) := by
  have hh := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [vertical] using hh

set_option maxHeartbeats 600000 in
lemma major_sum (hs : 1 < σ) (b : ℝ) : Summable (major σ b) := by
  apply Summable.sum
  · exact (hasSum_fintype _).summable
  have hv := vert_sum hs
  have hn (k : ℤ) : 0 ≤ vertical σ k := by unfold vertical; positivity
  have hV : 0 ≤ ∑' k, vertical σ k := tsum_nonneg hn
  let f := fun m : ℕ => 8^σ / (↑(m+1:ℕ):ℝ)^(2*σ)
  have hf (m) : 0 ≤ f m := by unfold f; positivity
  change Summable (fun p : Positive => f p.1 * vertical σ p.2.2)
  rw [summable_sigma_of_nonneg (fun p => mul_nonneg (hf _) (hn _))]
  constructor
  · intro m
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (hf _) (hn _))]
    exact ⟨fun _ => hv.mul_left (f m),(hasSum_fintype _).summable⟩
  · have hsum := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (show 1 < 2*σ-1 by linarith))
    refine Summable.of_nonneg_of_le (fun m => tsum_nonneg fun p => mul_nonneg (hf _) (hn _))
      ?_ ((hsum.mul_left (8^σ)).mul_right (∑' k, vertical σ k))
    intro m
    have hp : Summable (fun p : (ZMod (m+1))ˣ × ℤ => f m * vertical σ p.2) :=
      (summable_prod_of_nonneg (fun p => mul_nonneg (hf _) (hn _))).mpr
        ⟨fun _ => hv.mul_left (f m),(hasSum_fintype _).summable⟩
    dsimp only
    rw [hp.tsum_prod,tsum_fintype]
    simp only [tsum_mul_left,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hV
    rw [ZMod.card_units_eq_totient]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _)) (hf m)).trans_eq ?_
    unfold f
    rw [Real.rpow_sub_one (by positivity)]
    field_simp

#print axioms major_sum



def energy (W : Wave) (σ b : ℝ) : Plane → ℝ :=
  (Ioc 0 b ×ˢ univ).indicator fun z => z.1^σ * ‖W z‖^2

lemma energy_meas (W : Wave) (σ b : ℝ) {μ : Measure Plane} :
    AEStronglyMeasurable (energy W σ b) μ := by
  let S : Set Plane := Ioc 0 b ×ˢ univ
  have hw : ContinuousOn W.f S := W.cont.mono fun z hz => ⟨hz.1.1,hz.2⟩
  have hc : ContinuousOn (fun z : Plane => z.1^σ * ‖W z‖^2) S :=
    (continuousOn_fst.rpow_const fun z hz => .inl (ne_of_gt hz.1.1)).mul (hw.norm.pow _)
  have hm : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  exact (aestronglyMeasurable_indicator_iff hm).mpr (hc.aestronglyMeasurable hm)

lemma major_nn (σ : ℝ) (hb : 0 < b) (i : Cell) : 0 ≤ major σ b i := by
  rcases i with _|⟨m,u,k⟩ <;> simp only [major,vertical] <;> positivity

lemma chart_estimate (W : Wave) (hs : 1 < σ) (hb : 0 < b) (i : Cell)
    (z : Plane) (hy : 1/2 ≤ z.1) (hx : |z.2| ≤ 1) :
    ‖energy W σ b (chart i z)‖ ≤ major σ b i * ‖W z‖^2 := by
  have hz : 0 < z.1 := by linarith
  by_cases h : chart i z ∈ Ioc (0:ℝ) b ×ˢ (univ : Set ℝ)
  · rw [energy,indicator_of_mem h,W.invariant i z hz,Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg h.1.1.le _) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rcases i with _|⟨m,u,k⟩
    · exact Real.rpow_le_rpow h.1.1.le h.1.2 (by linarith)
    · refine (Real.rpow_le_rpow h.1.1.le (cell_bound hy hx m u k)
        (show 0 ≤ σ by linarith)).trans_eq ?_
      rw [major,vertical,Real.div_rpow (by norm_num) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul (by positivity)]
      push_cast
      ring
  · rw [energy,indicator_of_notMem h,norm_zero]
    exact mul_nonneg (major_nn σ hb i) (sq_nonneg _)



variable {W : Wave} {v : Surface}

theorem strip_integrable (hw : ⇑v =ᵐ[quotientArea] W.f) (hs : 1 < σ) (hb : 0 < b) :
    Integrable (energy W σ b) area := by
  have hi : Integrable (fun z => ‖v z‖^2) quotientArea :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hbound (i : Cell) :
      ∀ᵐ z ∂quotientArea, ‖(energy W σ b ∘ chart i) z‖ ≤ major σ b i * ‖v z‖^2 := by
    filter_upwards [region,hw] with z hz he
    rw [he]
    exact chart_estimate W hs hb i z hz.1 hz.2
  have hcomp (i : Cell) : Integrable (energy W σ b ∘ chart i) quotientArea :=
    (hi.const_mul _).mono' ((energy_meas W σ b).comp_aemeasurable
      (chart_meas i).aemeasurable) (hbound i)
  rw [← fundamental.covers,integrable_sum_measure_iff]
  refine ⟨fun i => (integrable_map_measure (energy_meas W σ b)
    (chart_meas i).aemeasurable).mpr (hcomp i),?_⟩
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
    ?_ ((major_sum hs b).mul_right (∫ z, ‖v z‖^2 ∂quotientArea))
  intro i
  rw [integral_map (chart_meas i).aemeasurable (energy_meas W σ b).norm,
    ← integral_const_mul]
  exact integral_mono_ae (hcomp i).norm (hi.const_mul _) (hbound i)

#print axioms strip_integrable



open HorizontalL2

def mean (W : Wave) (y : ℝ) := ∫ x, ‖W (y,x)‖^2 ∂μ
def budget (W : Wave) (σ y : ℝ) := y^(σ-2) * mean W y

lemma budget_int (hw : ⇑v =ᵐ[quotientArea] W.f) (hs : 1 < σ) (hb : 0 < b) :
    IntegrableOn (budget W σ) (Ioc 0 b) := by
  have hi := strip_integrable hw hs hb
  rw [area,integrable_withDensity_iff_integrable_smul' jac_meas jac_lt,flat] at hi
  apply (hi.integral_prod_left.mono_measure
    (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl : volume.restrict (Ioc (0:ℝ) b) ≤ _)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hy' : 0 < y := hy.1
  have he (x : ℝ) : energy W σ b (y,x) = y^σ * ‖W (y,x)‖^2 :=
    indicator_of_mem (show (y,x) ∈ Ioc (0:ℝ) b ×ˢ (univ:Set ℝ) from ⟨hy,mem_univ _⟩) _
  simp only [jac,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / y^2),smul_eq_mul,he,
    budget,mean,μ,integral_const_mul]
  rw [Real.rpow_sub hy',Real.rpow_two]
  ring

lemma bessel (W : Wave) {y : ℝ} (hy : 0 < y) (s : Finset ℕ) :
    ∑ n ∈ s, ‖W.coeff n y‖^2 ≤ mean W y := by
  have hc := (W.horizontal hy).continuousOn (s:=Icc 0 1)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hf : MemLp (fun x : ℝ => W (y,x)) 2 μ :=
    MemLp.of_bound (W.horizontal hy).aestronglyMeasurable B
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hB x (Ioc_subset_Icc_self hx))
  let u : H := hf.toLp _
  have he : ⇑u =ᵐ[μ] fun x => W (y,x) := hf.coeFn_toLp
  have hu : ‖u‖^2 = mean W y := by
    apply Complex.ofReal_injective
    rw [mean,← integral_complex_ofReal,Complex.ofReal_pow]
    have hu : ⟪u,u⟫_ℂ = (↑‖u‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K _
    rw [← hu,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  have hd (n) : W.coeff n y = ⟪u,character n⟫_ℂ := by
    rw [L2.inner_def,Wave.coeff]
    apply integral_congr_ae
    filter_upwards [he,character_ae n] with x hx hn
    rw [RCLike.inner_apply,hx,hn]
  simp_rw [hd,← inner_conj_symm u (character _),Complex.norm_conj]
  exact (orthogonal.sum_inner_products_le (s:=s) u).trans_eq hu



lemma modes_le (W : Wave) (σ : ℝ) {y : ℝ} (hy : 0 < y) (s : Finset ℕ) :
    ∑ n ∈ s, modeWeight W σ n y ≤ budget W σ y := by
  simp only [modeWeight,budget,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (bessel W hy s) (by positivity)

lemma mode_int (hw : ⇑v =ᵐ[quotientArea] W.f) (hs : 1 < σ) (hb : 0 < b) (n : ℕ) :
    IntegrableOn (modeWeight W σ n) (Ioc 0 b) := by
  apply (budget_int hw hs hb).mono'
  · exact ((show ContinuousOn (fun y : ℝ => y^(σ-2)) (Ioc 0 b) from
      continuousOn_id.rpow_const (fun y hy => Or.inl hy.1.ne')).mul
      (((W.coeff_cont n).mono Ioc_subset_Ioi_self).norm.pow 2)).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,weight_nonneg W σ b n] with y hy hn
    rw [Real.norm_of_nonneg hn]
    simpa using modes_le W σ hy.1 {n}

lemma modes_int_le (hw : ⇑v =ᵐ[quotientArea] W.f) (hs : 1 < σ) (hb : 0 < b) (s : Finset ℕ) :
    ∑ n ∈ s, (∫ y in Ioc 0 b, modeWeight W σ n y) ≤ ∫ y in Ioc 0 b, budget W σ y := by
  have hf : ∀ n ∈ s, IntegrableOn (modeWeight W σ n) (Ioc 0 b) :=
    fun n _ => mode_int hw hs hb n
  rw [← integral_finset_sum s hf]
  exact setIntegral_mono_on (integrable_finset_sum s hf) (budget_int hw hs hb)
    measurableSet_Ioc fun _ hy => modes_le W σ hy.1 s

#print axioms modes_int_le

end StripWeight

end Maass.Kuz
