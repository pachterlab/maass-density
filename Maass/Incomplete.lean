import Maass.HeightTests

/-!
# Incomplete Eisenstein series on the modular surface

For compact height data we sum the zero-frequency translates. On the
fundamental region only finitely many indices are needed, uniformly up
the cusp. Unfolding identifies the pairing with the constant Fourier mode.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real ModularGroup
open scoped InnerProductSpace ComplexConjugate UpperHalfPlane
namespace Maass.Kuz

variable (F : Test)

lemma quotient_region :
    ∀ᵐ z ∂quotientArea, 1/2 ≤ z.1 ∧ |z.2| ≤ 1 := by
  rw [quotientArea,ae_map_iff xy_meas.aemeasurable]
  · filter_upwards [ae_restrict_mem isOpen_fdo.measurableSet] with z hz
    have hv := three_lt_four_mul_im_sq_of_mem_fdo hz
    change 1/2 ≤ z.im ∧ |z.re| ≤ 1
    exact ⟨by nlinarith [z.im_pos],hz.2.le.trans (by norm_num)⟩
  exact (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_snd.abs measurable_const)

def incompleteTerm (z : Plane) (i : Cell) := F (chart i z).1

lemma incomplete_range {a : ℝ} (ha : 0 < a) (hf : ∀ x < a, F x = 0)
    {z : Plane} (hy : 1/2 ≤ z.1) (hx : |z.2| ≤ 1)
    (m : ℕ) (u : (ZMod (m+1))ˣ) (k : ℤ)
    (h : incompleteTerm F z (.inr ⟨m,u,k⟩) ≠ 0) :
    (m:ℝ) < 2/a ∧ |(k:ℝ)| ≤ 1/a+2 ∧ z.1 ≤ 1/a := by
  have hn : onCell F 1 z (.inr ⟨m,u,k⟩) ≠ 0 := by
    rw [← seed_chart]
    simp only [seed,im_point,Nat.cast_one,one_mul]
    exact mul_ne_zero h (Complex.exp_ne_zero _)
  have hp : 0 < z.1 := lt_of_lt_of_le (by norm_num) hy
  have he := orb_bound F ha hf hp (ne_elt F 1 z hp m u k hn)
  unfold radiusSq at he
  rw [Nat.cast_one,abs_of_nonneg (show (0:ℝ) ≤ 1/((m+1:ℕ):ℝ)^2 by positivity)] at he
  have hc : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by simp
  have hle := div_le_div_of_nonneg_right
    (div_le_self (show (0:ℝ) ≤ 1 by norm_num) (one_le_pow₀ (n := 2) hc)) ha.le
  have hu : (u.val.val:ℝ)/((m+1:ℕ):ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast (ZMod.val_lt u.val).le)
  have hk := abs_le.mp (he.1.trans hle)
  refine ⟨?_,abs_le.mpr ⟨?_,?_⟩,he.2.trans hle⟩
  · have h1 := hy.trans he.2
    rw [le_div_iff₀ ha,le_div_iff₀ (by positivity)] at h1
    rw [lt_div_iff₀ ha]
    push_cast at h1
    nlinarith [mul_nonneg (sq_nonneg (m:ℝ)) ha.le,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ha.le]
  · linarith [le_abs_self z.2]
  · linarith [neg_le_abs z.2,show (0:ℝ) ≤ u.val.val/((m+1:ℕ):ℝ) by positivity]

theorem incomplete_finite :
    ∃ (S : Finset Cell) (B : ℝ), ∀ᵐ z ∂quotientArea, ∀ i : Cell,
      incompleteTerm F z i ≠ 0 → i ∈ S ∧ z.1 ≤ B := by
  classical
  obtain ⟨a,ha,hf⟩ := F.cut.small
  obtain ⟨b,hb⟩ := F.bounded
  obtain ⟨M,hM⟩ := exists_nat_gt (2/a)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/a+2)
  let S : Finset Positive := (Finset.range M).sigma fun m =>
    (Finset.univ : Finset (ZMod (m+1))ˣ) ×ˢ Finset.Icc (-(N:ℤ)) (N:ℤ)
  refine ⟨insert (.inl ()) (S.image Sum.inr),max b (1/a),?_⟩
  filter_upwards [quotient_region] with z hz
  rintro (⟨⟩|⟨m,u,k⟩) h
  · refine ⟨Finset.mem_insert_self _ _,le_trans ?_ (le_max_left _ _)⟩
    by_contra! h'
    exact h (by simp [incompleteTerm,chart,mat,frac,point,hb _ h'])
  obtain ⟨hm,hk,hz'⟩ := incomplete_range F ha hf hz.1 hz.2 m u k h
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem Sum.inr ?_),
    hz'.trans (le_max_right _ _)⟩
  refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_,Finset.mem_product.mpr
    ⟨Finset.mem_univ _,Finset.mem_Icc.mpr ?_⟩⟩
  · exact_mod_cast hm.trans hM
  · exact_mod_cast abs_le.mp (hk.trans hN.le)


def incompleteFn (z : Plane) := ∑' i, incompleteTerm F z i

lemma incomplete_mem : MemLp (incompleteFn F) 2 quotientArea := by
  obtain ⟨S,B,h⟩ := incomplete_finite F
  obtain ⟨a,ha,hf⟩ := F.cut.small
  obtain ⟨b,hb⟩ := F.bounded
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    F.cut.cont.continuousOn
  have hm (i : Cell) : Measurable (fun z => incompleteTerm F z i) :=
    F.cut.cont.measurable.comp (chart_meas i).fst
  have hs : Measurable (fun z => ∑ i ∈ S, incompleteTerm F z i) :=
    Finset.measurable_fun_sum _ fun i _ => hm i
  have hi : MemLp (fun z => ∑ i ∈ S, incompleteTerm F z i) 2 quotientArea := by
    apply MemLp.of_bound hs.aestronglyMeasurable (S.card • max C 0)
    filter_upwards with z
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
    unfold incompleteTerm
    by_cases hz : (chart i z).1 ∈ Icc a b
    · exact (hC _ hz).trans (le_max_left _ _)
    have hv : F (chart i z).1 = 0 := by
      by_cases h : (chart i z).1 < a
      · exact hf _ h
      exact hb _ (lt_of_not_ge fun h' => hz ⟨not_lt.mp h,h'⟩)
    rw [hv,norm_zero]
    exact le_max_right _ _
  apply hi.ae_eq
  filter_upwards [h] with z hz
  exact (tsum_eq_sum fun i hi => by_contra fun h => hi (hz i h).1).symm

def incomplete : Surface := (incomplete_mem F).toLp _

theorem incomplete_height : BoundedHeight (incomplete F) := by
  obtain ⟨S,B,h⟩ := incomplete_finite F
  refine ⟨B,?_⟩
  filter_upwards [h,(incomplete_mem F).coeFn_toLp] with z hz hv
  intro hy
  rw [incomplete,hv,incompleteFn]
  exact (tsum_congr (g := fun _ => (0:ℂ)) fun i =>
    by_contra fun h => hy.not_ge (hz i h).2).trans tsum_zero

def zeroPair (W : Wave) (z : Plane) := F z.1 * conj (W z)

lemma zeroPair_int (W : Wave) : Integrable (zeroPair F W) area := by
  have hm : Continuous (fun z : Plane => e (-z.2)) := by unfold e; fun_prop
  have h := (against_int F W Nat.one_pos).bdd_mul hm.aestronglyMeasurable
    (c := 1) (ae_of_all _ fun z => by simp [e,Complex.norm_exp])
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [against,seed,im_point,re_point,Nat.cast_one,one_mul,zeroPair]
  rw [← mul_assoc,mul_left_comm,← e_add,neg_add_cancel]
  simp [e]

theorem unfold_incomplete (W : Wave) :
    probe W (incomplete F) =
      ∫ y in Ioi (0:ℝ), F y * W.coeff 0 y / (y:ℂ)^2 := by
  have hh : probe W (incomplete F) = ∫ z, zeroPair F W z ∂area := by
    rw [probe,fundamental.integral (zeroPair_int F W)]
    apply integral_congr_ae
    filter_upwards [fundamental.upper,(incomplete_mem F).coeFn_toLp] with z hz hv
    rw [incomplete,hv]
    simp only [zeroPair,W.invariant _ z hz,tsum_mul_right,incompleteFn,incompleteTerm]
  have hi := (integrable_withDensity_iff_integrable_smul' jac_meas jac_lt).mp (zeroPair_int F W)
  rw [hh,area,integral_withDensity_eq_integral_toReal_smul jac_meas jac_lt,flat,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with y
  unfold Wave.coeff
  erw [← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  erw [jac,ENNReal.toReal_ofReal (by positivity),Complex.real_smul,zeroPair]
  simp [e]
  ring

#print axioms incomplete_height
#print axioms unfold_incomplete


theorem Wave.constant_cont (W : Wave) : ContinuousOn (W.coeff 0) (Ioi 0) := by
  have he (y x : ℝ) : e (↑(0:ℕ)*x) * conj (W (y,x)) = conj (W (y,x)) := by simp [e]
  unfold Wave.coeff
  simp_rw [he]
  intro y hy
  have hy' : 0 < y := hy
  have hc := W.cont.mono (show rect (y/2) (y+1) ⊆ Ioi 0 ×ˢ univ from
    fun z hz => ⟨(half_pos hy').trans_le hz.1.1,mem_univ _⟩)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hs : Icc (y/2) (y+1) ∈ 𝓝 y := Icc_mem_nhds (half_lt_self hy') (by linarith)
  have hw {a : ℝ} (ha : 0 < a) (x : ℝ) : ContinuousAt W.f (a,x) :=
    W.cont.continuousAt (prod_mem_nhds (Ioi_mem_nhds ha) univ_mem)
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_dominated (bound := fun _ => C)
  · filter_upwards [Ioi_mem_nhds hy'] with a ha
    have hh : Continuous (fun x => conj (W (a,x))) := continuous_iff_continuousAt.mpr
      fun x => (hw ha x).star.comp (continuousAt_const.prodMk_nhds continuousAt_id)
    exact hh.aestronglyMeasurable
  · filter_upwards [hs] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Complex.norm_conj]
    exact hC (a,x) ⟨ha,hx.1.le,hx.2⟩
  · exact integrable_const _
  · filter_upwards with x
    exact (hw hy' x).star.comp (f := fun a : ℝ => (a,x)) (x := y) (by fun_prop)

/-- The level-one cuspidal subspace, without choosing a basis or a spectrum. -/
def levelCusp := (Submodule.span ℂ (Set.range incomplete))ᗮ

lemma levelCusp_iff (v : Surface) :
    v ∈ levelCusp ↔ ∀ F : Test, ⟪v,incomplete F⟫_ℂ = 0 := by
  rw [levelCusp,Submodule.mem_orthogonal']
  constructor
  · exact fun h G => h _ (Submodule.subset_span ⟨G,rfl⟩)
  intro h w hw
  apply (show Submodule.span ℂ (Set.range incomplete) ≤
    LinearMap.ker (innerSL ℂ v).toLinearMap from Submodule.span_le.mpr ?_) hw
  rintro _ ⟨G,rfl⟩
  exact h G

lemma vanishing_height_test {g : ℝ → ℂ} (hc : ContinuousOn g (Ioi 0))
    (h : ∀ F : Test, (∫ y in Ioi (0:ℝ), F y * g y) = 0) :
    ∀ y : ℝ, 0 < y → g y = 0 := by
  have hz : ∀ᵐ y : ℝ, y ∈ Ioi (0:ℝ) → g y = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrableOn measurableSet_Ioi)
    intro f hd hs ht
    obtain ⟨a,ha,hl⟩ := hs.isCompact.exists_forall_le' continuousOn_id
      (show ∀ x ∈ tsupport f, 0 < id x from fun _ hx => ht hx)
    obtain ⟨b,hb⟩ := hs.isCompact.bddAbove
    have hn (x : ℝ) (hx : f x ≠ 0) : x ∈ tsupport f :=
      subset_closure (show x ∈ Function.support f from hx)
    let G : Test := ⟨fun y => ↑(f y),⟨Complex.continuous_ofReal.comp hd.continuous,
       ⟨a,ha,fun x hx => by rw [show f x = 0 from
         by_contra fun h => hx.not_ge (hl x (hn x h)),Complex.ofReal_zero]⟩⟩,
       ⟨b,fun x hx => by change (↑(f x):ℂ) = 0; rw [show f x = 0 from
         by_contra fun h => hx.not_ge (hb (hn x h)),Complex.ofReal_zero]⟩⟩
    refine Eq.trans ?_ (h G)
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    by_cases hy : y ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem hy]
      exact Complex.real_smul
    rw [indicator_of_notMem hy,show f y = 0 from by_contra fun h => hy (ht (hn y h)),zero_smul]
  have he : g =ᵐ[volume.restrict (Ioi 0)] fun _ => 0 :=
    (ae_restrict_iff' measurableSet_Ioi).mpr hz
  exact fun _ hy => Measure.eqOn_open_of_ae_eq he isOpen_Ioi hc continuousOn_const hy


/-- The orthogonal-complement definition agrees with vanishing of the
constant Fourier mode at *every* positive height for continuous waves. -/
theorem levelCusp_iff_zero {v : Surface} {W : Wave} (hv : ⇑v =ᵐ[quotientArea] W.f) :
    v ∈ levelCusp ↔ ∀ y : ℝ, 0 < y → W.coeff 0 y = 0 := by
  let g := fun y : ℝ => W.coeff 0 y / (y:ℂ)^2
  have he (G : Test) : ⟪v,incomplete G⟫_ℂ = ∫ y in Ioi (0:ℝ), G y * g y := by
    have hi : ⟪v,incomplete G⟫_ℂ = probe W (incomplete G) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hv] with z hz
      rw [RCLike.inner_apply,hz]
    simp only [hi,unfold_incomplete,g,mul_div_assoc]
  rw [levelCusp_iff]
  simp_rw [he]
  constructor
  · have hc : ContinuousOn g (Ioi 0) := W.constant_cont.div (by fun_prop)
      (fun y hy => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hy)))
    intro h y hy
    exact (div_eq_zero_iff.mp (vanishing_height_test hc h y hy)).resolve_right
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hy.ne'))
  intro h G
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  simp [g,h y hy]

theorem Wave.CuspExpansion.zero {s : Maass.Density.Spectrum} {u : ℕ}
    {W : Wave} (h : W.CuspExpansion s u) {y : ℝ} (hy : 0 < y) : W.coeff 0 y = 0 := by
  obtain ⟨a,A,d,hb,_,hf⟩ := h
  have he : W.expands y (fourierMode (s.t u) y 0 a) :=
    ⟨fourierMode_summable _ hy _ hb,hf y hy⟩
  simp [he.coeff,fourierMode]

theorem inclusion_cuspidal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {s : Maass.Density.Spectrum} (b : HilbertBasis ℕ ℂ H)
    (ι : H →ₗᵢ[ℂ] Surface) (U : ℕ → Wave)
    (hr : ∀ n, ⇑(ι (b n)) =ᵐ[quotientArea] (U n).f)
    (hc : ∀ n, (U n).CuspExpansion s n) (v : H) : ι v ∈ levelCusp := by
  rw [levelCusp_iff]
  intro G
  let P := ι.toContinuousLinearMap.adjoint
  have hz : P (incomplete G) = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext n
    rw [HilbertBasis.repr_apply_apply,show P = ι.toContinuousLinearMap.adjoint from rfl,
      ContinuousLinearMap.adjoint_inner_right]
    exact (levelCusp_iff _).mp ((levelCusp_iff_zero (hr n)).mpr
      (fun _ hy => (hc n).zero hy)) G
  change ⟪ι.toContinuousLinearMap v,incomplete G⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪v,P (incomplete G)⟫_ℂ = 0
  rw [hz,inner_zero_right]

#print axioms levelCusp_iff_zero
#print axioms inclusion_cuspidal

end Maass.Kuz
