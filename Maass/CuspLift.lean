import Maass.GaussianRegular

/-!
# Testing cuspidality on the whole Hilbert space

Unfold against a compact height test using the uniform finite support
of its translates on the fundamental region. This works for arbitrary
square-integrable input, without any regularity of its representative.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Set Filter Topology
open scoped UpperHalfPlane ENNReal ComplexConjugate InnerProductSpace
namespace Maass.Kuz
namespace Hyperbolic
open Automorphic HorizontalL2

open Classical in
def lift (v : Surface) : Plane → ℂ :=
  up v ∘ (Ioi 0 ×ˢ (univ : Set ℝ)).piecewise toUpper (fun _ => default)

lemma lift_meas (v : Surface) : Measurable (lift v) :=
  (up_meas v).comp (toUpper_cont.measurable_piecewise continuousOn_const
    (measurableSet_Ioi.prod MeasurableSet.univ))

lemma lift_xy (v : Surface) (z : ℍ) : lift v (xy z) = up v z := by
  simp [lift,Set.piecewise,xy,z.im_pos,show toUpper (z.im,z.re) = z from toUpper_xy z]

lemma lift_ae (v : Surface) : lift v =ᵐ[quotientArea] ⇑v := by
  apply (LogArea.embed.ae_map_iff (μ:=domain)).mpr
  filter_upwards [proj_domain] with z hz
  rw [lift_xy,up,hz]

lemma lift_invariant (v : Surface) (i : Cell) (p : Plane) (hp : 0 < p.1) :
    lift v (chart i p) = lift v p := by
  rw [← xy_toUpper p hp,chart_xy,lift_xy,lift_xy,up_smul]

lemma lift_periodic (v : Surface) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x => lift v (y,x)) 1 := by
  have h (x : ℝ) : lift v (y,fold x) = lift v (y,x) := by
    simpa [chart,mat,frac] using lift_invariant v (.inl ()) (y,x) hy
  intro x
  change lift v (y,x+1) = lift v (y,x)
  rw [← h (x+1),← h x,show fold (x+1) = fold x by
    simp only [fold,Int.ceil_add_one]; push_cast; ring]


def heightPair (F : Test) (v : Surface) (z : Plane) := F z.1 * conj (lift v z)

lemma heightPair_int (F : Test) (v : Surface) : Integrable (heightPair F v) area := by
  have hm : Measurable (heightPair F v) :=
    (F.cut.cont.measurable.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (lift_meas v))
  obtain ⟨a,ha,hf⟩ := F.cut.small
  obtain ⟨b,hb⟩ := F.bounded
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn
    F.cut.cont.continuousOn
  have hF (x : ℝ) : ‖F x‖ ≤ max C 0 := by
    by_cases hx : x ∈ Icc a b
    · exact (hC _ hx).trans (le_max_left _ _)
    have hz : F x = 0 := by
      by_cases h : x < a
      · exact hf _ h
      exact hb _ (lt_of_not_ge fun h' => hx ⟨not_lt.mp h,h'⟩)
    rw [hz,norm_zero]
    exact le_max_right _ _
  rw [← fundamental.covers,integrable_sum_measure_iff]
  constructor
  · intro i
    rw [integrable_map_measure hm.aestronglyMeasurable (chart_meas i).aemeasurable]
    apply ((surface_int v).norm.const_mul (max C 0)).mono'
      (hm.comp (chart_meas i)).aestronglyMeasurable
    filter_upwards [fundamental.upper,lift_ae v] with z hz hv
    rw [Function.comp_apply,heightPair,lift_invariant v i z hz,hv,norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hF _) (norm_nonneg _)
  obtain ⟨S,_,h⟩ := incomplete_finite F
  refine summable_of_ne_finset_zero (s:=S) fun i hi => ?_
  rw [integral_map (chart_meas i).aemeasurable hm.norm.aestronglyMeasurable]
  apply integral_eq_zero_of_ae
  filter_upwards [h] with z hz
  have he : F (chart i z).1 = 0 := by_contra fun hn => hi (hz i hn).1
  simp [heightPair,he]




def constantTerm (v : Surface) (y : ℝ) : ℂ :=
  conj (∫ x, lift v (y,x) ∂μ) / (y:ℂ)^2

theorem height_test (F : Test) (v : Surface) :
    IntegrableOn (fun y => F y * constantTerm v y) (Ioi 0) ∧
    ⟪v,incomplete F⟫_ℂ = ∫ y in Ioi (0:ℝ), F y * constantTerm v y := by
  have hh : ⟪v,incomplete F⟫_ℂ = ∫ z, heightPair F v z ∂area := by
    rw [L2.inner_def,fundamental.integral (heightPair_int F v)]
    apply integral_congr_ae
    filter_upwards [fundamental.upper,(incomplete_mem F).coeFn_toLp,lift_ae v] with z hz hf hv
    rw [RCLike.inner_apply,incomplete,hf]
    simp only [heightPair,lift_invariant _ _ z hz,hv,tsum_mul_right,incompleteFn,incompleteTerm]
  have hi := (integrable_withDensity_iff_integrable_smul' jac_meas jac_lt).mp (heightPair_int F v)
  have he (y : ℝ) : (∫ x, (jac (y,x)).toReal • heightPair F v (y,x) ∂μ) =
      F y * constantTerm v y := by
    erw [constantTerm,← integral_conj (𝕜:=ℂ),← integral_div,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    erw [jac,ENNReal.toReal_ofReal (by positivity),Complex.real_smul,heightPair]
    push_cast
    ring
  refine ⟨hi.integral_prod_left.congr (ae_of_all _ he),?_⟩
  rw [hh,area,integral_withDensity_eq_integral_toReal_smul jac_meas jac_lt,flat,integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ he)

#print axioms height_test



lemma constant_local (v : Surface) : LocallyIntegrableOn (constantTerm v) (Ioi 0) := by
  intro y hy
  have hp : 0 < y := hy
  let f (x : ℝ) := max 0 (min 1 (min ((4*x-2*y)/y) (y+2-x)))
  have hs (x : ℝ) (hx : x < y/2) : f x = 0 := by
    have h : (4*x-2*y)/y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans h))
  have hb (x : ℝ) (hx : y+2 < x) : f x = 0 := by
    exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
  let G : Test := ⟨fun x => ↑(f x),⟨by unfold f; fun_prop,
    y/2,half_pos hp,fun x h => by simp [hs x h]⟩,y+2,fun x h => by simp [hb x h]⟩
  have hi : Ioo (3*y/4) (y+1) ⊆ Ioi 0 := fun _ hx =>
    lt_trans (by positivity) hx.1
  refine ⟨Ioo (3*y/4) (y+1),mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith)
    (by linarith)),((height_test G v).1.mono_set hi).congr_fun ?_ measurableSet_Ioo⟩
  intro x hx
  have hf : f x = 1 := by
    have h : 1 ≤ min ((4*x-2*y)/y) (y+2-x) := le_min
      ((le_div_iff₀ hp).mpr (by linarith [hx.1])) (by linarith [hx.2])
    unfold f
    rw [min_eq_left h,max_eq_right zero_le_one]
  change (f x:ℂ) * _ = _
  rw [hf,Complex.ofReal_one,one_mul]



theorem cusp_mean {v : Surface} (hv : v ∈ levelCusp) :
    ∀ᵐ y : ℝ, 0 < y → (∫ x, lift v (y,x) ∂μ) = 0 := by
  have h (G : Test) : (∫ y in Ioi (0:ℝ), G y * constantTerm v y) = 0 :=
    (height_test G v).2.symm.trans ((levelCusp_iff _).mp hv G)
  have hz : ∀ᵐ y : ℝ, y ∈ Ioi (0:ℝ) → constantTerm v y = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (constant_local v)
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
  filter_upwards [hz] with y hy
  intro hp
  have he := (div_eq_zero_iff.mp (hy hp)).resolve_right
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne'))
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp he

#print axioms cusp_mean

end Hyperbolic

end Maass.Kuz
