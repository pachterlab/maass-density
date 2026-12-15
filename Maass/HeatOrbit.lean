import Maass.HeatK

/-!
# The Gaussian transform of the geometric orbital pairing

First use r = q² and x = yu. The profile bound supplies a product
majorant in r, y, u. Then write r = yv(1+u²) to expose a Gaussian in u.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate
namespace Maass.Kuz

lemma integral_sq_full (f : ℝ → ℂ) :
    (∫ q : ℝ, f (q^2)) = ∫ r in Ioi (0:ℝ), f r / (√r:ℂ) := by
  have he : (∫ q : ℝ, f (q^2)) = 2 * ∫ q in Ioi (0:ℝ), f (q^2) := by
    by_cases hi : IntegrableOn (fun q : ℝ => f (q^2)) (Ioi 0)
    · have hj : IntegrableOn (fun q : ℝ => f (q^2)) (Iic 0) := by
        rw [integrableOn_Iic_iff_integrableOn_Iio]
        simpa using (show IntegrableOn (fun q : ℝ => f (q^2)) (Ioi (-0)) by simpa using hi).comp_neg_Iio
      have hn := integral_comp_neg_Ioi 0 (fun q : ℝ => f (q^2))
      simp only [neg_sq,neg_zero] at hn
      rw [two_mul]
      have hu := setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hj hi
      rw [Iic_union_Ioi,setIntegral_univ,← hn] at hu
      exact hu
    have hn : ¬ Integrable (fun q : ℝ => f (q^2)) := fun h => hi h.integrableOn
    rw [integral_undef hn,integral_undef hi,mul_zero]
  erw [he,← integral_comp_rpow_Ioi_of_pos (g := fun r => f r / (√r:ℂ)) (show (0:ℝ) < 2 by norm_num),← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
  have hq' : 0 < q := hq
  erw [Real.rpow_two,show (2:ℝ)-1=1 by norm_num,rpow_one,sqrt_sq hq'.le,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hn := Complex.ofReal_ne_zero.mpr hq'.ne'
  field_simp

def orbitScale (y u : ℝ) := y*(1+u^2)
def orbitAt (F : ℝ → ℂ) (r y u : ℝ) :=
  F (r/orbitScale y u) * e (-(y+r/orbitScale y u)*u)

lemma orbit_rescale (F : ℝ → ℂ) (r : ℝ) {y : ℝ} (hy : 0 < y) (u : ℝ) :
    orbital F r y (y*u) = orbitAt F r y u := by
  have hn : 0 < y*u*(y*u)+y*y := by nlinarith [sq_nonneg (y*u)]
  have hc : 0 < 1+u^2 := by positivity
  have he : (-(r:ℂ)/point (y*u) y).re - y*u = -(y+r/orbitScale y u)*u := by
    rw [Complex.div_re,Complex.normSq_apply,orbitScale]
    simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,re_point,
      im_point,neg_zero,zero_mul,zero_div,add_zero]
    field_simp
    ring
  simp only [orbital,orbitAt,he,orbit_height _ hy,mul_div_cancel_left₀ _ hy.ne',
    orbitScale,div_div]

lemma radial_rescale (F : ℝ → ℂ) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    radial F r y = (y:ℂ) * ∫ u : ℝ, orbitAt F r y u := by
  simp_rw [← orbit_rescale F r hy]
  erw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hy),Complex.real_smul,
    Complex.ofReal_inv,radial,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hy.ne')]

def orbitHeat (F : ℝ → ℂ) (d r y u : ℝ) :=
  conj (F y) / (y:ℂ) * orbitAt F r y u / (r:ℂ) * ↑(exp (-d*r))

lemma orbitHeat_at (F : Profile) (d : ℝ) {r : ℝ} (hr : 0 < r) :
    pairF F F r * ↑(exp (-d*r)) / (√r:ℂ) =
      ∫ y in Ioi (0:ℝ), ∫ u, orbitHeat F d r y u := by
  have hr' : 0 < r := hr
  rw [pairF]
  erw [← integral_div,← integral_mul_const,← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy' : 0 < y := hy
  rw [dualF,radial_rescale F.f r hy']
  unfold orbitHeat
  erw [integral_mul_const,integral_div,integral_const_mul]
  have hn := Complex.ofReal_ne_zero.mpr hy'.ne'
  have hs : (↑(√r):ℂ)^2 = ↑r := by rw [← Complex.ofReal_pow,sq_sqrt hr'.le]
  have hn' := Complex.ofReal_ne_zero.mpr hr'.ne'
  have hq : (↑(√r):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp
  rw [hs]
  ring!


lemma orbitHeat_mean (F : Profile) (d : ℝ) :
    gaussianMean (pairF F F) d =
      ∫ r in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ), ∫ u, orbitHeat F d r y u := by
  have h := integral_sq_full (fun r => pairF F F r * ↑(exp (-d*r)))
  refine h.trans ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun _ hr => orbitHeat_at F d hr

def dampRad (d r : ℝ) := r^(a-1) * exp (-d*r)

lemma dampRad_int {d : ℝ} (hd : 0 < d) : IntegrableOn (dampRad d) (Ioi 0) := by
  simpa only [rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -1 < a-1 by norm_num [a]) (le_refl (1:ℝ)) hd

lemma orbitAt_bound (F : Profile) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (u : ℝ) :
    ‖orbitAt F r y u‖ ≤ F.C * (r/y)^a * decay u := by
  have h (x : ℝ) : ‖e x‖ = 1 := by simp [e,Complex.norm_exp]
  rw [orbitAt,norm_mul,h,mul_one,orbitScale,← div_div]
  apply (F.small _ (by positivity)).trans
  rw [Real.div_rpow (by positivity) (by positivity),decay,Real.rpow_neg (by positivity)]
  exact le_of_eq (by ring)

lemma orbitHeat_bound (F : Profile) (d : ℝ) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (u : ℝ) :
    ‖orbitHeat F d r y u‖ ≤ dampRad d r * (F.C * envelope F y) * decay u := by
  rw [orbitHeat,norm_mul,norm_div,norm_mul,norm_div,Complex.norm_conj,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hy.le,
    Real.norm_of_nonneg hr.le,Real.norm_of_nonneg (exp_pos _).le]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (orbitAt_bound F hr hy u) (by positivity)) hr.le)
    (exp_pos _).le).trans_eq
  rw [Real.div_rpow hr.le hy.le,dampRad,envelope,Real.rpow_sub_one hr.ne']
  ring

lemma orbitHeat_fixed (F : Profile) {d y : ℝ} (hd : 0 < d) (hy : 0 < y) :
    Integrable (fun p : ℝ × ℝ => orbitHeat F d p.1 y p.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hf := F.cont
  have hi := dampRad_int hd
  unfold IntegrableOn at hi
  refine ((hi.mul_const (F.C * envelope F y)).mul_prod decay_int).mono' ?_ ?_
  · unfold orbitHeat orbitAt orbitScale e
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
    with p hp using orbitHeat_bound F d hp hy p.2

lemma orbitHeat_outer (F : Profile) {d : ℝ} (hd : 0 < d) :
    Integrable (fun p : ℝ × ℝ => ∫ u, orbitHeat F d p.1 p.2 u)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hf := F.cont
  have hi := dampRad_int hd
  have hj := F.moment
  unfold IntegrableOn at hi hj
  apply (hi.mul_prod ((hj.const_mul F.C).mul_const totalDecay)).mono'
  · apply StronglyMeasurable.aestronglyMeasurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry orbitHeat orbitAt orbitScale e
    fun_prop
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hr hy
  have h := norm_integral_le_of_norm_le
    (decay_int.const_mul (dampRad d p.1 * (F.C * envelope F p.2)))
    (ae_of_all _ (orbitHeat_bound F d hr hy))
  rw [integral_const_mul,mul_assoc (dampRad d p.1)] at h
  exact h

lemma orbitHeat_swap (F : Profile) {d : ℝ} (hd : 0 < d) :
    gaussianMean (pairF F F) d =
      ∫ y in Ioi (0:ℝ), ∫ u, ∫ r in Ioi (0:ℝ), orbitHeat F d r y u := by
  rw [orbitHeat_mean]
  erw [integral_integral_swap (f := fun r y => ∫ u, orbitHeat F d r y u) (orbitHeat_outer F hd)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  exact integral_integral_swap (f := fun r u => orbitHeat F d r y u) (orbitHeat_fixed F hd hy)


lemma scale_pos {y : ℝ} (hy : 0 < y) (u : ℝ) : 0 < orbitScale y u := by
  unfold orbitScale
  positivity

lemma scale_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi (0:ℝ), b • f (b*x)) = ∫ r in Ioi (0:ℝ), f r := by
  rw [integral_smul,integral_comp_mul_left_Ioi f _ hb,mul_zero,smul_inv_smul₀ hb.ne']

def orbitScaled (F : ℝ → ℂ) (d y v u : ℝ) :=
  (↑(orbitScale y u):ℂ) * orbitHeat F d (orbitScale y u*v) y u

lemma orbitScaled_int (F : Profile) {y d : ℝ} (hy : 0 < y) (hd : 0 < d) :
    Integrable (Function.uncurry (orbitScaled F d y)) ((volume.restrict (Ioi 0)).prod volume) := by
  have hf := F.cont
  have hi := orbitHeat_fixed F hd hy
  obtain ⟨hi1,hi2⟩ := (integrable_prod_iff' hi.1).mp hi
  apply (integrable_prod_iff' (by
    unfold Function.uncurry orbitScaled orbitScale orbitHeat orbitAt e
    apply Measurable.aestronglyMeasurable
    unfold orbitScale
    fun_prop)).mpr
  constructor
  · filter_upwards [hi1] with u hu
    have h := (integrableOn_Ioi_comp_mul_left_iff (fun r => orbitHeat F d r y u)
      0 (scale_pos hy u)).mpr (by rw [mul_zero]; exact hu)
    exact Integrable.const_mul h (↑(orbitScale y u):ℂ)
  refine hi2.congr (ae_of_all _ fun u => ?_)
  have h := scale_change (fun r => ‖orbitHeat F d r y u‖) (scale_pos hy u)
  simp only [Function.uncurry,orbitScaled,norm_mul,Complex.norm_real,Real.norm_of_nonneg (scale_pos hy u).le]
  exact h.symm

lemma orbitScaled_eq (F : Profile) {d y v : ℝ} (hd : 0 < d) (hy : 0 < y) (hv : 0 < v) :
    (∫ u, orbitScaled F d y v u) =
      conj (F y) / (y:ℂ) * F v / (v:ℂ) *
        (↑(heatScale d * macWeight y (π/d) v) / (√(y*v):ℂ)) := by
  have h (u : ℝ) : orbitScaled F d y v u =
      conj (F y) / (y:ℂ) * F v / (v:ℂ) *
        (e (-(y+v)*u) * ↑(exp (-(d*y*v)*(1+u^2)))) := by
    have hn := Complex.ofReal_ne_zero.mpr (scale_pos hy u).ne'
    have he : -d*(orbitScale y u*v) = -(d*y*v)*(1+u^2) := by unfold orbitScale; ring
    rw [orbitScaled,orbitHeat,orbitAt,mul_div_cancel_left₀ _ (scale_pos hy u).ne',he,
      Complex.ofReal_mul (orbitScale y u)]
    field_simp
  simp_rw [h]
  have hn : (↑(√(y*v)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  erw [integral_const_mul,← heat_geometry hd hy hv,mul_div_cancel_left₀ _ hn]
  rfl

lemma orbitHeat_reduce (F : Profile) {d : ℝ} (hd : 0 < d) :
    gaussianMean (pairF F F) d =
      ∫ y in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), conj (F y) / (y:ℂ) * F v / (v:ℂ) *
        (↑(heatScale d * macWeight y (π/d) v) / (√(y*v):ℂ)) := by
  rw [orbitHeat_swap F hd]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have h := integral_integral_swap (orbitScaled_int F hy hd)
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with u
    simpa only [orbitScaled,Complex.real_smul] using
      (scale_change (fun r => orbitHeat F d r y u) (scale_pos hy u)).symm
  exact setIntegral_congr_fun measurableSet_Ioi fun v hv => orbitScaled_eq F hd hy hv

#print axioms orbitHeat_reduce


def heatInput (f : ℝ → ℂ) (r : ℝ) := f r / (√r:ℂ)

def LaplaceReady (f : ℝ → ℂ) :=
  ContinuousOn f (Ioi 0) ∧ ∀ d : ℝ, 0 < d →
    IntegrableOn (fun r => f r * ↑(exp (-d*r))) (Ioi 0)

lemma orbitHeat_cont (F : Profile) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun s => ∫ y in Ioi (0:ℝ), ∫ u, orbitHeat F 0 s y u) r := by
  have hf := F.cont
  let D := dampRad 0 r + 1
  have hd : ContinuousAt (dampRad 0) r :=
    (Real.continuousAt_rpow_const r (a-1) (.inl hr.ne')).mul
      (show ContinuousAt (fun r : ℝ => exp (-0*r)) r by fun_prop)
  have hn : ∀ᶠ s in 𝓝 r, 0 < s ∧ dampRad 0 s < D :=
    (lt_mem_nhds hr : ∀ᶠ s in 𝓝 r, 0 < s).and (hd.eventually
      (gt_mem_nhds (show dampRad 0 r < D by unfold D; linarith)))
  have hb (s : ℝ) (hs : 0 < s ∧ dampRad 0 s < D) (y : ℝ) (hy : 0 < y) (u : ℝ) :
      ‖orbitHeat F 0 s y u‖ ≤ D * (F.C * envelope F y) * decay u := by
    have hp := F.pos
    exact (orbitHeat_bound F 0 hs.1 hy u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2.le
        (by unfold envelope; positivity)) (by unfold decay; positivity))
  have hi := F.moment
  unfold IntegrableOn at hi
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun s y => ∫ u, orbitHeat F 0 s y u) _ ?_ ?_
    (((hi.const_mul F.C).const_mul D).mul_const totalDecay) ?_
  · filter_upwards with s
    apply StronglyMeasurable.aestronglyMeasurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry orbitHeat orbitAt orbitScale e
    fun_prop
  · filter_upwards [hn] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h := norm_integral_le_of_norm_le
      (decay_int.const_mul (D * (F.C * envelope F y))) (ae_of_all _ (hb s hs y hy))
    rw [integral_const_mul] at h
    exact h
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  refine tendsto_integral_filter_of_dominated_convergence (F := fun s u => orbitHeat F 0 s y u)
    _ ?_ ?_ (decay_int.const_mul (D * (F.C * envelope F y))) ?_
  · filter_upwards with s
    unfold orbitHeat orbitAt orbitScale e
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [hn] with s hs using ae_of_all _ (hb s hs y hy)
  filter_upwards with u
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  exact (show ContinuousAt (fun s => orbitHeat F 0 s y u) r by
    unfold orbitHeat orbitAt e; fun_prop (disch := assumption))

lemma pair_ready (F : Profile) : LaplaceReady (heatInput (pairF F F)) := by
  constructor
  · intro r hr
    apply ContinuousAt.continuousWithinAt
    apply (orbitHeat_cont F hr).congr
    filter_upwards [lt_mem_nhds (show 0 < r from hr)] with s hs
    simpa [heatInput] using (orbitHeat_at F 0 hs).symm
  intro d hd
  refine (orbitHeat_outer F hd).integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [← orbitHeat_at F d hr,heatInput]
  ring

#print axioms pair_ready

end Maass.Kuz
