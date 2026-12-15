import Maass.Kuznetsov

/-!
# Removing all approximation hypotheses

The orbital integral at a positive radius r is majorized by a constant
times r^(15/32), uniformly for all truncations in both arguments. This
only needs a power bound at zero and one weighted integral per profile.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter Topology Finset
open scoped ComplexConjugate InnerProductSpace
namespace Maass.Kuz
open Maass.Density

def a : ℝ := 31/32

def envelope (F : ℝ → ℂ) (y : ℝ) := ‖F y‖ / (y * y^a)

/-- Power bounds on a height profile. The second permits mild growth
at infinity. No automorphic object is involved. -/
structure Profile where
  f : ℝ → ℂ
  cont : Continuous f
  C : ℝ
  pos : 0 < C
  small : ∀ y : ℝ, 0 < y → ‖f y‖ ≤ C * y^a
  large : ∀ y : ℝ, 0 < y → ‖f y‖ ≤ C * (y / y^a)
  moment : IntegrableOn (envelope f) (Set.Ioi 0)

instance : CoeFun Profile (fun _ => ℝ → ℂ) := ⟨Profile.f⟩

def ramp (z : ℝ) := max 0 (min 1 z)
def cutoff (i : ℕ) (y : ℝ) : ℝ := ramp ((i+1)*y-1) * ramp (i+1-y)

lemma cutoff_bounds (i : ℕ) (y : ℝ) : cutoff i y ∈ Set.Icc (0:ℝ) 1 := by
  have hr (z : ℝ) : 0 ≤ ramp z ∧ ramp z ≤ 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  exact ⟨mul_nonneg (hr _).1 (hr _).1,
    mul_le_one₀ (hr _).2 (hr _).1 (hr _).2⟩

variable (G F : Profile)

def trunc (i : ℕ) : Test where
  f y := (cutoff i y : ℂ) * F y
  cut := by
    constructor
    · have hc := F.cont
      unfold cutoff ramp
      fun_prop
    refine ⟨1 / ((i:ℝ)+1),by positivity,fun x hx => ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hx
    have he : ramp (((i:ℝ)+1)*x-1) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [cutoff,he]
  bounded := by
    refine ⟨(i:ℝ)+1,fun x hx => ?_⟩
    have he : ramp ((i:ℝ)+1-x) = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [cutoff,he]

lemma trunc_bound (i : ℕ) (y : ℝ) : ‖trunc F i y‖ ≤ ‖F y‖ := by
  obtain ⟨hl,hu⟩ := cutoff_bounds i y
  change ‖(cutoff i y : ℂ) * F y‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hl]
  exact mul_le_of_le_one_left (norm_nonneg _) hu

lemma trunc_eq {y : ℝ} (hy : 0 < y) : ∀ᶠ i : ℕ in atTop, trunc F i y = F y := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/y)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y)] with i hi hi'
  rw [div_le_iff₀ hy] at hi
  have hh {z : ℝ} (hz : 1 ≤ z) : ramp z = 1 := by simp [ramp,min_eq_left hz]
  have he : cutoff i y = 1 := by
    rw [cutoff,hh (by linarith),hh (by linarith),mul_one]
  simp [trunc,he]

def decay (x : ℝ) : ℝ := (1 + x^2)^(-a)

lemma decay_int : Integrable decay := by
  have h : (Module.finrank ℝ ℝ:ℝ) < 2*a := by norm_num [a]
  simpa [decay,Real.norm_eq_abs,show -(2*a)/2 = -a by ring] using
    (integrable_rpow_neg_one_add_norm_sq (μ := volume) h)

lemma orbit_height (x : ℝ) {r y : ℝ} (hy : 0 < y) :
    (-(r:ℂ)/point x y).im = r/y/(1+(x/y)^2) := by
  rw [Complex.div_im,Complex.normSq_apply]
  simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    re_point,im_point,neg_zero,zero_mul,zero_div,zero_sub,neg_div,neg_mul,neg_neg]
  have h0 : 0 < x*x+y*y := by nlinarith
  have h1 : 0 < 1+(x/y)^2 := by positivity
  field_simp
  ring


lemma trunc_orbit_bound (i : ℕ) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (x : ℝ) :
    ‖orbital (trunc F i) r y x‖ ≤ F.C * (r/y)^a * decay (x/y) := by
  have he (v : ℝ) : ‖e v‖ = 1 := by
    rw [e,Complex.norm_exp]
    simp
  have hp : 0 < (-(r:ℂ)/point x y).im := by rw [orbit_height x hy]; positivity
  simp only [orbital,norm_mul,he,mul_one]
  apply ((trunc_bound F i _).trans (F.small _ hp)).trans
  rw [orbit_height x hy,Real.div_rpow (by positivity) (by positivity),decay,
    Real.rpow_neg (by positivity)]
  exact le_of_eq (by ring)

lemma trunc_radial {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    Tendsto (fun i => radial (trunc F i) r y) atTop (𝓝 (radial F r y)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun x => F.C * (r/y)^a * decay (x/y))
    (fun i => (orb_int _ (trunc F i).cut _ hy).1)
    ((decay_int.comp_div hy.ne').const_mul _)
    (fun i => ae_of_all _ (trunc_orbit_bound F i hr hy)) ?_
  filter_upwards with x
  apply tendsto_const_nhds.congr'
  have hp : 0 < (-(r:ℂ)/point x y).im := by rw [orbit_height x hy]; positivity
  filter_upwards [trunc_eq F hp] with i hi
  simp only [orbital,hi]

def totalDecay := ∫ x, decay x

lemma radial_bound (i : ℕ) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    ‖radial (trunc F i) r y‖ ≤ F.C * (r/y)^a * (y * totalDecay) := by
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (orb_int _ (trunc F i).cut _ hy).norm
    ((decay_int.comp_div hy.ne').const_mul (F.C * (r/y)^a)) (trunc_orbit_bound F i hr hy)).trans
  rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos hy,smul_eq_mul]
  exact le_rfl

def dualF (y : ℝ) : ℂ := conj (G y) / (y:ℂ)^2
def diagF := ∫ y in Set.Ioi (0:ℝ), dualF G y * F y
def pairF (r : ℝ) :=
  (∫ y in Set.Ioi (0:ℝ), dualF G y * radial F r y) / (√r:ℂ)

lemma dual_bound (i : ℕ) {y : ℝ} (hy : 0 < y) :
    ‖dual (trunc G i) y‖ ≤ ‖G y‖ / y^2 := by
  rw [dual,norm_div,RCLike.norm_conj,norm_pow,Complex.norm_real,Real.norm_of_nonneg hy.le]
  exact div_le_div_of_nonneg_right (trunc_bound _ _ _) (by positivity)

lemma product_bound (i j : ℕ) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    ‖dual (trunc G i) y * radial (trunc F j) r y‖ ≤
      F.C * totalDecay * r^a * envelope G y := by
  rw [norm_mul]
  apply (mul_le_mul (dual_bound G i hy) (radial_bound F j hr hy)
    (norm_nonneg _) (by positivity)).trans
  rw [Real.div_rpow hr.le hy.le,envelope]
  exact le_of_eq (by field_simp)

lemma trunc_diag :
    Tendsto (fun ij : ℕ × ℕ => direct (trunc G ij.1) (trunc F ij.2)) atTop (𝓝 (diagF G F)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y => F.C * envelope G y)
    (Eventually.of_forall fun ij => (dual_integrable _ (trunc F ij.2).cut.cont.continuousOn).1)
    (Eventually.of_forall fun ij => ?_) (G.moment.const_mul _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy : 0 < y := hy
    rw [norm_mul]
    apply (mul_le_mul (dual_bound G _ hy) ((trunc_bound _ _ _).trans (F.large _ hy))
      (norm_nonneg _) (by positivity)).trans
    unfold envelope
    exact le_of_eq (by field_simp)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [project1.eventually (trunc_eq G hy),project2.eventually (trunc_eq F hy)]
      with ij hg hf
    simp only [dual,dualF,hg,hf]

lemma trunc_pair {r : ℝ} (hr : 0 < r) : Tendsto
    (fun ij : ℕ × ℕ => orbitalPair (trunc G ij.1) (trunc F ij.2) r) atTop (𝓝 (pairF G F r)) := by
  apply Tendsto.div_const
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => F.C * totalDecay * r^a * envelope G y)
    (Eventually.of_forall fun ij => (dual_integrable _ (radial_cont (trunc F ij.2) r)).1)
    (Eventually.of_forall fun ij => ?_) (G.moment.const_mul _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact product_bound G F _ _ hr hy
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    apply Tendsto.mul _ ((trunc_radial F hr hy).comp project2)
    apply tendsto_const_nhds.congr'
    filter_upwards [project1.eventually (trunc_eq G hy)] with ij hg
    simp only [dual,dualF,hg]


theorem profile_limit : PairLimit (trunc G) (trunc F) (diagF G F) (pairF G F) := by
  refine ⟨trunc_diag G F,fun _ hr => trunc_pair G F hr,?_⟩
  let A := F.C * totalDecay * ∫ y in Set.Ioi (0:ℝ), envelope G y
  refine ⟨|A|+1,by positivity,fun i j r hr => ?_⟩
  rw [orbitalPair,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  apply (div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (by positivity)).trans
  have hh : (∫ y in Set.Ioi (0:ℝ), ‖dual (trunc G i) y * radial (trunc F j) r y‖) ≤
      ∫ y in Set.Ioi (0:ℝ), F.C * totalDecay * r^a * envelope G y := by
    refine integral_mono_ae (dual_integrable _ (radial_cont _ _)).norm
      (G.moment.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact product_bound G F i j hr hy
  apply (div_le_div_of_nonneg_right hh (by positivity)).trans
  rw [integral_const_mul,sqrt_eq_rpow,show (15/32:ℝ) = a - 1/2 by norm_num [a],rpow_sub hr]
  apply le_trans (b := A * (r^a / r^(1/2:ℝ))) (le_of_eq (by unfold A; ring))
  exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (by positivity)

def mu : ℝ := a - 1/2

def weightedK (t y : ℝ) : ℂ := (y:ℂ)^((mu:ℂ)-1) * waveK t y

lemma weighted_int (t : ℝ) : IntegrableOn (weightedK t) (Set.Ioi 0) := by
  have h : |((t:ℂ)*Complex.I).re| < (mu:ℂ).re := by norm_num [mu,a]
  have hm : MellinConvergent (Maass.MellinK.besselK (t*Complex.I)) (mu:ℂ) :=
    (Maass.MellinK.besselK_mellin h).1
  exact (MellinConvergent.comp_mul_left (show 0 < 2*π by positivity)).mpr hm

lemma wave_meas (t : ℝ) :
    AEStronglyMeasurable (waveK t) (volume.restrict (Set.Ioi 0)) := by
  have hm : AEStronglyMeasurable (fun y : ℝ => ((y:ℂ)^((mu:ℂ)-1))⁻¹)
      (volume.restrict (Set.Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  apply (hm.mul (weighted_int t).1).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact inv_mul_cancel_left₀
    (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hy)))) _

lemma trunc_hat (t : ℝ) :
    Tendsto (fun i => hat (trunc F i) t) atTop (𝓝 (hat F t)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun y => F.C * ‖weightedK t y‖) ?_ ((weighted_int t).norm.const_mul _) ?_ ?_
  · intro i
    apply AEMeasurable.aestronglyMeasurable
    have hm := (wave_meas t).aemeasurable
    have hc := (trunc F i).cut.cont
    fun_prop
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy : 0 < y := hy
    rw [norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
      Complex.norm_real,Real.norm_of_nonneg hy.le]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((trunc_bound F i y).trans (F.small _ hy)) (sqrt_nonneg _)) (norm_nonneg _))
      (by positivity)).trans
    rw [weightedK,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.sub_re,
      Complex.ofReal_re,Complex.one_re,sqrt_eq_rpow,
      show mu - 1 = (a+1/2)-2 by unfold mu; ring,Real.rpow_sub hy,Real.rpow_add hy,Real.rpow_two]
    exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  apply tendsto_const_nhds.congr'
  filter_upwards [trunc_eq F hy] with i hi
  rw [hi]

def Profile.test (F : Profile) : LocalTest where
  seq := trunc F
  value := hat F
  transform_limit := trunc_hat F
  self_limit := ⟨_,_,profile_limit F F⟩

#print axioms profile_limit
#print axioms Profile.test


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {s : Spectrum} {b : HilbertBasis ℕ ℂ H}

/-- Bilinear trace formula for arbitrary height profiles with the
stated growth, without a spectral summability or approximation input. -/
theorem profile_kuznetsov (d : Resolution s b) (hd : Discrete s) {p : ℕ} (hp : p.Prime)
    (j : ℕ) :
    (∑' u, discTerm s (p^j) (hat G) (hat F) u) +
      (∫ t, lineTerm p j (hat G) (hat F) t) =
    (if p^j = 1 then diagF G F else 0) + series (p^j) (pairF G F) :=
  limit_identity d hd G.test F.test (profile_limit G F) hp j

/-- The three scalar integral identities for a window. -/
structure Transforms (w : ℝ → ℝ) (T : ℝ) where
  left : Profile
  right : Profile
  spectral : ∀ t, conj (hat left t) * hat right t = ↑(w (t/T) / cosh (π*t))
  diagonal : diagF left right = (T:ℂ)^2 * Density.diagonal w T
  orbital : ∀ r : ℝ, 0 < r → pairF left right r = localKernel w T r

def Transforms.localFormula {w : ℝ → ℝ} {T : ℝ} (d : Transforms w T) : LocalFormula w T where
  G := d.left.test
  F := d.right.test
  product := d.spectral
  pairing := by
    have h := profile_limit d.left d.right
    refine ⟨d.diagonal ▸ h.diagonal,fun r hr => ?_,h.bound⟩
    rw [← d.orbital r hr]
    exact h.orbit r hr

#print axioms profile_kuznetsov
#print axioms Transforms.localFormula

end Maass.Kuz
