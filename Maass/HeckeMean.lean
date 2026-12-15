import Maass.HeckeRelations
import Maass.Eisenstein

/-!
# Mean square of the Hecke coefficients of a bounded wave

A horizontal Bessel inequality at every positive height gives a weighted
mean square estimate by integration. Only the first coefficient needs to
be nonzero at some height.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate InnerProductSpace
namespace Maass.Kuz

namespace HorizontalL2

abbrev μ : Measure ℝ := volume.restrict (Ioc 0 1)
abbrev H := Lp ℂ 2 μ

lemma char_mem (n : ℕ) : MemLp (fun x : ℝ => e (n*x)) 2 μ := by
  have hc : Continuous (fun x : ℝ => e (n*x)) := by unfold e; fun_prop
  exact MemLp.of_bound hc.aestronglyMeasurable 1
    (ae_of_all _ fun _ => by simp [e,Complex.norm_exp])

def character (n : ℕ) : H := (char_mem n).toLp _

lemma character_ae (n : ℕ) : ⇑(character n) =ᵐ[μ] fun x => e (n*x) :=
  (char_mem n).coeFn_toLp

lemma orthogonal : Orthonormal ℂ character := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  have he := mode_orthogonal j (i:ℤ)
  simp only [Int.cast_natCast,Int.natCast_inj] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [character_ae i,character_ae j] with x hi hj
  rw [RCLike.inner_apply,hi,hj]

end HorizontalL2

variable {W : Wave} {B : ℝ}

open HorizontalL2 in
lemma bessel_sum (h : ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖W (y,x)‖ ≤ B)
    {y : ℝ} (hy : 0 < y) (s : Finset ℕ) :
    ∑ n ∈ s, ‖W.coeff n y‖ ^ 2 ≤ B^2 := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (h _ hy 0)
  have hf : MemLp (fun x : ℝ => W (y,x)) 2 μ :=
    MemLp.of_bound (W.horizontal hy).aestronglyMeasurable B (ae_of_all _ (h _ hy))
  let u : H := hf.toLp _
  have he : ⇑u =ᵐ[μ] fun x => W (y,x) := hf.coeFn_toLp
  have hu : ‖u‖ ≤ B := by
    have hh := Lp.norm_le_of_ae_bound (f := u) hb (he.mono fun x hx => by rw [hx]; exact h _ hy x)
    simpa [measureUnivNNReal,μ,Measure.real,Real.volume_Ioc] using hh
  have hc (n) : W.coeff n y = ⟪u,character n⟫_ℂ := by
    rw [L2.inner_def,Wave.coeff]
    apply integral_congr_ae
    filter_upwards [he,character_ae n] with x hx hn
    rw [RCLike.inner_apply,hx,hn]
  simp_rw [hc,← inner_conj_symm u (character _),Complex.norm_conj]
  exact (orthogonal.sum_inner_products_le (s:=s) u).trans (pow_le_pow_left₀ (norm_nonneg _) hu _)



lemma Wave.coeff_cont (W : Wave) (n : ℕ) : ContinuousOn (W.coeff n) (Ioi 0) := by
  unfold Wave.coeff
  intro y hy
  have hy' : 0 < y := hy
  have hc := W.cont.mono (show rect (y/2) (y+1) ⊆ Ioi 0 ×ˢ univ from
    fun z hz => ⟨(half_pos hy').trans_le hz.1.1,mem_univ _⟩)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hs : Icc (y/2) (y+1) ∈ 𝓝 y := Icc_mem_nhds (half_lt_self hy') (by linarith)
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_dominated (bound := fun _ => C)
  · filter_upwards [Ioi_mem_nhds hy'] with a ha
    exact (fourier_integrand_cont (W.horizontal ha) n).aestronglyMeasurable
  · filter_upwards [hs] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul,Complex.norm_conj,show ‖e (n*x)‖ = 1 by simp [e,Complex.norm_exp],one_mul]
    exact hC (a,x) ⟨ha,hx.1.le,hx.2⟩
  · exact integrable_const _
  · filter_upwards with x
    have hw : ContinuousAt W.f (y,x) :=
      W.cont.continuousAt (prod_mem_nhds (Ioi_mem_nhds hy') univ_mem)
    exact continuousAt_const.mul (hw.star.comp (f := fun a : ℝ => (a,x)) (x := y) (by fun_prop))

def modeWeight (W : Wave) (σ : ℝ) (n : ℕ) (y : ℝ) := y^(σ-2) * ‖W.coeff n y‖^2

variable {σ b : ℝ}

lemma weight_int (hs : 1 < σ)
    (h : ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖W (y,x)‖ ≤ B) (n : ℕ) :
    IntegrableOn (modeWeight W σ n) (Ioc 0 b) := by
  have hi : IntegrableOn (fun y : ℝ => y^(σ-2)) (Ioc 0 b) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < σ-2)).1
  refine (hi.mul_const (B^2)).mono' ?_ ?_
  · exact ((show ContinuousOn (fun y : ℝ => y^(σ-2)) (Ioc 0 b) from
      continuousOn_id.rpow_const (fun y hy => Or.inl hy.1.ne')).mul
      (((W.coeff_cont n).mono Ioc_subset_Ioi_self).norm.pow 2)).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy' : 0 < y := hy.1
    rw [modeWeight,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mode_bound h n hy') 2)
      (by positivity)


lemma weight_nonneg (W : Wave) (σ b : ℝ) (n : ℕ) :
    0 ≤ᶠ[ae (volume.restrict (Ioc 0 b))] modeWeight W σ n := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  change 0 ≤ y^(σ-2) * ‖W.coeff n y‖^2
  have hy' : 0 < y := hy.1
  positivity

lemma weight_pos (hs : 1 < σ) {v : ℝ} (hv : 0 < v) (hb : v < b)
    (h : ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖W (y,x)‖ ≤ B) (hc : W.coeff 1 v ≠ 0) :
    0 < ∫ y in Ioc 0 b, modeWeight W σ 1 y := by
  rw [integral_pos_iff_support_of_nonneg_ae (weight_nonneg W σ b 1) (weight_int hs h 1),
    Measure.restrict_apply' measurableSet_Ioc]
  apply volume.measure_pos_of_mem_nhds (x := v)
  have hw := (W.coeff_cont 1).continuousAt (Ioi_mem_nhds hv)
  filter_upwards [Ioo_mem_nhds hv hb, hw.eventually_ne hc] with y hy hn
  have hy' : 0 < y := hy.1
  exact ⟨mul_ne_zero (Real.rpow_pos_of_pos hy' _).ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)),
    hy.1,hy.2.le⟩

lemma weighted_bessel (hs : 1 < σ) (b : ℝ)
    (h : ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖W (y,x)‖ ≤ B) (s : Finset ℕ) :
    ∑ n ∈ s, (∫ y in Ioc 0 b, modeWeight W σ n y) ≤
      ∫ y in Ioc (0:ℝ) b, y^(σ-2) * B^2 := by
  have hi : IntegrableOn (fun y : ℝ => y^(σ-2)) (Ioc 0 b) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < σ-2)).1
  have hf : ∀ n ∈ s, IntegrableOn (modeWeight W σ n) (Ioc 0 b) :=
    fun n _ => weight_int hs h n
  rw [← integral_finset_sum s hf]
  apply setIntegral_mono_on (integrable_finset_sum s hf) (hi.mul_const _) measurableSet_Ioc
  intro y hy
  have hy' : 0 < y := hy.1
  simp only [modeWeight,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (bessel_sum h hy' s) (by positivity)

variable {g : ℕ → ℂ} {n : ℕ}

lemma JointHecke.scale (he : JointHecke W g) (hn : 0 < n) (σ : ℝ) {y : ℝ} (hy : 0 < y) :
    modeWeight W σ n y = n * (‖g n‖^2 / (n:ℝ)^σ) * modeWeight W σ 1 (n*y) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hh := congrArg (fun z : ℂ => ‖z‖^2) (he.coeff hn hy)
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
    mul_pow,Real.sq_sqrt hn'.le] at hh
  rw [modeWeight,modeWeight,Real.mul_rpow hn'.le hy.le,Real.rpow_sub hn' σ 2,Real.rpow_two]
  field_simp
  linarith


theorem JointHecke.lower (he : JointHecke W g) (hn : 0 < n) (hs : 1 < σ) (hb : 0 < b)
    (h : ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖W (y,x)‖ ≤ B) :
    (‖g n‖^2 / (n:ℝ)^σ) * (∫ y in Ioc 0 b, modeWeight W σ 1 y) ≤
      ∫ y in Ioc 0 b, modeWeight W σ n y := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hb' : 0 < (n:ℝ)*b := by positivity
  have hle : b ≤ n*b := le_mul_of_one_le_left hb.le (by exact_mod_cast hn)
  have hm := setIntegral_mono_set (weight_int (b:=n*b) hs h 1) (weight_nonneg W σ _ _)
    (Filter.Eventually.of_forall (show ∀ x : ℝ, x ∈ Ioc 0 b → x ∈ Ioc 0 (n*b) from
      fun _ hx => ⟨hx.1,hx.2.trans hle⟩))
  refine (mul_le_mul_of_nonneg_left hm (show 0 ≤ ‖g n‖^2 / (n:ℝ)^σ by positivity)).trans_eq ?_
  have heq := intervalIntegral.integral_comp_mul_left (a:=0) (b:=b) (modeWeight W σ 1) hn'.ne'
  rw [mul_zero,intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_of_le hb'.le,
    smul_eq_mul] at heq
  symm
  calc
    _ = ∫ y in Ioc 0 b, n * (‖g n‖^2 / (n:ℝ)^σ) * modeWeight W σ 1 (n*y) :=
      setIntegral_congr_fun measurableSet_Ioc fun y hy => he.scale hn σ hy.1
    _ = _ := by rw [integral_const_mul,heq]; field_simp

theorem JointHecke.square_series (he : JointHecke W g) (hs : 1 < σ) {v : ℝ} (hv : 0 < v)
    (hc : W.coeff 1 v ≠ 0) (h : ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖W (y,x)‖ ≤ B) :
    Summable (fun n : ℕ => ‖g (n+1)‖^2 / (↑(n+1:ℕ):ℝ)^σ) := by
  have hp := weight_pos hs hv (show v < v+1 by linarith) h hc
  refine summable_of_sum_le (c := (∫ y in Ioc (0:ℝ) (v+1), y^(σ-2) * B^2) /
    (∫ y in Ioc 0 (v+1), modeWeight W σ 1 y)) (fun n => by dsimp; positivity) ?_
  intro s
  rw [le_div_iff₀ hp,Finset.sum_mul]
  have h1 := weighted_bessel hs (v+1) h (s.image (fun i => i+1))
  rw [Finset.sum_image (by exact Set.injOn_of_injective Nat.succ_injective)] at h1
  exact le_trans (Finset.sum_le_sum fun i _ => he.lower (Nat.succ_pos i) hs (by positivity) h) h1

#print axioms JointHecke.square_series


/-- Absolute convergence on the entire open half-plane Re s > 1. -/
theorem JointHecke.absolute (he : JointHecke W g) {v : ℝ} (hv : 0 < v)
    (hc : W.coeff 1 v ≠ 0) (h : ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖W (y,x)‖ ≤ B)
    (z : ℂ) (hz : 1 < z.re) : Maass.MellinK.Absolute g z := by
  have hp := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hz)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((he.square_series hz hv hc h).add hp)
  intro i
  dsimp
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (‖g (i+1)‖-1)]) (by positivity)

#print axioms JointHecke.absolute

end Maass.Kuz
