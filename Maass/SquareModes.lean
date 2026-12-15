import Maass.StripWeight

/-!
# Dirichlet convergence for square-integrable joint eigenfunctions

The strip integral controls the weighted Fourier coefficients even
before we have established a uniform bound on a representative.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace Maass.Kuz
namespace StripWeight

variable {W : Wave} {v : Surface} {σ b : ℝ} {g : ℕ → ℂ}

lemma positive (hw : ⇑v =ᵐ[quotientArea] W.f) (hs : 1 < σ)
    {y : ℝ} (hy : 0 < y) (hb : y < b) (hc : W.coeff 1 y ≠ 0) :
    0 < ∫ w in Ioc 0 b, modeWeight W σ 1 w := by
  rw [integral_pos_iff_support_of_nonneg_ae (weight_nonneg W σ b 1)
    (mode_int hw hs (hy.trans hb) 1),Measure.restrict_apply' measurableSet_Ioc]
  apply volume.measure_pos_of_mem_nhds (x:=y)
  filter_upwards [Ioo_mem_nhds hy hb,
    ((W.coeff_cont 1).continuousAt (Ioi_mem_nhds hy)).eventually_ne hc] with w hw' hn
  exact ⟨mul_ne_zero (Real.rpow_pos_of_pos hw'.1 _).ne'
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)),hw'.1,hw'.2.le⟩

lemma lower (hw : ⇑v =ᵐ[quotientArea] W.f) (hj : JointHecke W g)
    {n : ℕ} (hn : 0 < n) (hs : 1 < σ) (hb : 0 < b) :
    (‖g n‖^2 / (n:ℝ)^σ) * (∫ y in Ioc 0 b, modeWeight W σ 1 y) ≤
      ∫ y in Ioc 0 b, modeWeight W σ n y := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hb' : 0 < (n:ℝ)*b := by positivity
  have hle : b ≤ n*b := le_mul_of_one_le_left hb.le (by exact_mod_cast hn)
  have hm := setIntegral_mono_set (mode_int hw hs hb' 1) (weight_nonneg W σ _ _)
    (Eventually.of_forall (show ∀ x : ℝ, x ∈ Ioc 0 b → x ∈ Ioc 0 (n*b) from
      fun _ hx => ⟨hx.1,hx.2.trans hle⟩))
  refine (mul_le_mul_of_nonneg_left hm (show 0 ≤ ‖g n‖^2 / (n:ℝ)^σ by positivity)).trans_eq ?_
  have heq := intervalIntegral.integral_comp_mul_left (a:=0) (b:=b) (modeWeight W σ 1) hn'.ne'
  rw [mul_zero,intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_of_le hb'.le,
    smul_eq_mul] at heq
  symm
  calc
    _ = ∫ y in Ioc 0 b, n * (‖g n‖^2 / (n:ℝ)^σ) * modeWeight W σ 1 (n*y) :=
      setIntegral_congr_fun measurableSet_Ioc fun y hy => hj.scale hn σ hy.1
    _ = _ := by rw [integral_const_mul,heq]; field_simp

theorem square_series (hw : ⇑v =ᵐ[quotientArea] W.f) (hj : JointHecke W g)
    (hs : 1 < σ) {y : ℝ} (hy : 0 < y) (hc : W.coeff 1 y ≠ 0) :
    Summable (fun n : ℕ => ‖g (n+1)‖^2 / (↑(n+1:ℕ):ℝ)^σ) := by
  have hpos := positive hw hs hy (show y < y+1 by linarith) hc
  refine summable_of_sum_le (c:=(∫ x in Ioc 0 (y+1), budget W σ x) /
    (∫ x in Ioc 0 (y+1), modeWeight W σ 1 x)) (fun n => by dsimp; positivity) ?_
  intro s
  rw [le_div_iff₀ hpos,Finset.sum_mul]
  have h1 := modes_int_le hw hs (show 0 < y+1 by positivity) (s.image (fun i => i+1))
  rw [Finset.sum_image (by exact Set.injOn_of_injective Nat.succ_injective)] at h1
  exact le_trans (Finset.sum_le_sum fun i _ => lower hw hj (Nat.succ_pos i) hs (by positivity)) h1

theorem right (hw : ⇑v =ᵐ[quotientArea] W.f) (hj : JointHecke W g)
    {y : ℝ} (hy : 0 < y) (hc : W.coeff 1 y ≠ 0) : PrimeLog.Right g := by
  intro z hz
  have hp := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hz)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((square_series hw hj hz hy hc).add hp)
  intro i
  dsimp
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (‖g (i+1)‖-1)]) (by positivity)

#print axioms right

end StripWeight


end Maass.Kuz
