import Maass.ProfileZeros

/-!
# The Fourier series near the imaginary axis

Both parities are treated by the same series. For odd forms the sine
factor is divided by its argument and extended continuously at zero.
This will let us take the normal limit after applying modular inversion.
-/
noncomputable section
set_option autoImplicit false
open Maass.Density Real Set Filter Topology MeasureTheory Asymptotics Maass.MellinK
open scoped ComplexConjugate
namespace Maass.Kuz
namespace Axis

variable {g : ℕ → ℂ} {t x y u δ : ℝ}

lemma wave_major (t : ℝ) (hu : 0 < u) (hy : u ≤ y) :
    ‖waveK t y‖ ≤ exp (-y) * ‖waveK 0 (u/2)‖ := by
  have hi (p : ℝ) (hp : 0 < p) (v : ℝ) (hv : 0 ≤ v) : Integrable
      (sch p v ∘ Complex.ofReal) := by
    have hh := sch_integrable hp hv (b := 0) (y := 0) (by positivity) (by simp)
    unfold line at hh
    simpa [Function.comp_def] using hh
  have hy' := hu.trans_le hy
  rw [wave_integral t hy',sch_abs,wave_integral 0 (by positivity),
    norm_mul,norm_mul,mul_left_comm (exp _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  rw [← sch_pos_integral,← integral_const_mul]
  have hm := hi (π*(u/2)) (by positivity) 0 le_rfl
  have h0 : Integrable (fun v : ℝ => exp (-(π*(u/2))*(exp v + exp (-v)))) := by
    have hv (v : ℝ) : ‖sch (π*(u/2)) 0 v‖ = exp (-(π*(u/2))*(exp v + exp (-v))) := by
      simpa [line] using sch_norm (π*(u/2)) 0 v 0
    simp_rw [← hv]
    exact hm.norm
  refine integral_mono (hi _ (by positivity) _ (abs_nonneg t)).norm (h0.const_mul _) fun v => ?_
  have hv : ‖sch (π*y) |t| v‖ = exp (-(π*y)*(exp v+exp (-v))) := by
    simpa [line] using sch_norm (π*y) |t| v 0
  simp only [hv,← Real.exp_add,Real.exp_le_exp]
  have h1 : 2 ≤ exp v + exp (-v) := by linarith [cosh_eq v,one_le_cosh v]
  have h2 : y ≤ π*y := le_mul_of_one_le_left hy'.le (by linarith [pi_gt_three])
  have h3 : π*u ≤ π*y := by gcongr
  linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ π*y-π*(u/2) by linarith)]

lemma wave_power (t : ℝ) (hu : 0 < u) (hy : u ≤ y) (k : ℕ) :
    ‖waveK t y‖ * y^k ≤ ‖waveK 0 (u/2)‖ * k.factorial := by
  have hy' := hu.trans_le hy
  refine (mul_le_mul_of_nonneg_right (wave_major t hu hy) (by positivity : 0 ≤ y^k)).trans ?_
  rw [mul_comm (exp _),mul_assoc,exp_neg]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [inv_mul_le_iff₀ (exp_pos _)]
  exact (div_le_iff₀ (by positivity : (0:ℝ)<k.factorial)).mp
    (pow_div_factorial_le_exp _ hy'.le k)




def shift (odd : Bool) : ℝ := if odd then 1 else 0
def sign (odd : Bool) : ℂ := if odd then -1 else 1
def trig (odd : Bool) (x : ℝ) : ℝ := if odd then sinc x else cos x

lemma trig_bound (odd : Bool) (x : ℝ) : |trig odd x| ≤ 1 := by
  cases odd
  · exact abs_cos_le_one _
  · exact abs_sinc_le_one _

lemma trig_cont (odd : Bool) : Continuous (trig odd) := by
  cases odd
  · exact continuous_cos
  · exact continuous_sinc

lemma mode_shape (odd : Bool) (t y : ℝ) :
    mode (shift odd) t y = 4 * (if odd then (y:ℂ) else 1) * waveK t y := by
  cases odd <;> simp [mode,shift,smul_eq_mul,waveK,mul_assoc]

lemma mode_power (odd : Bool) (t : ℝ) (hu : 0 < u) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, u ≤ y → ‖mode (shift odd) t y‖ * y^k ≤ C := by
  cases odd
  · refine ⟨4 * (‖waveK 0 (u/2)‖ * k.factorial),by positivity, fun y hy => ?_⟩
    simpa [mode_shape,norm_mul,mul_assoc] using
      mul_le_mul_of_nonneg_left (wave_power t hu hy k) (by norm_num : (0:ℝ) ≤ 4)
  · refine ⟨4 * (‖waveK 0 (u/2)‖ * (k+1).factorial),by positivity, fun y hy => ?_⟩
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (wave_power t hu hy (k+1))
      (by norm_num : (0:ℝ) ≤ 4))
    simp [mode_shape,abs_of_pos (hu.trans_le hy),pow_succ]
    ring

def component (odd : Bool) (g : ℕ → ℂ) (t : ℝ) (i : ℕ) (z : Plane) :=
  g (i+1) * mode (shift odd) t (↑(i+1:ℕ)*z.1) *
    ↑(trig odd (2*π*↑(i+1:ℕ)*z.2))

def sum (odd : Bool) (g : ℕ → ℂ) (t : ℝ) (z : Plane) :=
  ∑' i, component odd g t i z

lemma majorant (hg : PrimeLog.Right g) (odd : Bool) (t : ℝ) (hu : 0 < u)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ i (z : Plane), u ≤ z.1 →
      ‖component odd g t i z‖ * z.1^k ≤ M i := by
  obtain ⟨C,hc,hb⟩ := mode_power odd t hu k
  have hs := hg k (by rw [Complex.natCast_re]; exact_mod_cast hk)
  simp only [Absolute,Complex.natCast_re,Real.rpow_natCast] at hs
  refine ⟨_,hs.mul_right C,fun i z hz => ?_⟩
  let n : ℝ := ↑(i+1:ℕ)
  have hn : 1 ≤ n := by simp [n]
  have hn' : 0 < n := by linarith
  have hy := hu.trans_le hz
  have hw := hb (n*z.1) (hz.trans (le_mul_of_one_le_left hy.le hn))
  rw [component,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (trig_bound _ _))
    (pow_nonneg hy.le k)).trans ?_
  rw [norm_mul,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  rw [mul_pow]
  unfold n
  ac_rfl



lemma uniform (hg : PrimeLog.Right g) (odd : Bool) (t : ℝ) (hu : 0 < u) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ i (z : Plane), u ≤ z.1 →
      ‖component odd g t i z‖ ≤ M i := by
  obtain ⟨M,hm,hb⟩ := majorant hg odd t hu (k:=2) le_rfl
  refine ⟨_,hm.div_const (u^2),fun i z hz => (le_div_iff₀ (by positivity)).mpr ?_⟩
  exact le_trans (by gcongr) (hb i z hz)

lemma summable (hg : PrimeLog.Right g) (odd : Bool) (t : ℝ) (hy : 0 < y) (x : ℝ) :
    Summable (fun i => component odd g t i (y,x)) := by
  obtain ⟨M,hm,hb⟩ := uniform hg odd t hy
  exact Summable.of_norm_bounded hm fun i => hb i _ le_rfl

lemma continuousAt (hg : PrimeLog.Right g) (odd : Bool) (t : ℝ) {z : Plane} (hz : 0 < z.1) :
    ContinuousAt (sum odd g t) z := by
  obtain ⟨M,hm,hb⟩ := uniform hg odd t (half_pos hz)
  have hc (i : ℕ) : ContinuousOn (component odd g t i) {w : Plane | z.1/2 < w.1} := by
    intro w hw
    have hw' : 0 < w.1 := (half_pos hz).trans hw
    have hk := (waveK_cont t (show 0 < (↑(i+1:ℕ):ℝ)*w.1 by positivity)).comp
      (f:=fun p : Plane => (↑(i+1:ℕ):ℝ)*p.1) (by fun_prop)
    have ht := (trig_cont odd).comp
      (show Continuous (fun p : Plane => 2*π*↑(i+1:ℕ)*p.2) by fun_prop)
    unfold component
    simp_rw [mode_shape]
    apply ContinuousAt.continuousWithinAt
    split <;> exact ContinuousAt.mul (by fun_prop) (ht.continuousAt.ofReal)
  exact (continuousOn_tsum hc hm (fun i w hw => hb i w (le_of_lt hw))).continuousAt
    (continuous_fst.continuousAt.preimage_mem_nhds (lt_mem_nhds (half_lt_self hz)))

def axis (odd : Bool) (g : ℕ → ℂ) (t : ℝ) (y : ℝ) := sum odd g t (y,0)

lemma expansion (hg : PrimeLog.Right g) (odd : Bool) (t : ℝ) :
    Expansion (axis odd g t) (shift odd) t g := by
  intro y hy
  have he := (summable hg odd t hy 0).hasSum
  change HasSum _ (∑' i, component odd g t i (y,0))
  convert he using 1
  funext i
  cases odd <;> simp [component,trig]

lemma local_int (hg : PrimeLog.Right g) (odd : Bool) (t : ℝ) :
    LocallyIntegrableOn (axis odd g t) (Ioi 0) := by
  apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
  exact fun y hy => ((continuousAt hg odd t (z:=(y,0)) hy).comp
    (f:=fun v : ℝ => (v,(0:ℝ))) (by fun_prop)).continuousWithinAt



lemma decay (hg : PrimeLog.Right g) (odd : Bool) (t r : ℝ) :
    axis odd g t =O[atTop] (fun y : ℝ => y^r) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 (-r))
  have hk₁ : 2 ≤ k := by exact_mod_cast (le_max_left (2:ℝ) (-r)).trans hk.le
  have hk₂ : -(k:ℝ) ≤ r := by linarith [(le_max_right (2:ℝ) (-r)).trans hk.le]
  obtain ⟨M,hm,hb⟩ := majorant hg odd t zero_lt_one hk₁
  apply IsBigO.of_bound (∑' i, M i)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  have hy' := zero_lt_one.trans_le hy
  have hi := (summable hg odd t hy' 0).norm
  have hsum : ‖axis odd g t y‖ * y^k ≤ ∑' i, M i := by
    refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hi)
      (pow_nonneg hy'.le k)).trans ?_
    rw [← tsum_mul_right]
    exact (hi.mul_right _).tsum_le_tsum (fun i => hb i (y,0) hy) hm
  have hn : 0 ≤ ∑' i, M i := (mul_nonneg (norm_nonneg _) (by positivity)).trans hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hy hk₂).trans (le_abs_self _)) hn)
  rw [Real.rpow_neg hy'.le,Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact hsum

#print axioms expansion
#print axioms continuousAt
#print axioms decay

end Axis

end Maass.Kuz
