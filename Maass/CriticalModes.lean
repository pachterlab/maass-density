import Maass.HorizontalBound

/-!
# Positive Fourier coefficients on the critical line

For a nonzero frequency, the identity to the right of the critical line
passes to the boundary by dominated convergence. The single exceptional
parameter t = 0 is immaterial in the spectral integral.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Set Real
open scoped ComplexConjugate
namespace Maass.Kuz
open Maass.Density

def orderSch (p : ℝ) (ν : ℂ) (x : ℝ) :=
  Complex.exp (-(p:ℂ) * (Complex.exp x + Complex.exp (-↑x)) - ν*x)

lemma schlafli_order {p : ℝ} (hp : 0 < p) (ν : ℂ) :
    Maass.MellinK.besselK (ν) (2*p) = 1/2 * ∫ x : ℝ, orderSch p ν x := by
  have h0 : (p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [Maass.MellinK.besselK,exp_change _ hp,mul_assoc]
  congr 1
  erw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hx : Complex.exp (x:ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hx' : (↑(p * exp x):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hd : (↑(2*p:ℝ):ℂ)^2 / (4 * ↑(p*exp x)) = p * Complex.exp (-(x:ℂ)) := by
    rw [Complex.exp_neg,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_exp]
    push_cast
    field_simp
    ring
  rw [hd,Complex.cpow_sub _ _ hx',Complex.cpow_one,Complex.cpow_neg]
  rw [Complex.cpow_def_of_ne_zero hx',← Complex.ofReal_log (mul_pos hp (exp_pos x)).le,
    Real.log_mul hp.ne' (exp_pos x).ne',Real.log_exp,Complex.ofReal_add]
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,show (2:ℂ)*p/2 = p by ring,
    Complex.cpow_def_of_ne_zero h0,← Complex.ofReal_log hp.le]
  rw [show (↑(p*exp x):ℂ) * (_ * _) =
      Complex.exp (-↑(p*exp x) - p * Complex.exp (-(x:ℂ))) *
        (Complex.exp ((↑(log p) + x) * (ν)))⁻¹ by field_simp]
  rw [← Complex.exp_neg,← Complex.exp_add,← Complex.exp_add,orderSch,
    Complex.ofReal_mul,Complex.ofReal_exp]
  congr 1
  ring


lemma order_bound {p : ℝ} (hp : 0 < p) {ν : ℂ} (hv : |ν.re| ≤ 1) (x : ℝ) :
    ‖orderSch p ν x‖ ≤ exp (2/p) * exp (-(p/8)*x^2) := by
  rw [orderSch,Complex.norm_exp,← exp_add]
  simp only [Complex.sub_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,mul_zero,
    sub_zero,Complex.exp_re,Real.cos_zero,mul_one]
  have h₁ := mul_le_mul_of_nonneg_left (two_cosh x) hp.le
  have h₂ : -(ν.re*x) ≤ |x| :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hv)
  have h₃ : |x| ≤ 2/p + p/8*x^2 := by
    field_simp
    nlinarith [sq_nonneg (p*|x|-4),show (p*|x|)^2 = p^2*x^2 by rw [mul_pow,sq_abs]]
  apply Real.exp_le_exp.mpr
  linarith

lemma besselK_cont {p : ℝ} (hp : 0 < p) {ν : ℂ} (hv : ν.re = 0) :
    ContinuousAt (fun w => Maass.MellinK.besselK w (2*p)) ν := by
  simp_rw [schlafli_order hp]
  apply continuousAt_const.mul
  refine continuousAt_of_dominated (F := orderSch p)
    (Eventually.of_forall fun _ => by unfold orderSch; fun_prop) ?_
    ((integrable_exp_neg_mul_sq (show 0 < p/8 by positivity)).const_mul (exp (2/p)))
    (ae_of_all _ fun _ => by unfold orderSch; fun_prop)
  have hh : ∀ᶠ w : ℂ in 𝓝 ν, |w.re| < 1 :=
    Complex.continuous_re.abs.continuousAt.eventually (gt_mem_nhds (by simp [hv]))
  filter_upwards [hh] with w hw
  exact ae_of_all _ (order_bound hp hw.le)

lemma archMode_cont {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ContinuousAt (fun σ => archMode n (lineArg σ t) y) (1/2) := by
  have hz : Continuous (fun σ => lineArg σ t) := by unfold lineArg; fun_prop
  have hG : Continuous (fun σ => (Complex.Gammaℝ (2*lineArg σ t))⁻¹) :=
    Complex.differentiable_Gammaℝ_inv.continuous.comp (continuous_const.mul hz)
  have hp : 0 < π*((n:ℝ)*y) := by positivity
  have hv : (1/2-lineArg (1/2) t).re = 0 := by simp
  have hk := (besselK_cont hp hv).comp (f := fun σ => 1/2-lineArg σ t)
    (show ContinuousAt (fun σ => 1/2-lineArg σ t) (1/2) from
      (continuous_const.sub hz).continuousAt)
  simp only [archMode,if_neg hn.ne',div_eq_mul_inv _ (Complex.Gammaℝ _),mul_assoc 2 π]
  have he : ContinuousAt (fun σ => (n:ℂ)^(lineArg σ t-1/2)) (1/2) :=
    (hz.continuousAt.sub continuousAt_const).const_cpow (.inl (by exact_mod_cast hn.ne'))
  exact ((continuousAt_const.mul he).mul hG.continuousAt).mul hk



lemma positive_mode_cont (G : SmoothHeight) {n : ℕ} (hn : 0 < n)
    {y t : ℝ} (hy : 0 < y) (ht : t ≠ 0) :
    ContinuousAt (fun σ => lineMode G n σ y t) (1/2) := by
  have hz : Continuous (fun σ => lineArg σ t) := by unfold lineArg; fun_prop
  have hh : Continuous (fun σ => G.mellinLine σ t) := by
    simp_rw [← heightTransform_eq]
    exact (heightTransform_entire G).continuous.comp hz
  have hw : Continuous (fun σ => 2*lineArg σ t) := continuous_const.mul hz
  have he : 2*lineArg (1/2) t = eisArg t := by unfold lineArg eisArg; push_cast; ring
  have hr : ContinuousAt (fun σ => ramFactor n (2*lineArg σ t)) (1/2) := by
    simp only [ramFactor,if_neg hn.ne']
    have h₁ : 2*lineArg (1/2) t ≠ 1 := by rw [he]; exact eisArg_ne_one ht
    have h₂ : riemannZeta (2*lineArg (1/2) t) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by rw [he]; simp [eisArg])
    have hc : Continuous (fun σ => ∑ d ∈ n.divisors, (d:ℂ)^(1-2*lineArg σ t)) := by
      apply continuous_finset_sum
      intro d hd
      exact (continuous_const.sub hw).const_cpow
        (Or.inl (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'))
    exact hc.continuousAt.div ((differentiableAt_riemannZeta h₁).continuousAt.comp
      (f := fun σ => 2*lineArg σ t) hw.continuousAt) h₂
  exact hh.continuousAt.mul (hr.mul (archMode_cont hn hy t))

lemma nonzero_frequency : ∀ᵐ t : ℝ, t ≠ 0 := by
  rw [ae_iff]
  simp

lemma lineMode_limit (G : SmoothHeight) {n : ℕ} (hn : 0 < n)
    {y : ℝ} (hy : 0 < y) :
    Tendsto (fun σ => ∫ t, lineMode G n σ y t) (𝓝[>] (1/2))
      (𝓝 (∫ t, lineMode G n (1/2) y t)) := by
  obtain ⟨C,_,hC⟩ := lineMode_bound G hn
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => C*(1+y)/(n*y) * bump t) ?_ ?_ (bump_integrable.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (lineMode_int n G ⟨hσ,fun h => (hn.ne' h).elim⟩ hy).1
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
      with σ hσ hu
    exact ae_of_all _ (hC σ hσ (le_of_lt hu) y hy)
  · filter_upwards [nonzero_frequency] with t ht
    exact (positive_mode_cont G hn hy ht).continuousWithinAt

theorem critical_mode (G : SmoothHeight) {n : ℕ} (hn : 0 < n)
    {y : ℝ} (hy : 0 < y) :
    (incompleteWave G.val).coeff n y = conj (∫ t, lineMode G n (1/2) y t) := by
  have he : ∀ᶠ σ in 𝓝[>] ((1:ℝ)/2),
      conj (∫ t, lineMode G n σ y t) = (incompleteWave G.val).coeff n y := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [incomplete_mellin n G (σ := σ) ⟨hσ,fun h => (hn.ne' h).elim⟩ hy,
      if_neg hn.ne',zero_add]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
    ((lineMode_limit G hn hy).star)

#print axioms critical_mode


/-- One majorant works simultaneously on every compact interval of heights. -/
theorem critical_bound (G : SmoothHeight) {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y → ∀ᵐ t : ℝ,
      ‖lineMode G n (1/2) y t‖ ≤ C * (1+y) / (n*y) * bump t := by
  obtain ⟨C,hC,h⟩ := lineMode_bound G hn
  refine ⟨C,hC,fun y hy => ?_⟩
  filter_upwards [nonzero_frequency] with t ht
  have he : Tendsto (fun σ => ‖lineMode G n σ y t‖) (𝓝[>] (1/2))
      (𝓝 ‖lineMode G n (1/2) y t‖) :=
    (positive_mode_cont G hn hy ht).norm.continuousWithinAt
  refine le_of_tendsto he ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with σ hσ hu
  exact h σ hσ (le_of_lt hu) y hy t

lemma prime_integrand (G : SmoothHeight) {p : ℕ} (hp : p.Prime) (j : ℕ)
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    conj (lineMode G (p^j) (1/2) y t) =
      (√2:ℂ) * conj (G.transform t) *
        (eisAmp t * divisorWave p j t * (√y:ℂ) * waveK t ((p^j:ℕ)*y)) := by
  have he : lineArg (1/2) t = 1/2+↑t*Complex.I := by unfold lineArg; push_cast; rfl
  have hd : conj (divisorWave p j t) = divisorWave p j t := by
    rw [divisorWave_eq,divisorCos,Complex.conj_ofReal]
  have hn := pow_pos hp.pos j
  have hr : (↑(√(2*π)):ℂ) * ↑(√2) = 2 * ↑(√π) := by
    norm_cast
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),mul_right_comm,Real.mul_self_sqrt (by norm_num)]
  rw [lineMode,he,eisMode_prime hp j t hy,SmoothHeight.mellinLine_half]
  simp only [map_mul,map_div₀,Complex.conj_ofReal,starRingEnd_self_apply,hd,map_ofNat,
    waveK_real t (by positivity : 0 < ((p^j:ℕ):ℝ)*y)]
  rw [← hr]
  have hne : (↑(√(2*π)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

#print axioms critical_bound
#print axioms prime_integrand

end Maass.Kuz
