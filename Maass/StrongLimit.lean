import Maass.Whittaker

/-!
# Passing to a spectral limit without a Weyl-law assumption

Mixed geometric products at n = 1 control the Hilbert norm. A bound on
each fixed Hecke multiplier propagates the Cauchy property. Coordinates
are recovered by continuity in the discrete part and by a subsequence on
the continuous line. This avoids exchanging a limit with an uncontrolled
spectral sum.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter Topology Finset
open scoped ComplexConjugate InnerProductSpace
namespace Maass.Kuz
open Maass.Density

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {s : Spectrum} {b : HilbertBasis ℕ ℂ H}

lemma basis_squares (b : HilbertBasis ℕ ℂ H) (v : H) :
    HasSum (fun u => ‖⟪b u,v⟫_ℂ‖^2) (‖v‖^2) := by
  apply Complex.hasSum_ofReal.mp
  have he (u : ℕ) : ⟪v,b u⟫_ℂ * ⟪b u,v⟫_ℂ = ↑(‖⟪b u,v⟫_ℂ‖^2) := by
    rw [← inner_conj_symm,Complex.conj_mul',Complex.ofReal_pow]
  simpa only [he,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow] using
    b.hasSum_inner_mul_inner v v

lemma line_squares (v : Line) : (∫ t : ℝ, ‖v t‖^2) = ‖v‖^2 := by
  apply Complex.ofReal_injective
  erw [← integral_complex_ofReal,Complex.ofReal_pow,← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v,L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by simp only [RCLike.inner_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma line_int (v : Line) : Integrable (fun t : ℝ => ‖v t‖^2) :=
  ((Lp.memLp v).integrable_norm_pow (p := 2) (by decide))

lemma norm_compare (b : HilbertBasis ℕ ℂ H) {x y : Space H} {B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ u, ‖⟪b u,x.ofLp.1⟫_ℂ‖ ≤ B * ‖⟪b u,y.ofLp.1⟫_ℂ‖)
    (he : ∀ᵐ t : ℝ, ‖x.ofLp.2 t‖ ≤ B * ‖y.ofLp.2 t‖) :
    ‖x‖ ≤ B * ‖y‖ := by
  have h1 : ‖x.ofLp.1‖^2 ≤ B^2 * ‖y.ofLp.1‖^2 := by
    refine hasSum_le (fun u => ?_) (basis_squares b _) ((basis_squares b _).mul_left _)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hd u) _
  have h2 : ‖x.ofLp.2‖^2 ≤ B^2 * ‖y.ofLp.2‖^2 := by
    rw [← line_squares,← line_squares,← integral_const_mul]
    refine integral_mono_ae (line_int _) ((line_int _).const_mul _) ?_
    filter_upwards [he] with t ht
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ht _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,mul_add]
  exact add_le_add h1 h2


lemma divisorWave_le (p j : ℕ) (t : ℝ) : ‖divisorWave p j t‖ ≤ j+1 := by
  unfold divisorWave
  refine (norm_sum_le _ _).trans ?_
  simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,Real.exp_zero]
  simp

lemma Resolution.bound (d : Resolution s b) (hd : Discrete s) {p : ℕ} (hp : p.Prime)
    (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ F G : Test,
      ‖d.P F (p^j) - d.P G (p^j)‖ ≤ B * ‖d.P F 1 - d.P G 1‖ := by
  obtain ⟨A,hA⟩ := hd.bounded (p^j)
  let B := max A ((j:ℝ)+1)
  have hj : (j:ℝ)+1 ≤ B := le_max_right _ _
  have hb : 0 ≤ B := le_trans (by positivity) hj
  refine ⟨B,hb,fun F G => norm_compare b hb ?_ ?_⟩
  · intro u
    have he : ‖eig s u (p^j)‖ ≤ B := by
      unfold eig
      split_ifs
      · rw [norm_one]
        exact le_trans (by simp) hj
      exact (hA _).trans (le_max_left _ _)
    have h (L : Test) : ⟪b u,(d.P L (p^j)).ofLp.1⟫_ℂ =
        eig s u (p^j) * ⟪b u,(d.P L 1).ofLp.1⟫_ℂ := by
      have h1 := (d.coords L hp 0).disc u
      rw [pow_zero,show eig s u 1 = 1 by simp [eig]] at h1
      rw [(d.coords L hp j).disc,h1]
      ring
    change ‖⟪b u,(d.P F (p^j)).ofLp.1 - (d.P G (p^j)).ofLp.1⟫_ℂ‖ ≤
      B * ‖⟪b u,(d.P F 1).ofLp.1 - (d.P G 1).ofLp.1⟫_ℂ‖
    rw [inner_sub_right,inner_sub_right,h,h,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  · have h (L : Test) : ∀ᵐ t : ℝ, (d.P L (p^j)).ofLp.2 t =
        divisorWave p j t * (d.P L 1).ofLp.2 t := by
      have h1 := (d.coords L hp 0).line
      simp only [pow_zero,divisorWave_one,mul_one] at h1
      filter_upwards [h1,(d.coords L hp j).line] with t ht ht'
      rw [ht,ht']
      ring
    filter_upwards [h F,h G,Lp.coeFn_sub (d.P F (p^j)).ofLp.2 (d.P G (p^j)).ofLp.2,
      Lp.coeFn_sub (d.P F 1).ofLp.2 (d.P G 1).ofLp.2] with t hF hG h1 h2
    refine le_trans (le_of_eq (congrArg norm h1)) ?_
    refine le_trans ?_ (le_of_eq (congrArg (fun z : ℂ => B * ‖z‖) h2.symm))
    rw [Pi.sub_apply,Pi.sub_apply,hF,hG,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right ((divisorWave_le p j t).trans hj) (norm_nonneg _)


lemma coord_limit {d : Resolution s b} {v : ℕ → Space H} {v₀ : Space H}
    {p j : ℕ} {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (h : ∀ i, Coordinates d (v i) p j (F i))
    (hv : Tendsto v atTop (𝓝 v₀)) (hf : ∀ t, Tendsto (fun i => F i t) atTop (𝓝 (f t))) :
    Coordinates d v₀ p j f := by
  constructor
  · intro u
    have ha : Tendsto (fun i => (v i).ofLp.1) atTop (𝓝 v₀.ofLp.1) :=
      ((WithLp.fstL 2 ℂ H Line).continuous.tendsto _).comp hv
    have hk := (tendsto_const_nhds (x := b u)).inner (𝕜 := ℂ) ha
    simp only [(h _).disc] at hk
    exact tendsto_nhds_unique hk ((hf _).const_mul _)
  · have ha : Tendsto (fun i => (v i).ofLp.2) atTop (𝓝 v₀.ofLp.2) :=
      ((WithLp.sndL 2 ℂ H Line).continuous.tendsto _).comp hv
    obtain ⟨ns,hns,he⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
    filter_upwards [he,ae_all_iff.mpr (fun i => (h i).line)] with t ht ht'
    simp only [ht'] at ht
    exact tendsto_nhds_unique ht (((hf t).comp hns.tendsto_atTop).const_mul _)

lemma project1 : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_fst

lemma project2 : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_snd

lemma pair_top {α : Type} {l : Filter α} {f g : α → ℕ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun i => (f i,g i)) l atTop := by
  rw [← prod_atTop_atTop_eq]
  exact hf.prodMk hg

lemma cauchy_of_inner {v : ℕ → Space H} {L : ℂ}
    (h : Tendsto (fun ij : ℕ × ℕ => ⟪v ij.1,v ij.2⟫_ℂ) atTop (𝓝 L)) : CauchySeq v := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have he := ((h.comp (pair_top project1 project1)).sub h).sub
    ((h.comp (pair_top project2 project1)).sub (h.comp (pair_top project2 project2)))
  simp only [sub_self,Function.comp_def,← inner_sub_right,← inner_sub_left] at he
  have hr := he.norm.sqrt
  simpa only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, Real.norm_eq_abs,
    abs_norm,norm_zero,Real.sqrt_zero,sqrt_sq (norm_nonneg _),dist_eq_norm] using hr

variable [CompleteSpace H]

theorem Resolution.strong (d : Resolution s b) (hd : Discrete s) {p : ℕ} (hp : p.Prime)
    (j : ℕ) {F : ℕ → Test} {f : ℝ → ℂ}
    (hf : ∀ t, Tendsto (fun i => hat (F i) t) atTop (𝓝 (f t)))
    (hc : CauchySeq (fun i => d.P (F i) 1)) :
    ∃ x, Tendsto (fun i => d.P (F i) (p^j)) atTop (𝓝 x) ∧ Coordinates d x p j f := by
  obtain ⟨B,_,hB⟩ := d.bound hd hp j
  have hn : CauchySeq (fun i => d.P (F i) (p^j)) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hc ⊢
    simp only [dist_eq_norm] at hc ⊢
    exact squeeze_zero (fun _ => norm_nonneg _) (fun ij => hB (F ij.1) (F ij.2))
      (by simpa using hc.const_mul B)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hn
  exact ⟨x,hx,coord_limit (fun i => d.coords (F i) hp j) hx hf⟩

#print axioms Resolution.strong

end Maass.Kuz
