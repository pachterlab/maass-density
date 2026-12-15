import Maass.EisensteinLine

/-!
# A right-hand bound uniform down to Re s = 1

We apply the three-zeta inequality at horizontal displacement at least
1/log(|y|)^12. A short comparison of Dirichlet polynomials controls all
smaller displacements at once.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Real Set
namespace Maass.Kuz
open Maass.OneLine

variable {d y U L : ℝ}

lemma lower_in_strip (hu : 2 ≤ U) (hy : |y| = U) (hl : L^10 ≤ U)
    (hlog : log U = L) (hbig : 2000000000 ≤ L) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    1/L^10 ≤ ‖riemannZeta (1+d+Complex.I*y)‖ := by
  have hL : 1 ≤ L := by linarith
  have hpos : 0 < L := by linarith
  let r := max d (1/L^12)
  have hr : 0 < r := lt_max_of_lt_right (by positivity)
  have hr' : r ≤ 1 := max_le hd' (div_le_self (by norm_num) (one_le_pow₀ hL))
  have hrd : 0 ≤ r-d := sub_nonneg.mpr (le_max_left _ _)
  have hdr : r-d ≤ 1/L^12 := by unfold r; cases le_total d (1/L^12) with
    | inl h => rw [max_eq_right h]; linarith
    | inr h => rw [max_eq_left h,sub_self]; positivity
  obtain ⟨N,hN,hn,hlogN⟩ := truncation hu
  rw [hlog] at hlogN
  let z := 1+d+Complex.I*y
  have hs : 1 ≤ z.re := by simp [z,hd]
  have hz : z + ↑(r-d) = 1+r+Complex.I*y := by unfold z; push_cast; ring
  have h₀ : ‖riemannZeta z - poly z N‖ ≤ 9/L^10 :=
    vertical_bound hu hn hl hL hs (by simp [z]; linarith) (by simp [z,hy])
      (by simp [z,hy]; linarith)
  have h₁ : ‖riemannZeta (z+↑(r-d)) - poly (z+↑(r-d)) N‖ ≤ 9/L^10 := by
    rw [hz]
    exact vertical_bound hu hn hl hL (by simp [hr.le]) (by simp; linarith)
      (by simp [hy]) (by simp [hy]; linarith)
  have h₂ : ‖poly (z+↑(r-d)) N - poly z N‖ ≤ 12/L^10 := by
    refine (poly_shift hs hrd hN).trans ?_
    calc
      _ ≤ 1/L^12 * (3*L) * (4*L) := by
        have hp := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
        gcongr
        linarith
      _ = _ := by field_simp; ring
  by_contra! hsmall
  have hm : ‖riemannZeta (1+r+Complex.I*y)‖ ≤ 31/L^10 := by
    rw [← hz]
    change ‖riemannZeta z‖ < _ at hsmall
    simp only [div_eq_mul_inv] at hsmall h₂ h₁ h₀ ⊢
    linarith [norm_le_norm_sub_add (riemannZeta (z+↑(r-d))) (poly (z+↑(r-d)) N),
      norm_le_norm_sub_add (poly (z+↑(r-d)) N) (poly z N),
      norm_le_norm_sub_add (poly z N) (riemannZeta z),
      norm_sub_rev (riemannZeta z) (poly z N)]
  have hp : ‖riemannZeta (1+(r:ℂ))‖ ≤ 5*L^12 := by
    apply (near_pole hr hr').trans
    calc
      5/r ≤ 5/(1/L^12) := by gcongr; exact le_max_right _ _
      _ = _ := by field_simp
  have ht := doubled_bound hu hy hl hL hr hr' hn hlogN
  have hc : (1:ℝ) < 1 := by
    calc
      _ ≤ _ := product hr y
      _ ≤ (5*L^12)^3 * (31/L^10)^4 * (13*L) := by gcongr
      _ = 5^3 * 31^4 * 13 / L^3 := by field_simp
      _ < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [le_self_pow₀ hL (by norm_num : (3:ℕ) ≠ 0)]
  exact (lt_irrefl _) hc



lemma strip_eventual :
    ∀ᶠ U : ℝ in atTop, ∀ y : ℝ, |y| = U → ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
      1/(log U)^10 ≤ ‖riemannZeta (1+d+Complex.I*y)‖ := by
  have hg := (tendsto_exp_mul_div_rpow_atTop 10 1 zero_lt_one).comp tendsto_log_atTop
  filter_upwards [eventually_ge_atTop 2, tendsto_log_atTop.eventually
    (eventually_ge_atTop 2000000000), hg.eventually (eventually_ge_atTop 1)] with U hu hL he
  intro y hy d hd hd'
  refine lower_in_strip hu hy ?_ rfl hL hd hd'
  have hp : 0 < U := by linarith
  have hlog : 0 < log U := by linarith
  change 1 ≤ exp (1*log U) / log U ^ (10:ℝ) at he
  rw [one_mul,exp_log hp,one_le_div (by positivity)] at he
  norm_cast at he

lemma strip_compact (U : ℝ) :
    ∃ C : ℝ, ∀ y : ℝ, |y| ≤ U → ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
      ‖(riemannZeta (1+d+Complex.I*y))⁻¹‖ ≤ C := by
  let f (p : ℝ × ℝ) := 1+p.1+Complex.I*p.2
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-U) U
  have hf : Continuous f := by unfold f; fun_prop
  have hh : ContinuousOn (invZeta ∘ f) K := by
    intro x hx
    have he : 1 ≤ (f x).re := by simpa [f] using (show 0 ≤ x.1 from hx.1.1)
    exact ((invZeta_cont he).comp hf.continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hh
  refine ⟨max B ‖(riemannZeta 1)⁻¹‖,?_⟩
  intro y hy d hd hd'
  change ‖(riemannZeta (f (d,y)))⁻¹‖ ≤ _
  by_cases he : f (d,y) = 1
  · rw [he]; exact le_max_right _ _
  have hb := hB (d,y) ⟨⟨hd,hd'⟩,abs_le.mp hy⟩
  simp only [Function.comp_apply,invZeta,Function.update_of_ne he] at hb
  exact hb.trans (le_max_left _ _)

theorem reciprocal_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 1 → ∀ t : ℝ,
      ‖(riemannZeta (2*lineArg σ t))⁻¹‖ ≤ C * (1+|t|)^10 := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (strip_eventual.and (eventually_ge_atTop 2))
  obtain ⟨B,hB⟩ := strip_compact U
  refine ⟨max B (2^10),lt_max_of_lt_right (by positivity),?_⟩
  intro σ hs hs' t
  have hd : 0 ≤ 2*σ-1 := by linarith
  have hd' : 2*σ-1 ≤ 1 := by linarith
  rw [show 2*lineArg σ t = 1+↑(2*σ-1:ℝ)+Complex.I*↑(2*t:ℝ) by
    unfold lineArg; push_cast; ring]
  rcases le_total |2*t| U with h|h
  · exact (hB (2*t) h _ hd hd').trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀
        (le_add_of_nonneg_right (abs_nonneg _)))))
  obtain ⟨hg,hu⟩ := hU _ h
  have hl := log_pos (show 1 < |2*t| by linarith)
  have hx := hg (2*t) rfl _ hd hd'
  rw [one_div] at hx
  rw [norm_inv]
  calc
    _ ≤ log |2*t| ^ 10 := inv_le_of_inv_le₀ (by positivity) hx
    _ ≤ (2*(1+|t|))^10 := by
      gcongr
      have ht := log_le_sub_one_of_pos (show 0 < |2*t| by linarith)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht ⊢
      linarith
    _ ≤ _ := by rw [mul_pow]; gcongr; exact le_max_right _ _

#print axioms reciprocal_strip

end Maass.Kuz
