import Maass.BesselComparison

/-!
# Uniqueness of the decaying Bessel mode

Past the turning point, a decaying solution which vanishes at one
point vanishes on the half-line by the maximum principle. Uniqueness
for a linear first-order system extends this equality to every height.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology
open scoped InnerProductSpace NNReal ComplexConjugate
namespace Maass.Kuz
namespace Gap

variable {F G : ℝ → ℂ} {a q x : ℝ}

lemma Decaying.zero_of_zero_data (h : Decaying F a q)
    (hf : F x = 0) (hd : deriv F x = 0) : F = 0 := by
  funext y
  let A := min x y - 1
  let B := max x y + 1
  have hx : x ∈ Ioo A B := ⟨by dsimp [A]; linarith [min_le_left x y],
    by dsimp [B]; linarith [le_max_left x y]⟩
  have hy : y ∈ Icc A B := ⟨by dsimp [A]; linarith [min_le_right x y],
    by dsimp [B]; linarith [le_max_right x y]⟩
  let R := fun t : ℝ => (a*exp t)^2 + q
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=A) (b:=B)).exists_bound_of_continuousOn
    (f:=R) (by unfold R; fun_prop)
  let K : ℝ≥0 := ⟨max 1 C,zero_le_one.trans (le_max_left _ _)⟩
  let v := fun t : ℝ => fun w : ℂ × ℂ => (w.2,R t • w.1)
  have hv (t : ℝ) (ht : t ∈ Ioo A B) : LipschitzOnWith K (v t) univ := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u _ w _
    rw [Prod.dist_eq]
    apply max_le
    · exact (show dist u.2 w.2 ≤ dist u w by rw [Prod.dist_eq]; exact le_max_right _ _).trans
        (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
    · change dist (R t • u.1) (R t • w.1) ≤ _
      rw [dist_eq_norm]
      erw [← smul_sub,norm_smul,← dist_eq_norm]
      exact mul_le_mul ((hC t (Ioo_subset_Icc_self ht)).trans (le_max_right _ _))
        (by rw [Prod.dist_eq]; exact le_max_left _ _) dist_nonneg K.property
  let X := fun t => (F t,deriv F t)
  have hh (t : ℝ) : HasDerivAt X (v t (X t)) t := (h.first t).prodMk (h.second t)
  have hu := ODE_solution_unique_of_mem_Icc (f:=X) (g:=fun _ => 0)
    (s:=fun _ => univ) hv hx
    (continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt).continuousOn
    (fun t _ => hh t) (fun _ _ => mem_univ _) continuousOn_const
    (by intro t _; simpa [v] using hasDerivAt_const t (0:ℂ × ℂ))
    (fun _ _ => mem_univ _) (by simp [X,hf,hd])
  exact congrArg Prod.fst (hu hy)

lemma Decaying.sub_mul (h : Decaying F a q) (k : Decaying G a q) (c : ℂ) :
    Decaying (fun t => F t - c * G t) a q := by
  have hd (u : ℝ) := (h.first u).sub ((k.first u).const_mul c)
  have he : deriv (fun t => F t - c * G t) = fun t => deriv F t - c * deriv G t :=
    funext fun u => (hd u).deriv
  constructor
  · simpa using h.zero.sub (k.zero.const_mul c)
  · rw [he]
    exact hd
  intro t
  rw [he]
  convert (h.second t).sub ((k.second t).const_mul c) using 1
  erw [smul_sub,mul_smul_comm]
  rfl

#print axioms Decaying.zero_of_zero_data


theorem Decaying.zero_of_tail_root (h : Decaying F a q)
    (hr : ∀ u, x ≤ u → 0 < (a*exp u)^2 + q) (hx : F x = 0) : F = 0 := by
  have hz (y : ℝ) (hy : x ≤ y) : F y = 0 := by
    let f := fun t => ⟪F y,F t⟫_ℝ
    let g := fun t => ⟪F y,deriv F t⟫_ℝ
    have h1 (t) : HasDerivAt f (g t) t := by
      simpa only [inner_zero_left,add_zero] using (hasDerivAt_const t (F y)).inner ℝ (h.first t)
    have h2 (t) : HasDerivAt g (((a*exp t)^2 + q)*f t) t := by
      have hd := (hasDerivAt_const t (F y)).inner ℝ (h.second t)
      rw [inner_zero_left,add_zero] at hd
      erw [real_inner_smul_right] at hd
      exact hd
    have h0 : Tendsto f atTop (𝓝 0) := by
      simpa [f] using (tendsto_const_nhds (x:=F y)).inner (𝕜:=ℝ) h.zero
    by_contra he
    have hh : 0 < f y := by
      change 0 < ⟪F y,F y⟫_ℝ
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr he)
    obtain ⟨z,hz,hz'⟩ := ((eventually_ge_atTop y).and (h0.eventually (gt_mem_nhds hh))).exists
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (h1 t).continuousAt
    obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn
      (show (Icc x z).Nonempty from ⟨y,hy,hz⟩) hc.continuousOn
    have hfu : f y ≤ f u := hm ⟨hy,hz⟩
    have hxu : x < u := lt_of_le_of_ne hu.1 fun e =>
      (hh.trans_le hfu).ne' (by rw [← e]; simp [f,hx])
    have huz : u < z := lt_of_le_of_ne hu.2 fun e =>
      hz'.not_ge (e ▸ hfu)
    exact (mul_pos (hr _ hu.1) (hh.trans_le hfu)).not_ge
      (nonpositive_second (hm.isLocalMax (Icc_mem_nhds hxu huz)) h1 (h2 u))
  have he : F =ᶠ[𝓝 (x+1)] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (show x < x+1 by linarith)] with u hu using hz u hu.le
  exact h.zero_of_zero_data he.eq_of_nhds (by rw [he.deriv_eq,deriv_const])

theorem Decaying.proportional (h : Decaying F a q) (k : Decaying G a q)
    (ha : 0 < a) (hk : G ≠ 0) : ∃ c : ℂ, ∀ u, F u = c * G u := by
  have ht := Real.tendsto_exp_atTop.const_mul_atTop ha
  obtain ⟨x,hx⟩ := (ht.eventually (eventually_gt_atTop (|q|+1))).exists
  have hr (u : ℝ) (hu : x ≤ u) : 0 < (a*exp u)^2 + q := by
    have h1 : |q| + 1 < a*exp u := hx.trans_le (by gcongr)
    nlinarith [abs_nonneg q,neg_le_abs q]
  have hG : G x ≠ 0 := fun h0 => hk (k.zero_of_tail_root hr h0)
  have hz := (h.sub_mul k (F x / G x)).zero_of_tail_root hr
    (by rw [div_mul_cancel₀ _ hG,sub_self])
  exact ⟨_,fun u => sub_eq_zero.mp (congrFun hz u)⟩

#print axioms Decaying.proportional

end Gap

end Maass.Kuz
