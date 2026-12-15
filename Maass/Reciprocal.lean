import Mathlib

/-!
# An elementary polylogarithmic bound on the one-line

Approximate ζ by a finite Dirichlet polynomial and an integral, first in
the open half-plane and then by continuity on the boundary. Apply the
3-4-1 product inequality at horizontal distance (log |t|)^(-12).
-/

noncomputable section
set_option autoImplicit false
open Real Filter Topology Finset
namespace Maass.OneLine

variable {s : ℂ} {x y a : ℝ} {N : ℕ}

def term (s : ℂ) (x : ℝ) := (x:ℂ)^(-s)
def primitive (s : ℂ) (x : ℝ) := (x:ℂ)^(1-s)/(1-s)
def poly (s : ℂ) (N : ℕ) := ∑ n ∈ Ico 1 N, term s n

lemma term_deriv (s : ℂ) (hx : 0 < x) :
    HasDerivAt (term s) (-s * (x:ℂ)^(-s-1)) x := by
  have h := (hasDerivAt_id' (x:ℂ)).cpow_const (c := -s)
    (Complex.ofReal_mem_slitPlane.mpr hx)
  simpa [term] using h.comp_ofReal

lemma primitive_deriv (hn : s ≠ 1) (hx : 0 < x) :
    HasDerivAt (primitive s) (term s x) x := by
  have h := (hasDerivAt_id' (x:ℂ)).cpow_const (c := 1-s)
    (Complex.ofReal_mem_slitPlane.mpr hx)
  simpa only [primitive,term,mul_one,show 1-s-1 = -s by ring,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn.symm)] using h.comp_ofReal.div_const (1-s)

lemma term_bound (hs : 1 ≤ s.re) (hx : 1 ≤ x) : ‖term s x‖ ≤ x⁻¹ := by
  rw [term,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx),
    Complex.neg_re,← rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le hx (by linarith)

lemma term_change (hs : 1 ≤ s.re) (ha : 1 ≤ a) (hx : x ∈ Set.Icc a (a+1)) :
    ‖term s x - term s a‖ ≤ ‖s‖/a^2 := by
  have hp := zero_lt_one.trans_le ha
  have hh : ∀ y ∈ Set.Ico a (a+1), ‖-s * (y:ℂ)^(-s-1)‖ ≤ ‖s‖/a^2 := by
    intro y hy
    have hy' := hp.trans_le hy.1
    rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos hy',div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Complex.sub_re,Complex.neg_re,Complex.one_re,← rpow_two,← rpow_neg hp.le]
    exact (rpow_le_rpow_of_exponent_le (ha.trans hy.1) (by linarith : -s.re-1 ≤ -2)).trans
      (rpow_le_rpow_of_nonpos hp hy.1 (by norm_num))
  exact (norm_image_sub_le_of_norm_deriv_le_segment'
    (fun y hy => (term_deriv s (hp.trans_le hy.1)).hasDerivWithinAt) hh x hx).trans
    (mul_le_of_le_one_right (by positivity) (by linarith [hx.2]))

lemma cell (hs : 1 ≤ s.re) (hn : s ≠ 1) (ha : 1 ≤ a) :
    ‖primitive s (a+1) - primitive s a - term s a‖ ≤
      2*‖s‖*(a⁻¹ - (a+1)⁻¹) := by
  have hp := zero_lt_one.trans_le ha
  let g := fun x : ℝ => primitive s x - ↑(x-a:ℝ) * term s a
  have hg (x : ℝ) (hx : x ∈ Set.Icc a (a+1)) :
      HasDerivAt g (term s x - term s a) x := by
    have h : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    simpa [g] using (primitive_deriv hn (hp.trans_le hx.1)).sub
      ((h.sub_const (a:ℂ)).mul_const (term s a))
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (hg x hx).hasDerivWithinAt)
    (fun _ hx => term_change hs ha ⟨hx.1,hx.2.le⟩) (a+1) ⟨by linarith,le_rfl⟩
  simp only [g,add_sub_cancel_left,sub_self,Complex.ofReal_zero,Complex.ofReal_one,
    one_mul,zero_mul,sub_zero,mul_one] at h
  rw [sub_right_comm]
  refine h.trans ?_
  field_simp
  nlinarith [norm_nonneg s]

lemma finite_error (hs : 1 ≤ s.re) (hn : s ≠ 1) (ha : 1 ≤ N) {L : ℕ} (hL : N ≤ L) :
    ‖(poly s L - primitive s L) - (poly s N - primitive s N)‖ ≤
      2*‖s‖*((N:ℝ)⁻¹ - (L:ℝ)⁻¹) := by
  induction L, hL using Nat.le_induction with
  | base => simp
  | succ L hl ih =>
    have hp : (1:ℝ) ≤ L := by exact_mod_cast ha.trans hl
    have h := cell hs hn hp
    refine (norm_sub_le_norm_sub_add_norm_sub _ (poly s L - primitive s L) _).trans
      ((add_le_add (b := 2*‖s‖*((L:ℝ)⁻¹-((L:ℝ)+1)⁻¹)) ?_ ih).trans_eq ?_)
    · rw [poly,poly,sum_Ico_succ_top (ha.trans hl),Nat.cast_succ,← norm_neg]
      convert h using 2
      ring
    · push_cast
      ring

lemma limit_poly (hs : 1 < s.re) : Tendsto (poly s) atTop (𝓝 (riemannZeta s)) := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  apply (Complex.summable_one_div_nat_cpow.mpr hs).hasSum.tendsto_sum_nat.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sum_range_eq_add_Ico _ hn]
  simp [poly,term,Complex.cpow_neg,Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs),
    one_div]

lemma limit_primitive (hs : 1 < s.re) :
    Tendsto (fun n : ℕ => primitive s n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℂ)^(1-s)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    dsimp
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.sub_re,
      Complex.one_re,neg_sub]
  simpa [primitive] using h.div_const (1-s)

lemma open_bound (hs : 1 < s.re) (ha : 1 ≤ N) :
    ‖riemannZeta s - poly s N‖ ≤ 2*‖s‖/N + 1/‖1-s‖ := by
  have hn : s ≠ 1 := by intro h; simp [h] at hs
  have h := ((limit_poly hs).sub (limit_primitive hs)).sub_const (poly s N - primitive s N)
  rw [sub_zero] at h
  have h1 : ‖riemannZeta s - (poly s N - primitive s N)‖ ≤ 2*‖s‖/N := by
    apply le_of_tendsto h.norm
    filter_upwards [eventually_ge_atTop N] with n hn'
    rw [div_eq_mul_inv]
    exact (finite_error hs.le hn ha hn').trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (by positivity)) (by positivity))
  have h2 : ‖primitive s N‖ ≤ 1/‖1-s‖ := by
    have hp : (1:ℝ) ≤ N := by exact_mod_cast ha
    rw [primitive,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hp),
      Complex.sub_re,Complex.one_re]
    exact div_le_div_of_nonneg_right (rpow_le_one_of_one_le_of_nonpos hp (by linarith))
      (norm_nonneg _)
  convert (norm_sub_le (riemannZeta s - (poly s N - primitive s N)) (primitive s N)).trans
    (add_le_add h1 h2) using 2
  abel

lemma closed_bound (hs : 1 ≤ s.re) (hn : s ≠ 1) (ha : 1 ≤ N) :
    ‖riemannZeta s - poly s N‖ ≤ 2*‖s‖/N + 1/‖1-s‖ := by
  have hg : Tendsto (fun x : ℝ => s+x) (𝓝[>] 0) (𝓝 s) := by
    simpa using ((continuous_const (y := s)).add Complex.continuous_ofReal).continuousWithinAt
      (s := Set.Ioi 0) (x := 0) |>.tendsto
  have hp : ContinuousAt (fun z => poly z N) s := by
    unfold ContinuousAt poly
    apply tendsto_finset_sum
    intro n h
    have hn' : (0:ℝ) < n := by exact_mod_cast (mem_Ico.mp h).1
    exact (continuousAt_id.neg.const_cpow
      (a := s) (.inl (Complex.ofReal_ne_zero.mpr hn'.ne'))).tendsto
  have hl := ((differentiableAt_riemannZeta hn).continuousAt.sub hp).norm
  have hr : ContinuousAt (fun z : ℂ => 2*‖z‖/N + 1/‖1-z‖) s := by
    exact (continuousAt_const.mul continuousAt_id.norm |>.div_const _).add
      (continuousAt_const.div (continuousAt_const.sub continuousAt_id).norm
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn.symm)))
  apply le_of_tendsto_of_tendsto (hl.tendsto.comp hg) (hr.tendsto.comp hg)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact open_bound (by simp only [Complex.add_re,Complex.ofReal_re]; linarith [show 0 < x from hx]) ha

#print axioms closed_bound

lemma partial_sum (N : ℕ) :
    ∑ n ∈ Ico 1 N, (n:ℝ)⁻¹ ≤ 1 + log N := by
  have h := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  refine le_trans ?_ h
  exact sum_le_sum_of_subset_of_nonneg (fun n hn =>
    mem_Icc.mpr ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.le⟩) (by intros; positivity)

lemma poly_bound (hs : 1 ≤ s.re) (N : ℕ) :
    ‖poly s N‖ ≤ 1 + log N :=
  (norm_sum_le _ _).trans ((sum_le_sum (fun (n : ℕ) (hn : n ∈ Ico 1 N) =>
    term_bound hs (show 1 ≤ (n:ℝ) by exact_mod_cast (mem_Ico.mp hn).1))).trans
    (partial_sum N))

variable {d : ℝ}

lemma term_shift (hs : 1 ≤ s.re) (hd : 0 ≤ d) (hx : 1 ≤ x) :
    ‖term (s+d) x - term s x‖ ≤ (d*log x) * x⁻¹ := by
  have hp := zero_lt_one.trans_le hx
  have he : term (s+d) x = term s x * ↑(exp (-(d*log x))) := by
    rw [term,term,neg_add,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hp.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (-↑d),
      Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_log hp.le]
    congr 2
    ring
  rw [he,← mul_sub_one,norm_mul,mul_comm]
  have hlog := log_nonneg hx
  apply mul_le_mul _ (term_bound hs hx) (norm_nonneg _) (by positivity)
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hd (log_nonneg hx)))))]
  linarith [add_one_le_exp (-(d*log x))]

lemma poly_shift (hs : 1 ≤ s.re) (hd : 0 ≤ d) (ha : 1 ≤ N) :
    ‖poly (s+d) N - poly s N‖ ≤ d * log N * (1 + log N) := by
  have hp : (1:ℝ) ≤ N := by exact_mod_cast ha
  rw [poly,poly,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (partial_sum N)
    (mul_nonneg hd (log_nonneg hp))))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
  refine (term_shift hs hd hn').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans_le hn') ?_) hd) (by positivity))
  exact_mod_cast (mem_Ico.mp hn).2.le

variable {U L : ℝ}

lemma vertical_bound (hu : 2 ≤ U) (hn : U^2 ≤ (N:ℝ)) (hl : L^10 ≤ U)
    (hL : 1 ≤ L) (hs : 1 ≤ s.re) (hr : s.re ≤ 2)
    (hi : U ≤ |s.im|) (hi' : |s.im| ≤ 2*U) :
    ‖riemannZeta s - poly s N‖ ≤ 9/L^10 := by
  have hp : 0 < U := by linarith
  have hn' : 1 ≤ N := by exact_mod_cast (show (1:ℝ) ≤ N by nlinarith)
  have h1 : U ≤ ‖1-s‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simpa using hi
  have h2 : ‖s‖ ≤ 4*U := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos (zero_lt_one.trans_le hs)]
    linarith
  have hs' : s ≠ 1 := by
    intro he
    rw [he,sub_self,norm_zero] at h1
    linarith
  refine (closed_bound hs hs' hn').trans ?_
  calc
    _ ≤ 2 * (4*U)/U^2 + 1/U := by gcongr
    _ = 9/U := by field_simp; ring
    _ ≤ _ := by gcongr

lemma near_pole (hd : 0 < d) (hd' : d ≤ 1) :
    ‖riemannZeta (1 + (d:ℂ))‖ ≤ 5/d := by
  have h := open_bound (s := 1 + d) (by simp [hd]) (N := 1) le_rfl
  have h1 : ‖1 + (d:ℂ)‖ = 1+d := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  simp [poly,h1,abs_of_pos hd] at h
  refine h.trans ?_
  field_simp
  nlinarith

lemma product (hd : 0 < d) (y : ℝ) :
    1 ≤ ‖riemannZeta (1 + (d:ℂ))‖^3 *
      ‖riemannZeta (1 + d + Complex.I*y)‖^4 *
      ‖riemannZeta (1 + d + 2*Complex.I*y)‖ := by
  simpa only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
    norm_mul,norm_pow] using
    DirichletCharacter.norm_LFunction_product_ge_one (1 : DirichletCharacter ℂ 1) hd y

lemma truncation (hu : 2 ≤ U) :
    ∃ N : ℕ, 1 ≤ N ∧ U^2 ≤ (N:ℝ) ∧ log N ≤ 3*log U := by
  let N := ⌈U^2⌉₊
  have h := Nat.le_ceil (U^2)
  have hu' : 1 ≤ U^2 := by nlinarith
  have hn : 1 ≤ N := by exact_mod_cast hu'.trans h
  have ht : (N:ℝ) ≤ U^3 := by
    refine (Nat.ceil_lt_add_one (sq_nonneg U)).le.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg U)]
  refine ⟨N,hn,h,?_⟩
  simpa using log_le_log (zero_lt_one.trans_le (hu'.trans h)) ht

lemma shifted_small (hu : 2 ≤ U) (hy : |y| = U) (hl : L^10 ≤ U)
    (hL : 1 ≤ L) (hd : d = 1/L^12) (hd' : d ≤ 1)
    (hn : U^2 ≤ (N:ℝ)) (hn' : 1 ≤ N) (hlog : log N ≤ 3*L)
    (hz : ‖riemannZeta (1 + Complex.I*y)‖ ≤ 1/L^10) :
    ‖riemannZeta (1 + d + Complex.I*y)‖ ≤ 31/L^10 := by
  have hdp : 0 < d := hd.symm ▸ (by positivity : 0 < 1/L^12)
  let z := 1 + Complex.I*y
  have h₀ : ‖riemannZeta z - poly z N‖ ≤ 9/L^10 :=
    vertical_bound hu hn hl hL (by simp [z]) (by simp [z]) (by simp [z,hy])
      (by simp [z,hy]; linarith)
  have h₁ : ‖riemannZeta (z+d) - poly (z+d) N‖ ≤ 9/L^10 :=
    vertical_bound hu hn hl hL (by simp [z,hdp.le]) (by simp [z]; linarith)
      (by simp [z,hy]) (by simp [z,hy]; linarith)
  have h₂ : ‖poly (z+d) N - poly z N‖ ≤ 12/L^10 := by
    refine (poly_shift (s := z) (by simp [z]) hdp.le hn').trans ?_
    calc
      _ ≤ d * (3*L) * (4*L) := by
        have hpos := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn')
        gcongr
        linarith
      _ = _ := by rw [hd]; field_simp; ring
  rw [add_right_comm]
  change ‖riemannZeta (z+d)‖ ≤ _
  have h₃ : ‖riemannZeta z‖ ≤ 1/L^10 := hz
  simp only [div_eq_mul_inv] at h₃ h₂ h₁ h₀ ⊢
  linarith [norm_le_norm_sub_add (riemannZeta (z+d)) (poly (z+d) N),
    norm_le_norm_sub_add (poly (z+d) N) (poly z N),
    norm_le_norm_sub_add (poly z N) (riemannZeta z),
    norm_sub_rev (riemannZeta z) (poly z N)]

lemma doubled_bound (hu : 2 ≤ U) (hy : |y| = U) (hl : L^10 ≤ U)
    (hL : 1 ≤ L) (hd : 0 < d) (hd' : d ≤ 1)
    (hn : U^2 ≤ (N:ℝ)) (hlog : log N ≤ 3*L) :
    ‖riemannZeta (1 + d + 2*Complex.I*y)‖ ≤ 13*L := by
  let z := 1 + d + 2*Complex.I*y
  have h : ‖riemannZeta z - poly z N‖ ≤ 9/L^10 :=
    vertical_bound hu hn hl hL (by simp [z,hd.le]) (by simp [z]; linarith)
      (by simp [z,abs_mul,hy]; linarith) (by simp [z,abs_mul,hy])
  have h₁ := poly_bound (s := z) (by simp [z,hd.le]) N
  have h₂ : (9:ℝ)/L^10 ≤ 9 := div_le_self (by norm_num) (one_le_pow₀ hL)
  exact (norm_le_norm_sub_add _ (poly z N)).trans ((add_le_add h h₁).trans (by linarith))

theorem large_lower (hu : 2 ≤ U) (hy : |y| = U) (hl : L^10 ≤ U)
    (hlog : log U = L) (hbig : 2000000000 ≤ L) :
    1/L^10 ≤ ‖riemannZeta (1 + Complex.I*y)‖ := by
  have hL : 1 ≤ L := by linarith
  let d := 1/L^12
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hL)
  obtain ⟨N,hN,hn,hlogN⟩ := truncation hu
  rw [hlog] at hlogN
  by_contra! hz
  have hp : ‖riemannZeta (1 + (d:ℂ))‖ ≤ 5*L^12 := by
    refine (near_pole hd hd').trans_eq ?_
    simp [d,div_eq_mul_inv]
  have hs := shifted_small hu hy hl hL rfl hd' hn hN hlogN hz.le
  have ht := doubled_bound hu hy hl hL hd hd' hn hlogN
  have hc : (1:ℝ) < 1 := by
    calc
      _ ≤ _ := product hd y
      _ ≤ (5*L^12)^3 * (31/L^10)^4 * (13*L) := by gcongr
      _ = 5^3 * 31^4 * 13 / L^3 := by field_simp
      _ < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [le_self_pow₀ hL (by norm_num : (3:ℕ) ≠ 0)]
  exact (lt_irrefl _) hc

theorem eventual_lower :
    ∀ᶠ U : ℝ in atTop, ∀ y : ℝ, |y| = U →
      1/(log U)^10 ≤ ‖riemannZeta (1 + Complex.I*y)‖ := by
  have hg := (tendsto_exp_mul_div_rpow_atTop 10 1 zero_lt_one).comp tendsto_log_atTop
  filter_upwards [eventually_ge_atTop 2, tendsto_log_atTop.eventually
    (eventually_ge_atTop 2000000000), hg.eventually (eventually_ge_atTop 1)] with U hu hL he
  intro y hy
  refine large_lower hu hy ?_ rfl hL
  have hp : 0 < U := by linarith
  have hlog : 0 < log U := by linarith
  change 1 ≤ exp (1*log U) / log U ^ (10:ℝ) at he
  rw [one_mul,exp_log hp,one_le_div (by positivity)] at he
  norm_cast at he

/-- The reciprocal has a removable singularity at the pole. Mathlib assigns
a finite value to ζ(1), so we keep that single value in the final bound. -/
def invZeta : ℂ → ℂ := Function.update (fun z => (riemannZeta z)⁻¹) 1 0

lemma invZeta_cont (hs : 1 ≤ s.re) : ContinuousAt invZeta s := by
  unfold invZeta
  by_cases h : s = 1
  · subst s
    rw [continuousAt_update_same]
    have ht : Tendsto (fun z : ℂ => z - 1) (𝓝[≠] 1) (𝓝 0) := by
      simpa using (show Tendsto (fun z : ℂ => z) (𝓝[≠] 1) (𝓝 1) from
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub_const 1
    have hg := ht.div riemannZeta_residue_one one_ne_zero
    rw [zero_div] at hg
    apply hg.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact div_mul_cancel_left₀ (sub_ne_zero.mpr (show z ≠ 1 from hz)) _
  · rw [continuousAt_update_of_ne h]
    exact (differentiableAt_riemannZeta h).continuousAt.inv₀
      (riemannZeta_ne_zero_of_one_le_re hs)

lemma bounded_interval (U : ℝ) :
    ∃ C : ℝ, ∀ y : ℝ, |y| ≤ U → ‖(riemannZeta (1 + Complex.I*y))⁻¹‖ ≤ C := by
  let g := fun y : ℝ => 1 + Complex.I*y
  have hg : Continuous g := by unfold g; fun_prop
  have hc : Continuous (invZeta ∘ g) := continuous_iff_continuousAt.mpr
    (fun y => (invZeta_cont (s := g y) (by simp [g])).comp hg.continuousAt)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -U) (b := U)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B ‖(riemannZeta 1)⁻¹‖,?_⟩
  intro y hy
  by_cases he : g y = 1
  · change ‖(riemannZeta (g y))⁻¹‖ ≤ _
    rw [he]
    exact le_max_right _ _
  · have h := hB y (abs_le.mp hy)
    simp only [Function.comp_apply,invZeta,Function.update_of_ne he] at h
    exact h.trans (le_max_left _ _)

lemma line_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, ‖(riemannZeta (1 + 2 * t * Complex.I))⁻¹‖ ≤
      B * (1 + log (1+|t|))^10 := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (eventual_lower.and (eventually_ge_atTop 2))
  obtain ⟨C,hC⟩ := bounded_interval U
  refine ⟨max 1 C,lt_max_of_lt_left zero_lt_one,?_⟩
  intro t
  have he : 1 + 2 * (t:ℂ) * Complex.I = 1 + Complex.I * ↑(2*t:ℝ) := by push_cast; ring
  rw [he]
  have h1 : 1 ≤ 1+log (1+|t|) :=
    le_add_of_nonneg_right (log_nonneg (le_add_of_nonneg_right (abs_nonneg _)))
  rcases le_total |2*t| U with h|h
  · exact (hC (2*t) h).trans ((le_max_right _ _).trans (le_mul_of_one_le_right
      (zero_le_one.trans (le_max_left _ _)) (one_le_pow₀ h1)))
  obtain ⟨hg,hu⟩ := hU _ h
  have ht : 0 < |t| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu; linarith
  have hlog : log |2*t| ≤ 1+log (1+|t|) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),log_mul (by norm_num) ht.ne']
    exact add_le_add (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
      (log_le_log ht (by linarith))
  have hl := log_pos (show 1 < |2*t| by linarith)
  rw [norm_inv]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  refine le_trans ?_ (pow_le_pow_left₀ hl.le hlog 10)
  have hx := hg (2*t) rfl
  rw [one_div] at hx
  exact inv_le_of_inv_le₀ (by positivity) hx

theorem reciprocal_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ,
      (π * ‖riemannZeta (1 + 2 * t * Complex.I)‖^2)⁻¹ ≤ B * (1 + log (1+|t|))^20 := by
  obtain ⟨C,hC,h⟩ := line_bound
  refine ⟨C^2 * π⁻¹,by positivity,?_⟩
  intro t
  have h' := pow_le_pow_left₀ (norm_nonneg _) (h t) 2
  rw [norm_inv,inv_pow,mul_pow,← pow_mul] at h'
  rw [mul_inv_rev]
  refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ π⁻¹)).trans_eq ?_
  ring

#print axioms reciprocal_bound
end Maass.OneLine
