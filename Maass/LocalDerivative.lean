import Maass.LocalFactors

/-!
# Logarithmic derivatives on disks

Integrate the logarithmic derivative of the zero-free factor. Its
primitive has bounded real part by the estimate on the outer circle.
Borel–Carathéodory and Cauchy then control its derivative.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology Metric
namespace Maass.Kuz
namespace Growth

variable {L Q : ℂ → ℂ} {a : ℂ} {V : ℝ}

lemma local_log (hd : Differentiable ℂ Q) (hn : ∀ z ∈ closedBall a 10, Q z ≠ 0)
    (hb : ∀ z ∈ closedBall a 30, ‖Q z‖ ≤ ‖Q a‖ * exp V) :
    ∃ G : ℂ → ℂ, G a = 0 ∧ ∀ z ∈ ball a 10,
      HasDerivAt G (logDeriv Q z) z ∧ (G z).re ≤ V := by
  have hf : DifferentiableOn ℂ (logDeriv Q) (ball a 10) := by
    intro z hz
    exact (((hd.analyticAt z).deriv.differentiableAt).div (hd z)
      (hn z (ball_subset_closedBall hz))).differentiableWithinAt
  obtain ⟨G,h0,hg⟩ := hf.isExactOn_ball.with_val_at a 0
  let F (z : ℂ) := Q z * Complex.exp (-G z)
  have hF (z : ℂ) (hz : z ∈ ball a 10) : HasDerivAt F 0 z := by
    have hh := (hd z).hasDerivAt.mul (hg z hz).neg.cexp
    have hq := hn z (ball_subset_closedBall hz)
    convert hh using 1
    rw [logDeriv_apply]; field_simp; ring
  have ha : a ∈ ball a (10:ℝ) := mem_ball_self (by norm_num)
  refine ⟨G,h0,fun z hz => ⟨hg z hz,?_⟩⟩
  have hh : F z = F a := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball a 10).isPreconnected
    (fun w hw => (hF w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hF w hw).deriv) hz ha
  have he := congrArg norm hh
  simp only [F,h0,neg_zero,Complex.exp_zero,mul_one,norm_mul,Complex.norm_exp,
    Complex.neg_re, Real.exp_neg, ← div_eq_mul_inv] at he
  rw [div_eq_iff (exp_pos _).ne'] at he
  have hx := hb z (closedBall_subset_closedBall (by norm_num : (10:ℝ) ≤ 30)
    (ball_subset_closedBall hz))
  rw [he] at hx
  exact exp_le_exp.mp (le_of_mul_le_mul_left hx
    (norm_pos_iff.mpr (hn a (ball_subset_closedBall ha))))




lemma regular_bound (hv : 0 < V) (hd : Differentiable ℂ Q)
    (hn : ∀ z ∈ closedBall a 10, Q z ≠ 0)
    (hb : ∀ z ∈ closedBall a 30, ‖Q z‖ ≤ ‖Q a‖ * exp V)
    (z : ℂ) (hz : z ∈ closedBall a 5) :
    ‖logDeriv Q z‖ ≤ 3*V := by
  obtain ⟨G,h0,hg⟩ := local_log hd hn hb
  let H := fun w : ℂ => G (w+a)
  have ht (w : ℂ) (hw : w ∈ ball 0 10) : w+a ∈ ball a 10 := by
    simpa [mem_ball,dist_eq_norm] using hw
  have hh : DifferentiableOn ℂ H (ball 0 10) := fun w hw =>
    ((hg _ (ht w hw)).1.differentiableAt.comp w
      (show DifferentiableAt ℂ (fun v => v+a) w by fun_prop)).differentiableWithinAt
  have hr : MapsTo H (ball 0 10) {z | z.re ≤ V} := fun w hw => (hg _ (ht w hw)).2
  have hg' (w : ℂ) (hw : w ∈ closedBall z 1) : dist w a ≤ 6 := by
    linarith [mem_closedBall.mp hw,mem_closedBall.mp hz,dist_triangle w z a]
  have hD : DiffContOnCl ℂ G (ball z 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact fun w hw => (hg w (mem_ball.mpr (lt_of_le_of_lt (hg' w hw)
      (by norm_num)))).1.differentiableAt.differentiableWithinAt
  have hc (w : ℂ) (hw : w ∈ sphere z 1) : ‖G w‖ ≤ 3*V := by
    have hw' : ‖w-a‖ ≤ 6 := by rw [← dist_eq_norm]; exact hg' w (sphere_subset_closedBall hw)
    have h1 : w-a ∈ ball (0:ℂ) 10 := by rw [mem_ball,dist_zero_right]; linarith
    have hu := Complex.borelCaratheodory_zero hv hh hr (by norm_num) h1 (by simpa [H])
    simp only [H,sub_add_cancel] at hu
    exact hu.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
  rw [← (hg z (closedBall_subset_ball (by norm_num : (5:ℝ) < 10) hz)).1.deriv]
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hD hc

#print axioms regular_bound



lemma local_derivative (h : Differentiable ℂ L) (ha : L a ≠ 0) (hv : 0 < V)
    (hu : ∀ z ∈ closedBall a 30, ‖L z‖ ≤ ‖L a‖ * exp V)
    {s : Finset ℂ} (hs : ∀ z, z ∈ s ↔ z ∈ closedBall a 10 ∧ L z = 0)
    {z : ℂ} (hz : z ∈ closedBall a 5) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ w ∈ s, d ≤ ‖z-w‖) :
    L z ≠ 0 ∧ ‖logDeriv L z‖ ≤ count L s / d + 3*V := by
  obtain ⟨_,Q,hQ,hf,hn,hb⟩ := local_bound h ha hu hs
  have hz' : z ∈ closedBall a 10 := closedBall_subset_closedBall (by norm_num) hz
  have hout : z ∉ s := fun hh => by simpa using hd.trans_le (hsep z hh)
  refine ⟨fun h0 => hout ((hs z).mpr ⟨hz',h0⟩),?_⟩
  rw [log_factors s hQ hf hout (hn z hz')]
  refine (norm_add_le ..).trans (add_le_add ?_ (regular_bound hv hQ hn hb z hz))
  rw [count,Nat.cast_sum,Finset.sum_div]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun w hw => ?_)
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (by positivity) hd (hsep w hw)

lemma order_pos (h : Differentiable ℂ L) (ha : L a ≠ 0) {z : ℂ} (hz : L z = 0) :
    0 < analyticOrderNatAt L z := by
  obtain ⟨H,_,hn,he⟩ := (h.analyticAt z).analyticOrderAt_ne_top.mp (finite_order h ha z)
  by_contra! h0
  have hh := he.self_of_nhds
  simp [Nat.eq_zero_of_le_zero h0,hz] at hh
  exact hn hh.symm

lemma card_bound (h : Differentiable ℂ L) (ha : L a ≠ 0)
    {s : Finset ℂ} (hs : ∀ z ∈ s, L z = 0) : s.card ≤ count L s := by
  simpa [count] using Finset.sum_le_sum (s:=s) (f:=fun _ => 1)
    (g:=fun z => analyticOrderNatAt L z) (fun z hz => order_pos h ha (hs z hz))

#print axioms local_derivative

end Growth

end Maass.Kuz
