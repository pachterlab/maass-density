import Maass.Application

/-!
# Strip estimates from the Paley–Wiener data

At a point x on the displaced line, subtract the limiting sign of
the hyperbolic tangent. Apply Cauchy's inequalities on a disk of radius
proportional to T to the main term, and on a fixed disk to the difference.
The second disk uses the order of vanishing of the original window.
-/

noncomputable section
set_option autoImplicit false
open Filter Topology Real MeasureTheory Metric
open scoped ContDiff
namespace Maass.Density
namespace ShortStrip

variable {h : ℂ → ℂ} {m : ℕ} {z : ℂ} {x y T : ℝ}

def edge : ℝ := 31/64
def δ : ℝ := cos (π*edge)
def r : ℝ := 1/256

lemma edge_pos : 0 < edge := by norm_num [edge]
lemma r_pos : 0 < r := by norm_num [r]
lemma δ_pos : 0 < δ := by
  apply cos_pos_of_mem_Ioo
  unfold edge
  constructor <;> linarith [pi_pos]

lemma cos_lower (hy : |y| ≤ π*edge) : δ ≤ cos y := by
  rw [← cos_abs]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by unfold edge; linarith [pi_pos]) hy

lemma sinh_coords (z : ℂ) :
    (Complex.sinh z).re = sinh z.re * cos z.im ∧
    (Complex.sinh z).im = cosh z.re * sin z.im := by
  have he : Complex.sinh z = Complex.sinh (z.re:ℂ) * Complex.cos z.im +
      Complex.cosh z.re * (Complex.sin z.im * Complex.I) := by
    rw [← Complex.cosh_mul_I,← Complex.sinh_mul_I,← Complex.sinh_add,Complex.re_add_im]
  rw [he]
  simp [Complex.mul_re,Complex.mul_im,Complex.sinh_ofReal_re,Complex.cos_ofReal_re,Complex.sin_ofReal_re]

lemma cosh_lower (hz : |z.im| ≤ π*edge) : δ ≤ ‖Complex.cosh z‖ := by
  have he : Complex.cosh z = Complex.cosh (z.re:ℂ) * Complex.cos z.im +
      Complex.sinh z.re * (Complex.sin z.im * Complex.I) := by
    rw [← Complex.cosh_mul_I,← Complex.sinh_mul_I,← Complex.cosh_add,Complex.re_add_im]
  have hr : (Complex.cosh z).re = cosh z.re * cos z.im := by
    rw [he]; simp [Complex.mul_re,Complex.mul_im,Complex.sinh_ofReal_re,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  apply le_trans _ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [hr]
  exact (cos_lower hz).trans (le_mul_of_one_le_left (δ_pos.le.trans (cos_lower hz))
    (one_le_cosh _))

lemma pi_bound (hz : |z.im| ≤ edge) : |((π:ℂ)*z).im| ≤ π*edge := by
  simpa [Complex.mul_im,abs_mul,abs_of_pos pi_pos] using
    (mul_le_mul_of_nonneg_left hz pi_pos.le)

lemma sinh_ne (hz : |z.im| ≤ edge) (hn : z ≠ 0) : Complex.sinh (π*z) ≠ 0 := by
  intro h0
  have hp := pi_bound hz
  have hc := δ_pos.trans_le (cos_lower hp)
  obtain ⟨hs,hi⟩ := sinh_coords (π*z)
  rw [h0,Complex.zero_re,eq_comm,mul_eq_zero] at hs
  rw [h0,Complex.zero_im,eq_comm,mul_eq_zero] at hi
  have hr := sinh_eq_zero.mp (hs.resolve_right hc.ne')
  have him := hi.resolve_left (cosh_pos _).ne'
  have ht : π*edge ≤ π/2 := by unfold edge; linarith [pi_pos]
  have hy : ((π:ℂ)*z).im = 0 := injOn_sin (abs_le.mp (hp.trans ht))
    (by constructor <;> linarith [pi_pos]) (him.trans sin_zero.symm)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero) hn (Complex.ext hr hy)

/-- The denominator after removal of the zero at the origin. -/
def den (z : ℂ) := (π:ℂ) * dslope Complex.sinh 0 (π*z)

lemma den_eq (hn : z ≠ 0) : den z = Complex.sinh (π*z) / z := by
  have hp := Complex.ofReal_ne_zero.mpr pi_ne_zero
  rw [den,dslope_of_ne _ (mul_ne_zero hp hn),slope_def_field,Complex.sinh_zero,sub_zero,sub_zero]
  field_simp

lemma den_ne (hz : |z.im| ≤ edge) : den z ≠ 0 := by
  by_cases h : z = 0
  · simp [den,h,dslope_same,Complex.deriv_sinh,pi_ne_zero]
  rw [den_eq h]
  exact div_ne_zero (sinh_ne hz h) h

lemma den_diff : Differentiable ℂ den := by
  have hd : Differentiable ℂ (dslope Complex.sinh 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).2
      Complex.differentiable_sinh.differentiableOn)
  unfold den
  fun_prop

def B (h : ℂ → ℂ) (z : ℂ) := z*h (z*Complex.I)/den z

lemma B_diff (hw : PaleyWiener h m) (hz : |z.im| ≤ edge) : DifferentiableAt ℂ (B h) z := by
  obtain ⟨g,hg,he⟩ := hw.data.order
  have hh : Differentiable ℂ h := by rw [funext he]; fun_prop
  exact DifferentiableAt.div (by fun_prop) (den_diff _) (den_ne hz)

lemma B_real (hw : PaleyWiener h m) (x : ℝ) :
    B h x = ↑(x*window h x) := by
  obtain ⟨g,hd,he,hr,hg⟩ := hw.square
  obtain ⟨a,ha⟩ := root_real hd he hr x
  have hh : h (x*Complex.I) = ↑(a^2) := by rw [hg,ha,Complex.ofReal_pow]
  by_cases hx : x = 0
  · simp [hx,B]
  rw [B,den_eq (Complex.ofReal_ne_zero.mpr hx),window,hh,Complex.ofReal_re]
  push_cast
  rw [div_div_eq_mul_div]
  ring

lemma poly_exp (n : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ,
    (|x|+1)^n * (1+x^2) ≤ D * exp |x| := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((tendsto_exp_mul_div_rpow_atTop
    ((n+2:ℕ):ℝ) 1 zero_lt_one).eventually (eventually_ge_atTop 1))
  let S := max R 1
  have hs : 1 ≤ S := le_max_right _ _
  have hs' : 0 < S := by linarith
  refine ⟨max ((S+1)^n*(1+S^2)) (2^n*2),by positivity,fun x => ?_⟩
  rcases le_total |x| S with h|h
  · refine le_trans ?_ (le_mul_of_one_le_right
      (show 0 ≤ max ((S+1)^n*(1+S^2)) ((2:ℝ)^n*2) by positivity)
      (one_le_exp_iff.mpr (abs_nonneg _)))
    apply le_trans _ (le_max_left _ _)
    rw [← sq_abs x]
    gcongr
  have hx := hs.trans h
  have hx' : 0 < |x| := by linarith
  have hh := hR |x| ((le_max_left _ _).trans h)
  rw [one_mul,rpow_natCast,one_le_div (by positivity)] at hh
  calc
    _ ≤ (2*|x|)^n*(2*|x|^2) := by
      have h1 : |x|+1 ≤ 2*|x| := by linarith
      have h2 : 1+x^2 ≤ 2*|x|^2 := by nlinarith [sq_abs x]
      gcongr
    _ = (2^n*2) * |x|^(n+2) := by rw [mul_pow,pow_add]; ring
    _ ≤ _ := mul_le_mul (le_max_right _ _) hh (by positivity) (by positivity)

lemma band_bound (hw : PaleyWiener h m) : ∃ C : ℝ, 0 < C ∧
    ∀ z : ℂ, ‖h (z*Complex.I)‖ ≤ C*exp (π/2*|z.re|) := by
  obtain ⟨H,hi,hs,hH⟩ := hw.band
  refine ⟨lOne H+1,add_pos_of_nonneg_of_pos (integral_nonneg fun _ => norm_nonneg _) one_pos,?_⟩
  intro z
  rw [hH]
  have hb : ∀ x : ℝ, ‖H x * Complex.exp (2*π*Complex.I*x*(z*Complex.I))‖ ≤
      ‖H x‖ * exp (π/2*|z.re|) := by
    intro x
    rw [norm_mul,Complex.norm_exp]
    by_cases h : H x = 0
    · simp [h]
    have hx := hs h
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply exp_le_exp.mpr
    have he : (2*π*Complex.I*(x:ℂ)*(z*Complex.I)).re = -2*π*x*z.re := by
      simp [Complex.mul_re,Complex.mul_im]
    rw [he]
    have hx' : |x| ≤ 1/4 := abs_le.mpr hx
    calc
      _ ≤ |-2*π*x*z.re| := le_abs_self _
      _ = 2*π*|x| * |z.re| := by simp [abs_mul,abs_of_pos pi_pos]
      _ ≤ 2*π*(1/4)*|z.re| := by gcongr
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le (hi.norm.mul_const (exp (π/2*|z.re|)))
    (Eventually.of_forall hb)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le

lemma far_lower (hz : |z.im| ≤ edge) (hr : 1 ≤ |z.re|) :
    δ*exp (π*|z.re|) ≤ 4*‖Complex.sinh (π*z)‖ := by
  have hc := cos_lower (pi_bound hz)
  have hh := Complex.abs_re_le_norm (Complex.sinh (π*z))
  rw [(sinh_coords _).1, abs_mul,abs_of_pos (δ_pos.trans_le hc)] at hh
  have he : ((π:ℂ)*z).re = π*z.re := by simp
  rw [he] at hh
  calc
    _ ≤ δ*(4*|sinh (π*z.re)|) := mul_le_mul_of_nonneg_left (sinh_lower _ hr) δ_pos.le
    _ ≤ 4*(|sinh (π*z.re)| * cos ((π:ℂ)*z).im) := by
      linarith [mul_le_mul_of_nonneg_left hc (abs_nonneg (sinh (π*z.re)))]
    _ ≤ _ := by linarith

lemma compact_bound (f : ℂ → ℂ) (hf : ∀ z : ℂ, |z.im| ≤ edge → ContinuousAt f z) :
    ∃ D : ℝ, ∀ z : ℂ, |z.im| ≤ edge → |z.re| ≤ 1 → ‖f z‖ ≤ D := by
  have hs := (isCompact_Icc (a := -(1:ℝ)) (b := 1)).reProdIm
    (isCompact_Icc (a := -edge) (b := edge))
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn (f := f)
    (fun z hz => (hf z (abs_le.mpr hz.2)).continuousWithinAt)
  exact ⟨D,fun z hi hr => hD z ⟨abs_le.mp hr,abs_le.mp hi⟩⟩

lemma B_decay (hw : PaleyWiener h m) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, |z.im| ≤ edge → ‖B h z‖ * (1+z.re^2) ≤ A := by
  obtain ⟨C,hc,hC⟩ := band_bound hw
  obtain ⟨D,hd,hD⟩ := poly_exp 2
  obtain ⟨E,hE⟩ := compact_bound (B h) (fun z hz => (B_diff hw hz).continuousAt)
  have hδ := δ_pos
  refine ⟨max (2*E) (D*C*4/δ),lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro z hz
  rcases le_total |z.re| 1 with hr|hr
  · apply le_trans _ (le_max_left _ _)
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul (hE z hz hr) (by nlinarith [abs_le.mp hr |>.1,abs_le.mp hr |>.2])
      (by positivity) ((norm_nonneg _).trans (hE z hz hr))
  have hn : z ≠ 0 := by intro h; norm_num [h] at hr
  have hp := norm_pos_iff.mpr (sinh_ne hz hn)
  have h1 : ‖z‖ ≤ |z.re|+1 :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by unfold edge at hz; linarith)
  have h2 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (show 0 ≤ 1+z.re^2 by positivity)).trans (hD z.re)
  have h3 : exp |z.re| * exp (π/2*|z.re|) ≤ exp (π*|z.re|) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by nlinarith [abs_nonneg z.re,pi_gt_three])
  apply le_trans _ (le_max_right _ _)
  rw [B,den_eq hn,div_div_eq_mul_div,norm_div,norm_mul,norm_mul,div_mul_eq_mul_div,
    div_le_div_iff₀ hp hδ]
  calc
    _ = (‖z‖^2*(1+z.re^2)) * ‖h (z*Complex.I)‖ * δ := by ring
    _ ≤ (D*exp |z.re|)*(C*exp (π/2*|z.re|))*δ := by gcongr; exact hC z
    _ = D*C*(δ*(exp |z.re| * exp (π/2*|z.re|))) := by ring
    _ ≤ D*C*(4*‖Complex.sinh (π*z)‖) := by
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3 hδ.le).trans
        (far_lower hz hr)) (by positivity)
    _ = _ := by ring

lemma B_order (hw : PaleyWiener h m) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, |z.im| ≤ edge → ‖B h z‖ ≤ A*‖z‖^(2*m+1) := by
  obtain ⟨C,hc,hC⟩ := B_decay hw
  obtain ⟨g,hg,he⟩ := hw.data.order
  let f := fun z : ℂ => g (z*Complex.I) / den z
  obtain ⟨D,hD⟩ := compact_bound f (fun z hz =>
    (hg.continuous.continuousAt.comp (by fun_prop : ContinuousAt (fun z : ℂ => z*Complex.I) z)).div
      (den_diff.continuous.continuousAt) (den_ne hz))
  refine ⟨max D C,hc.trans_le (le_max_right _ _),fun z hz => ?_⟩
  rcases le_total |z.re| 1 with hr|hr
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((hD z hz hr).trans (le_max_left D C)) (by positivity : 0 ≤ ‖z‖^(2*m+1)))
    unfold f
    rw [B,he,norm_div,norm_mul,norm_mul,norm_pow,norm_mul,Complex.norm_I,norm_div,pow_succ]
    exact le_of_eq (by ring)
  · have h1 := hr.trans (Complex.abs_re_le_norm z)
    exact (le_mul_of_one_le_right (norm_nonneg _) (show 1 ≤ 1+z.re^2 by nlinarith)).trans
      ((hC z hz).trans ((le_max_right D C).trans (le_mul_of_one_le_right
        (hc.le.trans (le_max_right _ _)) (one_le_pow₀ h1))))

#print axioms B_order

/-! ## Real derivatives on horizontal lines -/

def point (x y : ℝ) : ℂ := x + y*Complex.I
@[simp] lemma point_re (x y : ℝ) : (point x y).re = x := by simp [point]
@[simp] lemma point_im (x y : ℝ) : (point x y).im = y := by simp [point]

lemma on_line {f : ℂ → ℂ} (hf : ∀ x, AnalyticAt ℂ f (point x y)) (j : ℕ) :
    (∀ x, AnalyticAt ℂ (iteratedDeriv j f) (point x y)) ∧
    iteratedDeriv j (line f y) = line (iteratedDeriv j f) y := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,ih.2]
    refine ⟨fun x => (ih.1 x).deriv,?_⟩
    funext x
    have hh := (ih.1 x).differentiableAt.hasDerivAt
    have h' : HasDerivAt (fun z : ℂ => iteratedDeriv j f (z+y*Complex.I))
        (deriv (iteratedDeriv j f) (point x y)) (x:ℂ) := by
      simpa [Function.comp_def,point] using
        hh.comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).add_const ((y:ℂ)*Complex.I))
    exact h'.comp_ofReal.deriv

lemma smooth_line {f : ℂ → ℂ} (hf : ∀ x, AnalyticAt ℂ f (point x y)) :
    ContDiff ℝ ∞ (line f y) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  rw [(on_line hf j).2]
  intro x
  have hh := ((on_line hf j).1 x).differentiableAt.hasDerivAt
  have h' : HasDerivAt (fun z : ℂ => iteratedDeriv j f (z+y*Complex.I))
      (deriv (iteratedDeriv j f) (point x y)) (x:ℂ) := by
    simpa [Function.comp_def,point] using
      hh.comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).add_const ((y:ℂ)*Complex.I))
  exact h'.comp_ofReal.differentiableAt

lemma disk_estimate {f : ℂ → ℂ} {R D : ℝ} (hr : 0 < R) (j : ℕ)
    (hd : ∀ z ∈ closedBall (point x y) R, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ closedBall (point x y) R, ‖f z‖ ≤ D) :
    ‖iteratedDeriv j f (point x y)‖ ≤ j.factorial * D / R^j := by
  have h : DifferentiableOn ℂ f (closedBall (point x y) R) :=
    fun z hz => (hd z hz).differentiableWithinAt
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    (h.diffContOnCl_ball subset_rfl) (fun z hz => hb z (sphere_subset_closedBall hz))

lemma disk_coords {R : ℝ} (hz : z ∈ closedBall (point x y) R) :
    |z.re-x| ≤ R ∧ |z.im-y| ≤ R := by
  rw [mem_closedBall,dist_eq_norm] at hz
  constructor
  · simpa using (Complex.abs_re_le_norm _).trans hz
  · simpa using (Complex.abs_im_le_norm _).trans hz

/-! ## Bounds on the two disks -/

lemma depth_pos : 0 < depth := by unfold depth; positivity
lemma margin : π*(depth+r) ≤ edge := by
  have he : π*depth = 15/32 := by unfold depth; field_simp
  rw [mul_add,he]
  unfold r edge
  linarith [pi_lt_four]

lemma small_im (hy : |y| ≤ depth) (hz : z ∈ closedBall (point x y) r) :
    |z.im| ≤ depth+r := by
  have hh := (disk_coords hz).2
  rw [abs_le] at hh hy ⊢
  constructor <;> linarith [hh.1,hh.2,hy.1,hy.2]

def arg (T : ℝ) (z : ℂ) : ℂ := π*z/T
lemma arg_re (T : ℝ) (z : ℂ) : (arg T z).re = π*z.re/T := by
  simp [arg,Complex.div_ofReal_re,Complex.mul_re]
lemma arg_im (T : ℝ) (z : ℂ) : (arg T z).im = π*z.im/T := by
  simp [arg,Complex.div_ofReal_im,Complex.mul_im]

lemma big_im (ht : 1 ≤ T) (hy : |y| ≤ depth) (hz : z ∈ closedBall (point x y) (r*T)) :
    |(arg T z).im| ≤ edge := by
  have hT : 0 < T := by linarith
  have hh := (disk_coords hz).2
  have h : |z.im| ≤ (depth+r)*T := by
    have hd := le_mul_of_one_le_right depth_pos.le ht
    rw [abs_le] at hh hy ⊢
    constructor <;> linarith [hh.1,hh.2,hy.1,hy.2]
  rw [arg_im,abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos hT,div_le_iff₀ hT]
  exact (mul_le_mul_of_nonneg_left h pi_pos.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right margin hT.le)

lemma near_arg (ht : 1 ≤ T) (hy : |y| ≤ depth) (hz : z ∈ closedBall (point x y) r) :
    ‖arg T z‖ ≤ 4*(|x|+1)/T := by
  have hT : 0 < T := by linarith
  have hx := (disk_coords hz).1
  have hi := small_im hy hz
  have hm : depth+r ≤ 1/2 := by
    have h := margin
    have hd := depth_pos
    have hr := r_pos
    unfold edge at h
    nlinarith [pi_gt_three]
  have h1 : |z.re| ≤ |x|+r := by linarith [abs_sub_abs_le_abs_sub z.re x]
  have hn : ‖z‖ ≤ |x|+1 :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by unfold r at *; linarith)
  rw [arg,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos pi_pos,abs_of_pos hT]
  gcongr
  exact pi_lt_four.le

lemma compare_scale (ht : 1 ≤ T) (hz : z ∈ closedBall (point x y) (r*T)) :
    1+(x/T)^2 ≤ 3*(1+(arg T z).re^2) := by
  have hT : 0 < T := by linarith
  have hj : |z.re/T-x/T| ≤ r := by
    rw [← sub_div,abs_div,abs_of_pos hT,div_le_iff₀ hT]
    exact (disk_coords hz).1
  have hu : (z.re/T-x/T)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hj.trans (by norm_num [r]))
  rw [arg_re,mul_div_assoc,mul_pow]
  nlinarith [sq_nonneg (x/T-2*(z.re/T)),sq_nonneg (z.re/T),
    mul_le_mul_of_nonneg_right (show 1 ≤ π^2 by nlinarith [pi_gt_three]) (sq_nonneg (z.re/T))]

def bulk (h : ℂ → ℂ) (T : ℝ) (z : ℂ) := ↑(2/π*T:ℝ) * B h (arg T z)
def hyp (z : ℂ) := Complex.sinh (π*(π*z)) / Complex.cosh (π*(π*z))
def H (h : ℂ → ℂ) (T : ℝ) (z : ℂ) := bulk h T z * hyp z

lemma H_zero (hw : PaleyWiener h m) (ht : 0 < T) :
    line (H h T) 0 = scaled (window h) T := by
  funext x
  simp only [line,Complex.ofReal_zero,zero_mul,add_zero,H,bulk,arg,hyp,scaled,integrand,
    tanh_eq_sinh_div_cosh]
  have he : B h ((π:ℂ)*x/T) = ↑(π*x/T * window h (π*x/T)) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_mul] using B_real hw (π*x/T)
  rw [he]
  push_cast
  have hh := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp

lemma bulk_diff (hw : PaleyWiener h m) (ht : 1 ≤ T) (hy : |y| ≤ depth)
    (hz : z ∈ closedBall (point x y) (r*T)) : DifferentiableAt ℂ (bulk h T) z := by
  have ha : DifferentiableAt ℂ (arg T) z := by unfold arg; fun_prop
  exact (differentiableAt_const _).mul ((B_diff hw (big_im ht hy hz)).comp z ha)

lemma small_big (ht : 1 ≤ T) : closedBall (point x y) r ⊆ closedBall (point x y) (r*T) :=
  closedBall_subset_closedBall (le_mul_of_one_le_right r_pos.le ht)

lemma hyp_lower (hy : |y| ≤ depth) (hz : z ∈ closedBall (point x y) r) :
    δ ≤ ‖Complex.cosh (π*(π*z))‖ := by
  apply cosh_lower
  apply pi_bound
  have hh := (mul_le_mul_of_nonneg_left (small_im hy hz) pi_pos.le).trans margin
  simpa [Complex.mul_im,abs_mul,abs_of_pos pi_pos] using hh

lemma H_diff (hw : PaleyWiener h m) (ht : 1 ≤ T) (hy : |y| ≤ depth)
    (hz : z ∈ closedBall (point x y) r) : DifferentiableAt ℂ (H h T) z := by
  have hc := norm_pos_iff.mp (δ_pos.trans_le (hyp_lower hy hz))
  apply (bulk_diff hw ht hy (small_big ht hz)).mul
  unfold hyp
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hc

#print axioms H_diff
#print axioms H_zero
#print axioms smooth_line

def side (x : ℝ) : ℂ := if 0 ≤ x then 1 else -1

lemma norm_side (x : ℝ) : ‖side x‖ = 1 := by unfold side; split <;> simp

lemma hyp_side (hy : |y| ≤ depth) (hz : z ∈ closedBall (point x y) r) :
    ‖hyp z - side x‖ ≤ exp 1 / δ / exp |x| := by
  let u := (π:ℂ)*(π*z)
  have hn : δ ≤ ‖Complex.cosh u‖ := hyp_lower hy hz
  have hn' := norm_pos_iff.mp (δ_pos.trans_le hn)
  have hh : u.re = π^2*z.re := by simp [u,Complex.mul_re]; ring
  have hx := abs_le.mp (disk_coords hz).1
  have hp : 1 ≤ π^2 := by nlinarith [pi_gt_three]
  have hq : π^2*r ≤ 1 := by unfold r; nlinarith [pi_lt_four,pi_pos]
  have hb : ‖Complex.sinh u - side x * Complex.cosh u‖ ≤ exp (1 - |x|) := by
    unfold side
    split
    next h =>
      rw [one_mul,← norm_neg,neg_sub,Complex.cosh_sub_sinh,Complex.norm_exp,Complex.neg_re,
        abs_of_nonneg h,hh,exp_le_exp]
      nlinarith [hx.1]
    next h =>
      rw [neg_one_mul,sub_neg_eq_add,Complex.sinh_add_cosh,Complex.norm_exp,
        abs_of_neg (not_le.mp h),hh,exp_le_exp]
      nlinarith [hx.2]
  change ‖Complex.sinh u / Complex.cosh u - _‖ ≤ _
  rw [div_sub' hn',mul_comm (Complex.cosh u),norm_div]
  refine (div_le_div₀ (exp_pos _).le hb δ_pos hn).trans_eq ?_
  rw [exp_sub]
  ring

lemma bulk_bound (hw : PaleyWiener h m) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ (1:ℝ), ∀ x y : ℝ, |y| ≤ depth →
      ∀ z ∈ closedBall (point x y) (r*T), ‖bulk h T z‖ ≤ C*T*bump (x/T) := by
  obtain ⟨A,ha,hA⟩ := B_decay hw
  refine ⟨2/π*(3*A),by positivity,fun T ht x y hy z hz => ?_⟩
  have hT := zero_lt_one.trans_le ht
  have hj := hA _ (big_im ht hy hz)
  have h1 : ‖B h (arg T z)‖ * (1+(x/T)^2) ≤ 3*A := by
    refine (mul_le_mul_of_nonneg_left (compare_scale ht hz) (norm_nonneg _)).trans ?_
    linarith
  rw [bulk,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    bump,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2/π*T)).trans_eq (by ring)

def rest (h : ℂ → ℂ) (T x : ℝ) (z : ℂ) := H h T z - side x * bulk h T z

lemma rest_bound (hw : PaleyWiener h m) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ (1:ℝ), ∀ x y : ℝ, |y| ≤ depth →
      ∀ z ∈ closedBall (point x y) r, ‖rest h T x z‖ ≤ C/T^(2*m)*bump x := by
  obtain ⟨A,ha,hA⟩ := B_order hw
  obtain ⟨D,hd,hD⟩ := poly_exp (2*m+1)
  have hδ := δ_pos
  refine ⟨2/π*A*4^(2*m+1)*D*(exp 1/δ),by positivity,fun T ht x y hy z hz => ?_⟩
  have hT := zero_lt_one.trans_le ht
  have hb := (hA _ (big_im ht hy (small_big ht hz))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (near_arg ht hy hz) _)
      ha.le)
  rw [rest,H,mul_comm (side x),← mul_sub,norm_mul,bulk,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) (hyp_side hy hz)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [bump,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = (2/π*A*4^(2*m+1)*(exp 1/δ)/T^(2*m)/exp |x|) *
        ((|x|+1)^(2*m+1)*(1+x^2)) := by
      rw [div_pow,mul_pow,pow_succ T]
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hD x) (by positivity)).trans_eq (by field_simp)

#print axioms bulk_bound
#print axioms rest_bound

lemma H_analytic (hw : PaleyWiener h m) (ht : 1 ≤ T) (hy : |y| ≤ depth) (x : ℝ) :
    AnalyticAt ℂ (H h T) (point x y) := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [closedBall_mem_nhds (point x y) r_pos] with z hz
  exact H_diff hw ht hy hz

lemma split_deriv (hw : PaleyWiener h m) (ht : 1 ≤ T) (hy : |y| ≤ depth) (x : ℝ) (j : ℕ) :
    ‖iteratedDeriv j (line (H h T) y) x‖ ≤ ‖iteratedDeriv j (bulk h T) (point x y)‖ +
      ‖iteratedDeriv j (rest h T x) (point x y)‖ := by
  have ha : AnalyticAt ℂ (bulk h T) (point x y) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [closedBall_mem_nhds (point x y) r_pos] with z hz
    exact bulk_diff hw ht hy (small_big ht hz)
  have hb : AnalyticAt ℂ (fun z => side x * bulk h T z) (point x y) :=
    analyticAt_const.mul ha
  rw [(on_line (H_analytic hw ht hy) j).2]
  have he : rest h T x = H h T - (fun z => side x * bulk h T z) := rfl
  rw [he,iteratedDeriv_sub (H_analytic hw ht hy x).contDiffAt hb.contDiffAt,
    iteratedDeriv_const_mul_field]
  have hh := norm_sub_le_norm_sub_add_norm_sub (iteratedDeriv j (H h T) (point x y))
    (side x * iteratedDeriv j (bulk h T) (point x y)) 0
  rw [sub_zero,sub_zero,norm_mul,norm_side,one_mul,add_comm] at hh
  exact hh

def envelopeAt (m j : ℕ) (T x : ℝ) := T / T^j * bump (x/T) + (1/T^(2*m)) * bump x

theorem pointwise_bound (hw : PaleyWiener h m) (j : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ T ≥ (1:ℝ), ∀ y : ℝ, |y| ≤ depth → ∀ x : ℝ,
      ‖iteratedDeriv j (line (H h T) y) x‖ ≤ A*envelopeAt m j T x := by
  obtain ⟨C,hc,hC⟩ := bulk_bound hw
  obtain ⟨D,hd,hD⟩ := rest_bound hw
  have hr := r_pos
  refine ⟨j.factorial*(C+D)/r^j,by positivity,fun T ht y hy x => ?_⟩
  have hT := zero_lt_one.trans_le ht
  have hdiff : ∀ z ∈ closedBall (point x y) r, DifferentiableAt ℂ (rest h T x) z := by
    intro z hz
    exact (H_diff hw ht hy hz).sub ((differentiableAt_const _).mul
      (bulk_diff hw ht hy (small_big ht hz)))
  have h1 := disk_estimate (mul_pos hr hT) j (fun _ hz => bulk_diff hw ht hy hz)
    (hC T ht x y hy)
  have h2 := disk_estimate hr j hdiff (hD T ht x y hy)
  refine (split_deriv hw ht hy x j).trans ((add_le_add h1 h2).trans ?_)
  have hp := bump_pos (x/T)
  have hq := bump_pos x
  rw [envelopeAt,mul_add _ (T/T^j * _)]
  apply add_le_add
  · rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd.le)
        (Nat.cast_nonneg j.factorial)) (pow_nonneg hr.le j)) (by positivity))
    exact le_of_eq (by field_simp)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hc.le)
        (Nat.cast_nonneg j.factorial)) (pow_nonneg hr.le j)) (by positivity))
    exact le_of_eq (by field_simp)

#print axioms pointwise_bound

theorem line_integral (hw : PaleyWiener h m) (j : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ T ≥ (1:ℝ), ∀ y : ℝ, |y| ≤ depth →
      Integrable (iteratedDeriv j (line (H h T) y)) ∧
      (∫ x, ‖iteratedDeriv j (line (H h T) y) x‖) ≤ A*(T^2/T^j+1/T^(2*m)) := by
  obtain ⟨A,ha,hA⟩ := pointwise_bound hw j
  refine ⟨A*π,by positivity,fun T ht y hy => ?_⟩
  have hp := zero_lt_one.trans_le ht
  have h1 := (bump_integrable.comp_div hp.ne').const_mul (T/T^j)
  have h2 := bump_integrable.const_mul (1/T^(2*m))
  have hi : Integrable (fun x => A*envelopeAt m j T x) := (h1.add h2).const_mul A
  have hs := smooth_line (H_analytic hw ht hy)
  have hcont := hs.continuous_iteratedDeriv j (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))
  have hu := hi.mono' hcont.aestronglyMeasurable (ae_of_all _ (hA T ht y hy))
  refine ⟨hu,(integral_mono hu.norm hi (hA T ht y hy)).trans_eq ?_⟩
  unfold envelopeAt
  rw [integral_const_mul,integral_add h1 h2,integral_const_mul,integral_const_mul,
    Measure.integral_comp_div,bump_integral,abs_of_pos hp,smul_eq_mul]
  ring

lemma H_tails (hw : PaleyWiener h m) (ht : 1 ≤ T) : tails (H h T) depth := by
  obtain ⟨A,ha,hA⟩ := pointwise_bound hw 0
  have hp := zero_lt_one.trans_le ht
  filter_upwards [eventually_ge_atTop (A*(T*T^2+1/T^(2*m))),
    eventually_gt_atTop (0:ℝ)] with R hr hR
  intro x hx y hy
  have hy' : |y| ≤ depth := abs_le.mpr ⟨hy.1,hy.2.trans depth_pos.le⟩
  have hh := hA T ht y hy' x
  rw [iteratedDeriv_zero,envelopeAt,pow_zero,div_one,bump,bump,div_pow,
    ← sq_abs x,hx] at hh
  have h1 : (1+R^2/T^2)⁻¹ ≤ T^2/R^2 := by
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    field_simp
    nlinarith
  have h2 : (1+R^2)⁻¹ ≤ 1/R^2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  refine hh.trans ?_
  calc
    _ ≤ A*(T*(T^2/R^2)+1/T^(2*m)*(1/R^2)) := by gcongr
    _ = A*(T*T^2+1/T^(2*m))/R^2 := by ring
    _ ≤ R/R^2 := by gcongr
    _ = _ := by field_simp

theorem strip (hw : PaleyWiener h m) : StripBounds (window h) m := by
  obtain ⟨A,ha,hA⟩ := line_integral hw 0
  obtain ⟨C,hc,hC⟩ := line_integral hw (2*(m+1))
  refine ⟨2*(A+C),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
  have hp := zero_lt_one.trans_le ht
  have hy : |-depth| ≤ depth := by rw [abs_neg,abs_of_pos depth_pos]
  refine ⟨H h T,H_zero hw hp,?_,H_tails hw ht,smooth_line (H_analytic hw ht hy),?_,?_,?_⟩
  · intro z hz
    have hz' : |z.im| ≤ depth := abs_le.mpr ⟨hz.1,hz.2.trans depth_pos.le⟩
    have he : point z.re z.im = z := Complex.re_add_im _
    have hd := (H_analytic hw ht hz' z.re).differentiableAt
    rw [he] at hd
    exact hd.differentiableWithinAt
  · intro j _
    obtain ⟨D,_,hD⟩ := line_integral hw j
    exact (hD T ht _ hy).1
  · have h0 := (hA T ht _ hy).2
    rw [iteratedDeriv_zero,pow_zero,div_one] at h0
    have ht' : 1/T^(2*m) ≤ T^2 := (one_div_le_one_div_of_le zero_lt_one
      (one_le_pow₀ ht)).trans (by rw [div_one]; exact one_le_pow₀ ht)
    exact h0.trans (by nlinarith [mul_le_mul_of_nonneg_left ht' ha.le,mul_nonneg hc.le (sq_nonneg T)])
  · refine (hC T ht _ hy).2.trans ?_
    rw [Nat.mul_add,Nat.mul_one,pow_add]
    field_simp
    linarith

#print axioms strip

end ShortStrip

theorem PaleyWiener.strip_bounds {h : ℂ → ℂ} {M : ℕ} (hw : PaleyWiener h M) :
    StripBounds (window h) M := ShortStrip.strip hw

#print axioms PaleyWiener.strip_bounds

variable {h : ℂ → ℂ} {M : ℕ}

/-- Harmonic density in the full support range, conditional on the
level-one spectral, zeta density and explicit formula inputs displayed here. -/
theorem theorem12 {F : ℝ → ℂ} {s : Spectrum} (a : LocalFactors s) (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hd : Discrete s)
    (htr : TraceFormula s (window h) kl (osc (transform (window h))))
    (hz : RightDensity)
    (hf : ∀ b : ℝ, 0 < b → b < radius M → tsupport F ⊆ Set.Icc (-b) b →
      FullZetaFormula F b ∧ AllPowersFormula a F b) :
    (∀ᶠ T : ℝ in atTop, trace s (window h) T 1 ≠ 0) ∧
    Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
      atTop (𝓝 (F 0 + test F 0 / 2)) :=
  level_one (a := a) hm hc he hs
    ⟨hd,hw.data,hw.strip_bounds,htr,reflect_density hz,by
      intro b hb hb' hF
      have h2 : b < 2 := hb'.trans (by unfold radius; exact sub_lt_self _ (by positivity))
      obtain ⟨h₁,h₂⟩ := hf b hb hb' hF
      exact ⟨zeta_cutoff hc hF hb h2 hz h₁,h₂⟩⟩

#print axioms theorem12

end Maass.Density
