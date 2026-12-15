import Maass.CompletedEdges

import Maass.ScatteringGrowth

/-!
# Removing the gamma decay on a fixed vertical strip

Multiply the square of the completion by each of the exponentials
exp(±πis). A fixed polynomial denominator handles the growth of the
gamma factors. Phragmén–Lindelöf transfers the two edge estimates to
the strip. This bounds the ratio to the central value on a disk
uniformly up to a polynomial in the height.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology Asymptotics Maass.MellinK Maass.Density.Explicit
namespace Maass.Kuz
namespace Growth

def mass (L : ℂ → ℂ) (z : ℂ) := ‖L z‖^2 * exp (π*|z.im|)

variable {g : ℕ → ℂ} {t : ℝ}

def center (p : Maass.Density.Explicit.Profile g t) := 3 - p.δ
def boundary (p : Maass.Density.Explicit.Profile g t) := 35 - p.δ

lemma positions (p : Maass.Density.Explicit.Profile g t) :
    2 ≤ center p ∧ center p ≤ 3 ∧ 34 ≤ boundary p ∧ boundary p ≤ 35 := by
  rcases p.parity with hh|hh <;> norm_num [center,boundary,hh]

lemma center_mass (p : Maass.Density.Explicit.Profile g t) (he : HeckeLaw g) (h1 : g 1 = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re = center p → 1 ≤ mass (mellin p.f) z * C := by
  obtain ⟨D,hD,hd⟩ := inv_bound p.abs he h1
  let A := scale 1 ^ 2 * (π/4)^2
  have hA : 0 < A := by unfold A scale; positivity
  refine ⟨exp (π*|t|) * D^2 / A,by positivity,fun z hz => ?_⟩
  have h2 : 2 ≤ z.re := hz.symm ▸ (positions p).1
  have h3 := pow_le_pow_left₀ zero_le_one (hd z h2) 2
  rw [one_pow] at h3
  rw [mass,p.product (by linarith),norm_mul,mul_pow,← mul_div_assoc,le_div_iff₀ hA,one_mul]
  have hm := mul_le_mul (factor_lower p.δ t z hz) h3 zero_le_one (by positivity)
  rw [mul_one] at hm
  exact hm.trans_eq (by ring)

lemma edge_mass (p : Maass.Density.Explicit.Profile g t) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re = boundary p ∨ z.re = 1-boundary p →
      mass (mellin p.f) z ≤ C*(1+|z.im|)^68 := by
  obtain ⟨D,hD,hd⟩ := dirichlet_bound p.abs
  let A := scale 17 ^ 2 * (2*π)^2 * (18+|t|)^68 * D^2
  have hA : 0 < A := by unfold A scale; positivity
  have hh (z : ℂ) (hz : z.re = boundary p) : mass (mellin p.f) z ≤ A*(1+|z.im|)^68 := by
    have h2 : 2 ≤ z.re := by linarith [(positions p).2.2.1]
    have ht := mul_le_mul (factor_upper p.δ t z hz)
      (pow_le_pow_left₀ (norm_nonneg _) (hd z h2) 2) (sq_nonneg _) (by positivity)
    rw [mass,p.product (by linarith),norm_mul,mul_pow,mul_right_comm]
    exact ht.trans_eq (mul_right_comm _ _ _)
  obtain ⟨ε,_,hf⟩ := p.symmetry
  refine ⟨A + ‖ε‖^2*A,by positivity,fun z hz => ?_⟩
  rcases hz with hz|hz
  · exact (hh z hz).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  · have ht := hh (1-z) (by simp; linarith)
    rw [mass,show mellin p.f z = ε * mellin p.f (1-z) by simpa using hf (1-z),
      norm_mul,mul_pow,mul_assoc]
    simp only [mass,Complex.sub_im,Complex.one_im,zero_sub,abs_neg] at ht
    apply (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity)




def damp (L : ℂ → ℂ) (a : ℝ) (z : ℂ) :=
  (L z)^2 * Complex.exp (-(a:ℂ)*Complex.I*z) / (z+80)^68

lemma norm_damp (L : ℂ → ℂ) (a : ℝ) (z : ℂ) :
    ‖damp L a z‖ = ‖L z‖^2 * exp (a*z.im) / ‖z+80‖^68 := by
  simp [damp,norm_pow,Complex.norm_exp]

lemma denom (z : ℂ) (hz : -35 ≤ z.re) : 1 ≤ ‖z+80‖ ∧ |z.im| ≤ ‖z+80‖ := by
  constructor
  · refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re,Complex.re_ofNat]
    linarith
  simpa using Complex.abs_im_le_norm (z+80)

lemma damp_diff {L : ℂ → ℂ} (h : Differentiable ℂ L) (a : ℝ) {b : ℝ} (hb : b ≤ 35) :
    DiffContOnCl ℂ (damp L a) (Complex.re ⁻¹' Ioo (1-b) b) := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have hs := closure_minimal
    (show (Complex.re ⁻¹' Ioo (1-b) b) ⊆ {z : ℂ | -35 ≤ z.re} from
      fun x hu => show -35 ≤ x.re from by linarith [show 1-b < x.re from hu.1])
    (isClosed_le continuous_const Complex.continuous_re) hz
  have hn := (norm_pos_iff.mp (zero_lt_one.trans_le (denom z hs).1))
  apply DifferentiableAt.differentiableWithinAt
  unfold damp
  fun_prop (disch := exact pow_ne_zero _ hn)

lemma damp_bound {L : ℂ → ℂ} {a b C : ℝ} (ha : |a| ≤ π)
    (hC : 0 < C)
    (h : ∀ z : ℂ, z.re = b ∨ z.re = 1-b → mass L z ≤ C * (1+|z.im|)^68)
    (z : ℂ) (hz : z.re = b ∨ z.re = 1-b) (hz' : -35 ≤ z.re) :
    ‖damp L a z‖ ≤ C*2^68 := by
  obtain ⟨h1,h2⟩ := denom z hz'
  have hx : a*z.im ≤ π*|z.im| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    gcongr
  rw [norm_damp,div_le_iff₀ (by positivity),mul_assoc C,← mul_pow]
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (sq_nonneg _)).trans
    ((h z hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hC.le))



theorem strip_mass (p : Maass.Density.Explicit.Profile g t) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1-boundary p ≤ z.re → z.re ≤ boundary p →
      mass (mellin p.f) z ≤ C * ‖z+80‖^68 := by
  obtain ⟨C,hC,he⟩ := edge_mass p
  have hm (s : ℂ) : MellinConvergent p.f s :=
    mellinConvergent_of_isBigO_rpow (a:=s.re+1) (b:=s.re-1)
      p.localInt (p.infinity _) (by linarith) (p.origin _) (by linarith)
  obtain ⟨A,hA,ha⟩ := bounded_mellin (hm (-35)) (hm 35)
  obtain ⟨hb,hb'⟩ := (positions p).2.2
  refine ⟨C*2^68,by positivity,fun z hl hu => ?_⟩
  obtain ⟨a,ha',heq⟩ : ∃ a : ℝ, |a| ≤ π ∧ a*z.im = π*|z.im| := by
    rcases le_total 0 z.im with h|h
    · exact ⟨π,by rw [abs_of_pos pi_pos],by rw [abs_of_nonneg h]⟩
    exact ⟨-π,by rw [abs_neg,abs_of_pos pi_pos],by rw [abs_of_nonpos h]; ring⟩
  have hd : ‖damp (mellin p.f) a z‖ ≤ C*2^68 := by
    apply PhragmenLindelof.vertical_strip (damp_diff p.entire a hb') ?_ ?_ ?_ hl hu
    · refine ⟨1/100, (lt_div_iff₀ (by linarith)).mpr (by linarith [Real.pi_gt_three]),
        400, isBigO_iff.mpr ⟨A^2,?_⟩⟩
      filter_upwards [Filter.mem_inf_of_right (mem_principal_self _)] with w hw
      obtain ⟨hw1,hw2⟩ : 1-boundary p < w.re ∧ w.re < boundary p := hw
      have hw3 : -35 ≤ w.re := by linarith
      have hw4 := ha w (by norm_num; linarith) (by norm_num; linarith)
      have hx : a*w.im ≤ 400 * exp (1/100 * |w.im|) := by
        have h : a*w.im ≤ 4*|w.im| :=
          (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact ha'.trans Real.pi_lt_four.le)
        linarith [Real.add_one_le_exp (1/100 * |w.im|)]
      rw [norm_damp,Real.norm_of_nonneg (exp_pos _).le]
      exact (div_le_self (by positivity) (one_le_pow₀ (denom _ hw3).1)).trans
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw4 _) (exp_le_exp.mpr hx)
          (exp_pos _).le (sq_nonneg _))
    · exact fun w hw => damp_bound ha' hC he w (.inr hw) (by linarith)
    · exact fun w hw => damp_bound ha' hC he w (.inl hw) (by linarith)
  rw [norm_damp,heq,div_le_iff₀ (pow_pos (zero_lt_one.trans_le (denom z (by linarith)).1) _)] at hd
  exact hd

#print axioms strip_mass



open Metric

def anchor (r y : ℝ) : ℂ := r + y*Complex.I
@[simp] lemma anchor_re (r y : ℝ) : (anchor r y).re = r := by simp [anchor]
@[simp] lemma anchor_im (r y : ℝ) : (anchor r y).im = y := by simp [anchor]

lemma disk_coordinates {r y : ℝ} (hr : r ∈ Icc (2:ℝ) 3) {z : ℂ}
    (hz : z ∈ closedBall (anchor r y) 30) :
    -28 ≤ z.re ∧ z.re ≤ 33 ∧ |y| ≤ |z.im| + 30 ∧ ‖z+80‖ ≤ 150 * (1+|y|) := by
  rw [mem_closedBall,dist_eq_norm] at hz
  have hx := (Complex.abs_re_le_norm _).trans hz
  have hi := (Complex.abs_im_le_norm _).trans hz
  simp only [Complex.sub_re,Complex.sub_im,anchor_re,anchor_im,abs_le] at hx hi
  have hl : -28 ≤ z.re := by linarith [hr.1]
  have hu : z.re ≤ 33 := by linarith [hr.2]
  refine ⟨hl,hu,abs_le.mpr ⟨by linarith [neg_le_abs z.im],by linarith [le_abs_self z.im]⟩,?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.add_re,Complex.add_im,Complex.re_ofNat,Complex.im_ofNat,add_zero]
  rw [abs_of_nonneg (by linarith : 0 ≤ z.re+80)]
  have hj : |z.im| ≤ |y|+30 := abs_le.mpr
    ⟨by linarith [neg_le_abs y],by linarith [le_abs_self y]⟩
  linarith [abs_nonneg y]

lemma poly_exp {C : ℝ} (hC : 0 < C) (x : ℝ) :
    C * (1+|x|)^68 ≤ exp ((C+136)*√(1+|x|)) := by
  let u := √(1+|x|)
  have hu : 1 ≤ u := Real.one_le_sqrt.mpr (by simp)
  have hc : C ≤ exp (C*u) :=
    (show C ≤ C*u+1 by nlinarith).trans (Real.add_one_le_exp _)
  have hv : 1+|x| ≤ (exp u)^2 := by
    have ht : u ≤ exp u := by linarith [Real.add_one_le_exp u]
    exact (sq_sqrt (by positivity : 0 ≤ 1+|x|)).symm.le.trans (by
      exact pow_le_pow_left₀ (sqrt_nonneg _) ht _)
  refine (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hv 68)
    (by positivity) (exp_pos _).le).trans_eq ?_
  rw [← pow_mul,← Real.exp_nat_mul,← exp_add]
  unfold u
  norm_num
  ring



/-- Local growth measured relative to a point on the absolutely convergent line. -/
def DiskBound (L : ℂ → ℂ) (r D : ℝ) : Prop :=
  ∀ y : ℝ, ∀ z ∈ closedBall (anchor r y) 30,
    ‖L z‖ ≤ ‖L (anchor r y)‖ * exp (D * √(1+|y|))

theorem completed_disk (p : Maass.Density.Explicit.Profile g t)
    (he : HeckeLaw g) (h1 : g 1 = 1) :
    ∃ D : ℝ, 1 ≤ D ∧ DiskBound (mellin p.f) (center p) D := by
  obtain ⟨A,hA,ha⟩ := center_mass p he h1
  obtain ⟨C,hC,hc⟩ := strip_mass p
  let B := A*C*150^68*exp (30*π)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B+136, by linarith, fun y z hz => ?_⟩
  obtain ⟨hl,hu,hb,_⟩ := positions p
  obtain ⟨hl',hu',hi,hw⟩ := disk_coordinates ⟨hl,hu⟩ hz
  let a := anchor (center p) y
  let L := mellin p.f
  have h0 := ha a (anchor_re ..)
  have hm : mass L z ≤ C * (150*(1+|y|))^68 :=
    (hc z (by linarith) (by linarith)).trans (by gcongr)
  have hx : exp (π*|y|) ≤ exp (π*|z.im|) * exp (30*π) := by
    rw [← exp_add, exp_le_exp]
    nlinarith [Real.pi_pos]
  have h2 : ‖L z‖^2 ≤ ‖L a‖^2 * (B*(1+|y|)^68) := by
    apply le_of_mul_le_mul_right _ (exp_pos (π*|y|))
    calc
      _ ≤ mass L z * exp (30*π) := by rw [mass, mul_assoc]; gcongr
      _ ≤ C * (150*(1+|y|))^68 * exp (30*π) := by gcongr
      _ ≤ C * (150*(1+|y|))^68 * exp (30*π) * (mass L a * A) :=
        le_mul_of_one_le_right (by positivity) h0
      _ = _ := by
        rw [mass,show a.im = y from anchor_im .., mul_pow]
        unfold B
        ac_rfl
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, sq (exp _), ← Real.exp_add]
  refine h2.trans (mul_le_mul_of_nonneg_left ((poly_exp hB y).trans ?_) (sq_nonneg _))
  exact exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))

#print axioms completed_disk

end Growth

end Maass.Kuz
