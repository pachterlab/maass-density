import Maass.KLAmplitude

/-!
# Contour shift in the spectral variable

Combining the two exponential bounds leaves a positive decay rate 1/(8T).
This justifies the reflection argument and the shift through the entire
strip from 0 to -31/64.
-/
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate
namespace Maass.Kuz
open Maass.Density Maass.Density.ShortStrip

variable {g h : ℂ → ℂ} {M : ℕ} {T p : ℝ}

def integrandK (g : ℂ → ℂ) (T p : ℝ) (z : ℂ) := amplitude g T z * branchK p z

def damping (T : ℝ) := 1/(8*T)
def angleK (T : ℝ) := π/2 - damping T

lemma rates (ht : 1 ≤ T) :
    0 < damping T ∧ 0 ≤ angleK T ∧ angleK T < π/2 := by
  have ht' : 0 < T := by linarith
  have hd : 0 < damping T := by unfold damping; positivity
  have h1 : damping T ≤ 1/8 := by unfold damping; rw [div_le_iff₀ (by positivity)]; linarith
  unfold angleK
  exact ⟨hd,by linarith [pi_gt_three],by linarith⟩

lemma integrandK_diff (hg : Differentiable ℂ g) (ht : 1 ≤ T) (hp : 0 < p)
    {z : ℂ} (hz : |z.im| ≤ edge) : DifferentiableAt ℂ (integrandK g T p) z :=
  (amplitude_diff hg ht hz).mul
    (branchK_diff hp (hz.trans_lt (by norm_num [edge])))

lemma integrandK_bound (hw : PaleyWiener h M) (hg : Differentiable ℂ g)
    (hs : ∀ z, h z = g z ^ 2) (ht : 1 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 0 < p → ∀ v ∈ Icc (-edge) 0, ∀ t : ℝ,
      ‖line (integrandK g T p) v t‖ ≤
        C * branchWeight (angleK T) p v * exp (-damping T*|t|) := by
  obtain ⟨D,hd,hD⟩ := amplitude_bound hw hg hs ht
  have hm := expMass_nonneg (1/2)
  refine ⟨D*(expMass (1/2)+1),by positivity,fun p hp v hv t => ?_⟩
  obtain ⟨_,hb0,hb⟩ := rates ht
  let z := (t:ℂ) + v*Complex.I
  have hi : z.im = v := by simp [z]
  have hr : z.re = t := by simp [z]
  have h1 := hD z (by rw [hi]; exact abs_le.mpr ⟨hv.1,hv.2.trans edge_pos.le⟩)
  have h2 := branchK_bound hp (z := z) (by rw [hi]; exact ⟨le_trans
    (by norm_num [edge]) hv.1,hv.2⟩) hb0 hb
  rw [hi,hr] at h2
  rw [hr] at h1
  have he : exp ((π/2-1/(4*T))*|t|) * exp (-angleK T*|t|) =
      exp (-damping T*|t|) := by
    rw [← exp_add]
    congr 1
    have hT : 0 < T := by linarith
    unfold angleK damping
    field_simp
    ring
  have hw' : 0 ≤ branchWeight (angleK T) p v := by unfold branchWeight; positivity
  rw [line,integrandK,norm_mul]
  apply (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans
  rw [← he]
  calc
    _ = D*expMass (1/2) * branchWeight (angleK T) p v *
      (exp ((π/2-1/(4*T))*|t|) * exp (-angleK T*|t|)) := by ring
    _ ≤ _ := by gcongr; linarith

lemma integrandK_shift (hw : PaleyWiener h M) (hg : Differentiable ℂ g)
    (hs : ∀ z, h z = g z ^ 2) (ht : 1 ≤ T) (hp : 0 < p) :
    Integrable (fun t : ℝ => integrandK g T p t) ∧
    (∫ t : ℝ, integrandK g T p t) = ∫ t : ℝ, line (integrandK g T p) (-edge) t := by
  obtain ⟨C,hc,hC⟩ := integrandK_bound hw hg hs ht
  have hd := (rates ht).1
  have ha {z : ℂ} (hz : z.im ∈ Icc (-edge) 0) :=
    integrandK_diff hg ht hp (z := z) (abs_le.mpr ⟨hz.1,hz.2.trans edge_pos.le⟩)
  have hi (v : ℝ) (hv : v ∈ Icc (-edge) 0) : Integrable (line (integrandK g T p) v) := by
    have hm : Continuous (line (integrandK g T p) v) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      exact (ha (z := (t:ℂ)+v*Complex.I) (by simpa using hv)).continuousAt.comp
        (f := fun x : ℝ => (x:ℂ)+v*Complex.I) (show ContinuousAt (fun x : ℝ => (x:ℂ)+v*Complex.I) t by fun_prop)
    exact ((exp_abs_int hd).const_mul _).mono' hm.aestronglyMeasurable
      (ae_of_all _ (hC p hp v hv))
  have hs' : tails (integrandK g T p) edge := by
    have hb : Continuous (branchWeight (angleK T) p) := by unfold branchWeight; fun_prop (disch := exact hp.ne')
    obtain ⟨E,hE⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-edge) 0) hb.continuousOn
    apply exp_tails (C := C*E) hd
    intro v hv t
    exact (hC p hp v hv t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hE v hv)) hc.le) (exp_pos _).le)
  have hi0 := hi 0 ⟨by linarith [edge_pos],le_rfl⟩
  have hc' := contour edge_pos.le hs' (fun _ hz => (ha hz).differentiableWithinAt)
    hi0 (hi _ ⟨le_rfl,by linarith [edge_pos]⟩)
  constructor
  · simpa only [show line (integrandK g T p) 0 = (fun x : ℝ => integrandK g T p x) by
      ext x; simp [line]] using hi0
  simpa only [line,Complex.ofReal_zero,zero_mul,add_zero] using hc'


lemma synthesis_split (hg : Differentiable ℂ g) (he : Function.Even g)
    (hr : ∀ x : ℝ, conj (g x) = g x) (T : ℝ) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    synthesis (signedFactor g T) y t =
      (Complex.I * ↑(π*y) * √y / (2*(π:ℂ)^2)) *
        (integrandK g T (π*y) t + integrandK g T (π*y) ↑(-t)) := by
  rw [synthesis,integrandK,integrandK,amplitude_real hg he hr,amplitude_real hg he hr,
    factor_even he,mul_neg,sinh_neg]
  push_cast
  have hw := wave_split t hy
  rw [Complex.ofReal_mul] at hw
  linear_combination (Complex.sinh (↑π*t) * ↑(signedFactor g T t) * ↑(√y) / (π:ℂ)^2) *
    hw

theorem inverse_shift (hw : PaleyWiener h M) (hg : Differentiable ℂ g)
    (he : Function.Even g) (hr : ∀ x : ℝ, conj (g x) = g x) (hs : ∀ z, h z = g z ^ 2)
    (ht : 1 ≤ T) {y : ℝ} (hy : 0 < y) :
    inverseKL (signedFactor g T) y =
      conj ((Complex.I * ↑(π*y) * √y / (π:ℂ)^2) *
        ∫ t : ℝ, line (integrandK g T (π*y)) (-edge) t) := by
  obtain ⟨hi,hc⟩ := integrandK_shift hw hg hs ht (mul_pos pi_pos hy)
  rw [inverseKL,if_pos hy,← hc]
  simp_rw [synthesis_split hg he hr T hy]
  erw [integral_const_mul,integral_add hi hi.comp_neg]
  erw [integral_neg_eq_self (fun t : ℝ => integrandK g T (π*y) t)]
  congr 1
  ring!

def heightPower := 1/2 + edge

lemma heightPower_eq : heightPower = 63/64 := by norm_num [heightPower,edge]

lemma height_factor {b y : ℝ} (hy : 0 < y) (C D : ℝ) :
    π*y*√y/π^2 * (C * branchWeight b (π*y) (-edge) * D) =
    (C * exp (4/(cos b/2)) * π^(-(1 + -edge)) * D / π) *
      y^heightPower * exp (-(π*cos b)*y) := by
  have h : heightPower = ((1:ℝ)+1/2) + (-(1 + -edge)) := by unfold heightPower; ring
  rw [branchWeight,Real.mul_rpow pi_pos.le hy.le,Real.sqrt_eq_rpow,h,
    Real.rpow_add hy,Real.rpow_add hy,Real.rpow_one,show -(π*y*cos b) = -(π*cos b)*y by ring]
  field_simp

/-- The exponent 63/64 is strictly larger than the 31/32 needed for the
absolute moment of the orbital integrals. The exponential is useful at infinity. -/
theorem inverse_bound (hw : PaleyWiener h M) (hg : Differentiable ℂ g)
    (he : Function.Even g) (hr : ∀ x : ℝ, conj (g x) = g x) (hs : ∀ z, h z = g z ^ 2)
    (ht : 1 ≤ T) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ y : ℝ, 0 < y →
      ‖inverseKL (signedFactor g T) y‖ ≤ C * y^heightPower * exp (-c*y) := by
  obtain ⟨C,hc,hC⟩ := integrandK_bound hw hg hs ht
  obtain ⟨hd,hb0,hb⟩ := rates ht
  have hm := expMass_nonneg (damping T)
  have hcos : 0 < cos (angleK T) := cos_pos_of_mem_Ioo ⟨by linarith,hb⟩
  let D := C * exp (4/(cos (angleK T)/2)) * π^(-(1 + -edge)) * expMass (damping T) / π
  have hn : 0 ≤ D := by unfold D; positivity
  refine ⟨D+1,π*cos (angleK T),by positivity,by positivity,fun y hy => ?_⟩
  rw [inverse_shift hw hg he hr hs ht hy,Complex.norm_conj,norm_mul,norm_div,norm_mul,
    norm_mul,Complex.norm_I,one_mul,norm_pow,Complex.norm_real,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (mul_pos pi_pos hy).le,
    Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg pi_pos.le]
  have h1 := norm_integral_le_of_norm_le
    ((exp_abs_int hd).const_mul (C * branchWeight (angleK T) (π*y) (-edge)))
    (ae_of_all _ (hC _ (mul_pos pi_pos hy) (-edge) ⟨le_rfl,neg_nonpos.mpr edge_pos.le⟩))
  rw [integral_const_mul] at h1
  apply (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
  rw [height_factor hy]
  change D * _ * _ ≤ _
  gcongr
  linarith

#print axioms inverse_shift
#print axioms inverse_bound

end Maass.Kuz
