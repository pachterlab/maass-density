import Maass.HeckeProduct
import Maass.Incomplete
import Maass.MellinCompletion

/-!
# Nonvanishing of the first coefficient

A joint Hecke eigenfunction with zero first mode has no positive
frequencies. Reflection symmetry kills the negative frequencies as well.
Cuspidality removes the constant term. Fourier uniqueness then gives
pointwise vanishing at every positive height.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real
open scoped ComplexConjugate
namespace Maass.Kuz

def Wave.parity (W : Wave) (ε : ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → ∀ x : ℝ, W (y,-x) = ε * W (y,x)

variable (W : Wave) {y : ℝ}

def Wave.circle (hy : 0 < y) : C(AddCircle (1:ℝ),ℂ) where
  toFun := (W.periodic hy).lift
  continuous_toFun := by
    apply continuous_coinduced_dom.mpr
    exact W.horizontal hy

lemma Wave.circle_coe (hy : 0 < y) (x : ℝ) : W.circle hy x = W (y,x) :=
  (W.periodic hy).lift_coe x

lemma Wave.circle_coeff (hy : 0 < y) (n : ℕ) :
    _root_.fourierCoeff (W.circle hy) (n:ℤ) = conj (W.coeff n y) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,one_div,inv_one,one_smul,zero_add,
    intervalIntegral.integral_of_le zero_le_one,Wave.coeff]
  erw [← integral_conj (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards with x
  rw [W.circle_coe,smul_eq_mul,map_mul,starRingEnd_self_apply]
  congr 1
  rw [fourier_coe_apply,e,← Complex.exp_conj]
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,map_ofNat]
  push_cast
  ring_nf

variable {W} {ε : ℂ}

lemma Wave.parity.coeff (hp : W.parity ε) (hy : 0 < y) (n : ℕ) :
    _root_.fourierCoeff (W.circle hy) (-(n:ℤ)) = ε * conj (W.coeff n y) := by
  rw [← W.circle_coeff hy,fourierCoeff_eq_intervalIntegral _ _ 0,
    fourierCoeff_eq_intervalIntegral _ _ 0,one_div,inv_one,one_smul,one_smul,zero_add,neg_neg]
  have ht := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1)
    (fun x : ℝ => fourier (n:ℤ) (x : AddCircle (1:ℝ)) • W.circle hy x) 1
  rw [sub_self,sub_zero] at ht
  rw [← ht]
  erw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have he : W (y,1-x) = ε * W (y,x) := by
    rw [sub_eq_neg_add]
    exact (W.periodic hy (-x)).trans (hp y hy x)
  simp only [W.circle_coe,he,smul_eq_mul]
  rw [mul_left_comm]
  congr 2
  rw [fourier_coe_apply,fourier_coe_apply]
  push_cast
  rw [show 2*(π:ℂ)*Complex.I*↑n*(1-↑x)/1 =
    2*π*Complex.I*(-↑n)*↑x/1+↑(n:ℤ)*(2*π*Complex.I) by push_cast; ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]



theorem Wave.parity.unique (hp : W.parity ε) (hy : 0 < y)
    (h : ∀ n, W.coeff n y = 0) (x : ℝ) : W (y,x) = 0 := by
  have hz : _root_.fourierCoeff (W.circle hy) = 0 := by
    funext k
    rcases k with n|n
    · simpa only [Pi.zero_apply,h,map_zero] using W.circle_coeff hy n
    · change _root_.fourierCoeff (W.circle hy) (-↑(n+1:ℕ)) = 0
      rw [hp.coeff hy,h,map_zero,mul_zero]
  have hs : Summable (_root_.fourierCoeff (W.circle hy)) := by rw [hz]; exact summable_zero
  have he := (has_pointwise_sum_fourier_series_of_summable hs (x : AddCircle (1:ℝ))).tsum_eq
  simpa only [hz,Pi.zero_apply,zero_smul,tsum_zero,W.circle_coe] using he.symm

lemma surface_height : ∀ᵐ z ∂quotientArea, 0 < z.1 := by
  filter_upwards [chart_bottom] with z hz
  have ht := hz.1
  simp [chart,mat,frac] at ht
  linarith

variable {g : ℕ → ℂ}

theorem JointHecke.first_nonzero (he : JointHecke W g) (hp : W.parity ε)
    {u : Surface} (hw : ⇑u =ᵐ[quotientArea] W.f) (hu : u ∈ levelCusp) (hne : u ≠ 0) :
    ∃ v : ℝ, 0 < v ∧ W.coeff 1 v ≠ 0 := by
  by_contra! h0
  have hw0 (y : ℝ) (hy : 0 < y) (n : ℕ) : W.coeff n y = 0 := by
    rcases n.eq_zero_or_pos with rfl|hn
    · exact (levelCusp_iff_zero hw).mp hu _ hy
    have hv := he.coeff hn hy
    rw [h0 _ (by positivity),mul_zero] at hv
    exact (mul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))
  apply hne
  apply Lp.ext
  filter_upwards [hw,surface_height,Lp.coeFn_zero ℂ 2 quotientArea] with z hz hy h
  rw [hz,h]
  exact hp.unique hy (hw0 _ hy) z.2

#print axioms JointHecke.first_nonzero


/-- The geometric hypotheses on one nonzero joint eigenfunction. -/
structure CuspEigen (W : Wave) (g : ℕ → ℂ) : Prop where
  representative : ∃ u : Surface, ⇑u =ᵐ[quotientArea] W.f ∧ u ∈ levelCusp ∧ u ≠ 0
  reflection : ∃ ε, W.parity ε
  joint : JointHecke W g
  bounded : ∃ B : ℝ, ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖W (y,x)‖ ≤ B

namespace CuspEigen
open Maass.MellinK Asymptotics Filter

theorem first (d : CuspEigen W g) : ∃ v : ℝ, 0 < v ∧ W.coeff 1 v ≠ 0 := by
  obtain ⟨u,hw,hu,hne⟩ := d.representative
  obtain ⟨ε,hp⟩ := d.reflection
  exact d.joint.first_nonzero hp hw hu hne

theorem hecke (d : CuspEigen W g) : g 1 = 1 ∧ HeckeLaw g := by
  obtain ⟨v,hv,hc⟩ := d.first
  exact ⟨d.joint.one hv hc,d.joint.law hv hc⟩

theorem half_plane (d : CuspEigen W g) (z : ℂ) (hz : 1 < z.re) :
    Absolute g z ∧ dirichlet g z ≠ 0 := by
  obtain ⟨v,hv,hc⟩ := d.first
  obtain ⟨B,h⟩ := d.bounded
  exact ⟨d.joint.absolute hv hc h z hz,d.joint.nonzero hv hc h z hz⟩

/-- The restriction to the imaginary axis supplies the Fourier and
inversion data. Both Dirichlet-series fields are now consequences. -/
def profile (d : CuspEigen W g) (f : ℝ → ℂ) (δ t : ℝ)
    (hp : δ = 0 ∨ δ = 1) (he : Expansion f δ t g)
    (hl : LocallyIntegrableOn f (Ioi 0))
    (hi : ∀ r : ℝ, f =O[atTop] (fun x : ℝ => x^r))
    (hf : ∃ ε : ℂ, ε ≠ 0 ∧ ∀ y : ℝ, 0 < y → f y⁻¹ = ε * (y * f y)) :
    Maass.Density.Explicit.Profile g t where
  f := f
  δ := δ
  parity := hp
  fourier := he
  localInt := hl
  infinity := hi
  inversion := hf
  abs z hz := (d.half_plane z hz).1
  nonzero z hz := (d.half_plane z hz).2

#print axioms half_plane
#print axioms profile
end CuspEigen

end Maass.Kuz
