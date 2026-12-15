import Maass.BoundedModes

/-!
# A uniform Hecke bound from the triangular action

A deliberately coarse polynomial bound suffices. It depends on the
index only. The supremum need not be attained.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology MeasureTheory Maass.Density
open scoped ComplexConjugate InnerProductSpace
namespace Maass.Kuz

variable {W : Wave} {g : ℕ → ℂ} {n : ℕ} {B : ℝ}

lemma triangle_le (hb : 0 ≤ B) (h : ∀ y : ℝ, 0 < y → ∀ x, ‖W (y,x)‖ ≤ B)
    {y : ℝ} (hy : 0 < y) (x : ℝ) {q : ℕ × ℕ} (hq : q ∈ n.divisorsAntidiagonal) :
    ‖triangle W y q x‖ ≤ n * B := by
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hq
  have hh : 0 < q.1 * q.2 := by rw [he]; exact Nat.pos_of_ne_zero hn
  have h1 : 0 < q.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul hh.ne')
  have h2 : 0 < q.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hh.ne')
  have hl : q.2 ≤ n := he ▸ Nat.le_mul_of_pos_left _ h1
  unfold triangle heckeRow
  refine (norm_sum_le ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B (fun _ _ => h _ (by positivity) _)).trans ?_
  rw [Finset.card_range,nsmul_eq_mul]
  gcongr

lemma hecke_le (hn : 0 < n) (hb : 0 ≤ B) (h : ∀ y : ℝ, 0 < y → ∀ x, ‖W (y,x)‖ ≤ B)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ‖heckeValue W n y x‖ ≤ (n:ℝ)^2 * B := by
  have h1 : (1:ℝ) ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  rw [heckeValue,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)).trans ?_
  rw [Nat.sum_divisorsAntidiagonal (fun r d => triangle W y (r,d) x)]
  refine (norm_sum_le ..).trans ?_
  have hm (i) (hi : i ∈ n.divisors) : (i,n/i) ∈ n.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hi),hn.ne'⟩
  refine (Finset.sum_le_card_nsmul _ _ (n*B)
    (fun i hi => triangle_le hb h hy x (hm i hi))).trans ?_
  rw [nsmul_eq_mul,sq,mul_assoc]
  gcongr
  exact Nat.card_divisors_le_self _



theorem CuspEigen.polynomial (h : CuspEigen W g) (hn : 0 < n) :
    ‖g n‖ ≤ (n:ℝ)^2 := by
  let S := {b : ℝ | ∃ (y : ℝ), 0 < y ∧ ∃ x : ℝ, ‖W (y,x)‖ = b}
  obtain ⟨C,hc⟩ := h.bounded
  have hb : BddAbove S := ⟨C,by rintro _ ⟨y,hy,x,rfl⟩; exact hc y hy x⟩
  have hall (y : ℝ) (hy : 0 < y) (x : ℝ) : ‖W (y,x)‖ ≤ sSup S :=
    le_csSup hb ⟨y,hy,x,rfl⟩
  have hs : 0 < sSup S := by
    obtain ⟨y,hy,hh⟩ := h.first
    by_contra! h0
    have hz (x : ℝ) : W (y,x) = 0 := norm_le_zero_iff.mp ((hall y hy x).trans h0)
    exact hh (by simp [Wave.coeff,hz])
  by_cases hg : g n = 0
  · simp [hg]
  have hg' := norm_pos_iff.mpr hg
  apply le_of_mul_le_mul_right _ hs
  rw [mul_comm ‖g n‖,← le_div_iff₀ hg']
  refine csSup_le (s:=S) ⟨‖W (1,0)‖,1,zero_lt_one,0,rfl⟩ ?_
  rintro _ ⟨y,hy,x,rfl⟩
  have ht := hecke_le hn hs.le hall hy x
  rw [h.joint n hn y hy x,norm_mul,Complex.norm_conj] at ht
  rwa [le_div_iff₀ hg',mul_comm]

#print axioms CuspEigen.polynomial


namespace FirstBound

def C : ℝ := 16 * (‖waveK 0 (1/2/2)‖ * (Nat.factorial 4:ℝ))

def major (k : ℤ) : ℝ := C / (k:ℝ)^2

lemma major_sum : Summable major := by
  have hs := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 2)).mul_left C
  simp only [Real.rpow_two,mul_one_div] at hs
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [major] using hs

variable {A : ℂ} {t y : ℝ}

lemma positive (h : CuspEigen W g)
    (hA : ∀ v : ℝ, 0 < v → W.coeff 1 v = A * (√v:ℂ) * waveK t v)
    (hy : 1/2 ≤ y) (hn : 0 < n) :
    ‖W.coeff n y‖ ≤ ‖A‖ * major n := by
  have hy' : 0 < y := by linarith
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hny : 1/2 ≤ (n:ℝ)*y := hy.trans (le_mul_of_one_le_left hy'.le hn')
  have hb := Axis.wave_power t (by norm_num) hny 4
  have hh : √y ≤ 2*y := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hsq : √y ≤ 16*y^4 := by
    have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hy 3
    nlinarith [mul_le_mul_of_nonneg_right hc hy'.le]
  rw [Axis.coeffs h.joint hA hy' hn,norm_mul,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),major,Int.cast_natCast,
    ← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖A‖ * (n:ℝ)^2 * (16*y^4) * ‖waveK t (n*y)‖ * n^2 := by
      gcongr; exact h.polynomial hn
    _ = ‖A‖ * (16 * (‖waveK t (n*y)‖ * ((n:ℝ)*y)^4)) := by ring
    _ ≤ _ := by unfold C; gcongr



lemma global (h : CuspEigen W g)
    (hA : ∀ v : ℝ, 0 < v → W.coeff 1 v = A * (√v:ℂ) * waveK t v)
    (hy : 0 < y) (x : ℝ) :
    ‖W (y,x)‖ ≤ ‖A‖ * ∑' k, major k := by
  obtain ⟨Y,hY,X,hx⟩ := W.reduce hy x
  have hy' : 0 < Y := by linarith
  obtain ⟨odd,hp⟩ := Axis.parity_cases h
  obtain ⟨v,hw,hu,_⟩ := h.representative
  have hh (n : ℕ) : ‖W.coeff n Y‖ ≤ ‖A‖ * major n := by
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [(levelCusp_iff_zero hw).mp hu Y hy',major]
    exact positive h hA hY hn
  have hb (k : ℤ) : ‖_root_.fourierCoeff (W.circle hy') k‖ ≤ ‖A‖ * major k := by
    rcases k with n|n
    · rw [Int.ofNat_eq_natCast,W.circle_coeff,Complex.norm_conj]
      exact hh n
    · change ‖_root_.fourierCoeff (W.circle hy') (-↑(n+1:ℕ))‖ ≤ ‖A‖ * major (-↑(n+1:ℕ))
      rw [hp.coeff hy',norm_mul,Complex.norm_conj,show ‖Axis.sign odd‖ = 1 by
        cases odd <;> simp [Axis.sign],one_mul]
      simpa only [major,Int.cast_neg,neg_sq] using hh (n+1)
  have hs := Summable.of_norm_bounded (major_sum.mul_left ‖A‖) hb
  have he := has_pointwise_sum_fourier_series_of_summable hs (X : AddCircle (1:ℝ))
  rw [hx,← W.circle_coe hy',← he.tsum_eq,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm he.summable.norm).trans
    (he.summable.norm.tsum_le_tsum ?_ (major_sum.mul_left ‖A‖))
  intro k
  rw [norm_smul,fourier_coe_apply,Complex.norm_exp]
  simpa using hb k

def constant : ℝ :=
  (measureUnivNNReal quotientArea : ℝ) ^ ((2:ENNReal).toReal)⁻¹ * ∑' k, major k

theorem norm_bound {v : levelCusp} {a : ℕ → ℂ} (d : GeometricMode v t a) (hv : v ≠ 0) :
    ‖v‖ ≤ constant * ‖d.first‖ := by
  let h := (d.toEigen hv).eigen hv
  have hc (y) (hy : 0 < y) x : ‖d.W (y,x)‖ ≤ ‖d.first‖ * ∑' k, major k := by
    rw [← Complex.norm_conj d.first]
    exact global h d.coeff hy x
  have hn := (norm_nonneg _).trans (hc 1 zero_lt_one 0)
  have he : ∀ᵐ z ∂quotientArea, ‖v.val z‖ ≤ ‖d.first‖ * ∑' k, major k := by
    filter_upwards [d.rep,surface_height] with z hz hy
    rw [hz]; exact hc _ hy _
  exact (Lp.norm_le_of_ae_bound hn he).trans_eq (by unfold constant; ring)

#print axioms norm_bound

end FirstBound

end Maass.Kuz
