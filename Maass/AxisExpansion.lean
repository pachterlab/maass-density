import Maass.AxisSeries

/-!
# Reconstructing the eigenfunction from its first Fourier mode

The positive and negative frequencies are paired using the reflection
eigenvalue. The zero mode vanishes by membership in the cusp space.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology MeasureTheory Maass.MellinK
open scoped ComplexConjugate
namespace Maass.Kuz
namespace Axis

variable {g : ℕ → ℂ} {t y : ℝ} {W : Wave} {A : ℂ}

lemma parity_cases (h : CuspEigen W g) : ∃ odd : Bool, W.parity (sign odd) := by
  obtain ⟨ε,hp⟩ := h.reflection
  have he : ε^2 = 1 := by
    by_contra h0
    have hz (y : ℝ) (hy : 0 < y) (x : ℝ) : W (y,x) = 0 := by
      have hh := hp y hy (-x)
      rw [neg_neg,hp y hy,← mul_assoc,← sq] at hh
      exact (mul_eq_zero.mp (show (ε^2-1)*W (y,x) = 0 by
        rw [sub_mul,one_mul,← hh,sub_self])).resolve_left (sub_ne_zero.mpr h0)
    obtain ⟨v,hv,hn⟩ := h.first
    exact hn (by simp [Wave.coeff,hz _ hv])
  rcases sq_eq_one_iff.mp he with h1|h1
  · exact ⟨false,by simpa [sign,h1] using hp⟩
  · exact ⟨true,by simpa [sign,h1] using hp⟩

lemma coeffs (hj : JointHecke W g)
    (hA : ∀ v : ℝ, 0 < v → W.coeff 1 v = A * (√v:ℂ) * waveK t v)
    (hy : 0 < y) {n : ℕ} (hn : 0 < n) :
    W.coeff n y = A * g n * (√y:ℂ) * waveK t (n*y) := by
  simpa only [starRingEnd_self_apply] using
    HeckeEigen.bessel W hn (hj n hn) hA hy

lemma coeff_sum (h : CuspEigen W g) (odd : Bool) (hp : W.parity (sign odd))
    (hA : ∀ v : ℝ, 0 < v → W.coeff 1 v = A * (√v:ℂ) * waveK t v)
    (hy : 0 < y) : Summable (_root_.fourierCoeff (W.circle hy)) := by
  have hg : PrimeLog.Right g := fun z hz => (h.half_plane z hz).1
  have hm : Summable (fun n : ℕ => W.coeff n y) := by
    apply (summable_nat_add_iff 1).mp
    refine ((summable hg false t hy 0).mul_left (A * (√y:ℂ) /4)).congr fun i => ?_
    rw [coeffs h.joint hA hy (by omega : 0 < i+1)]
    simp [component,mode_shape,trig]
    ring
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨hm.star.congr fun n => (W.circle_coeff hy n).symm,
      (hm.star.mul_left (sign odd)).congr fun n => (hp.coeff hy n).symm⟩

lemma pairs {f : ℤ → ℂ} (hf : Summable f) (h0 : f 0 = 0) :
    ∑' n, f n = ∑' i : ℕ, (f ↑(i+1:ℕ) + f (-↑(i+1:ℕ))) := by
  obtain ⟨hp,hm⟩ := summable_int_iff_summable_nat_and_neg_add_zero.mp hf
  rw [tsum_of_nat_of_neg_add_one hp hm,hp.tsum_eq_zero_add,Nat.cast_zero,h0,zero_add,
    ← ((summable_nat_add_iff 1).mpr hp).tsum_add hm]
  simp




lemma sinc_id (x : ℝ) : (x:ℂ) * ↑(sinc x) = Complex.sin x := by
  rw [← Complex.ofReal_mul,← Complex.ofReal_sin]
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinc,if_neg hx,mul_div_cancel₀ _ hx]

lemma phase (odd : Bool) (x : ℝ) :
    Complex.exp (-(x:ℂ)*Complex.I) + sign odd * Complex.exp (x*Complex.I) =
      2 * (if odd then -Complex.I*(x:ℂ) else 1) * ↑(trig odd x) := by
  cases odd
  · simp [sign,trig,Complex.cos]
    ring
  · simp only [sign,trig,if_true]
    rw [mul_assoc,mul_assoc,sinc_id,Complex.sin]
    linear_combination (norm := ring_nf)
      (Complex.exp (-(x:ℂ)*Complex.I) - Complex.exp (x*Complex.I)) * Complex.I_sq

def scale (odd : Bool) (y x : ℝ) : ℂ :=
  if odd then -2*π*Complex.I*x/y else 1

lemma pair_mode (odd : Bool) (hp : W.parity (sign odd)) (hj : JointHecke W g)
    (hA : ∀ v : ℝ, 0 < v → W.coeff 1 v = A * (√v:ℂ) * waveK t v)
    (hy : 0 < y) (x : ℝ) (i : ℕ) :
    let B := fun k : ℤ => _root_.fourierCoeff (W.circle hy) k •
      (fourier k) (x : AddCircle (1:ℝ))
    conj (B ↑(i+1:ℕ) + B (-↑(i+1:ℕ))) =
      A * (√y:ℂ) / 2 * scale odd y x * component odd g t i (y,x) := by
  let n := i+1
  let θ := 2*π*(n:ℝ)*x
  have hp₁ : conj (fourier (n:ℤ) (x : AddCircle (1:ℝ))) =
      Complex.exp (-(θ:ℂ)*Complex.I) := by
    rw [fourier_coe_apply,← Complex.exp_conj]
    unfold θ; simp [map_ofNat]; ring_nf
  have hp₂ : conj (fourier (-(n:ℤ)) (x : AddCircle (1:ℝ))) =
      Complex.exp (θ*Complex.I) := by
    rw [fourier_coe_apply,← Complex.exp_conj]
    unfold θ; simp [map_ofNat]; ring_nf
  have hs : conj (sign odd) = sign odd := by cases odd <;> simp [sign]
  dsimp only
  simp only [smul_eq_mul,map_add,map_mul,W.circle_coeff,hp.coeff,hs,starRingEnd_self_apply]
  rw [hp₁,hp₂]
  rw [mul_comm (sign odd),mul_assoc,← mul_add,phase,coeffs hj hA hy (by omega : 0 < i+1)]
  unfold component
  rw [mode_shape]
  have hy' : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  unfold θ n
  cases odd <;> simp [scale] <;> field_simp <;> ring



theorem reconstruct (h : CuspEigen W g) (odd : Bool) (hp : W.parity (sign odd))
    (hA : ∀ v : ℝ, 0 < v → W.coeff 1 v = A * (√v:ℂ) * waveK t v)
    (hy : 0 < y) (x : ℝ) :
    conj (W (y,x)) = A * (√y:ℂ) /2 * scale odd y x * sum odd g t (y,x) := by
  let B := fun k : ℤ => _root_.fourierCoeff (W.circle hy) k •
    (fourier k) (x : AddCircle (1:ℝ))
  have hb : HasSum B (W (y,x)) := by
    rw [← W.circle_coe hy]
    exact has_pointwise_sum_fourier_series_of_summable (coeff_sum h odd hp hA hy) _
  obtain ⟨v,hv,hc,_⟩ := h.representative
  have hz : B 0 = 0 := by
    have hh := W.circle_coeff hy 0
    rw [Nat.cast_zero,(levelCusp_iff_zero hv).mp hc y hy,map_zero] at hh
    simp [B,hh]
  rw [← hb.tsum_eq,pairs hb.summable hz, Complex.conj_tsum, sum,← tsum_mul_left]
  exact tsum_congr (pair_mode odd hp h.joint hA hy x)

#print axioms reconstruct

end Axis

end Maass.Kuz
