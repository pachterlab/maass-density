import Maass.HeckeRows

/-!
# Normalized Hecke sums and the first coefficient

The calculation takes place on continuous periodic representatives.
It does not assume smoothness, absolute convergence of a Fourier series,
or the existence of a spectral decomposition.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real
open scoped ComplexConjugate
namespace Maass.Kuz

def triangle (W : Wave) (y : ℝ) (q : ℕ × ℕ) (x : ℝ) : ℂ :=
  heckeRow (fun z => W (q.1*y/q.2,z)) q.2 (q.1*x)

def heckeValue (W : Wave) (n : ℕ) (y x : ℝ) : ℂ :=
  (↑(√n):ℂ)⁻¹ * ∑ q ∈ n.divisorsAntidiagonal, triangle W y q x

lemma fourierCoeff_mul (f : ℝ → ℂ) (m : ℕ) (c : ℂ) :
    fourierCoeff (fun x => c*f x) m = conj c * fourierCoeff f m := by
  simp only [fourierCoeff,map_mul,mul_left_comm (e _ : ℂ) (conj c)]
  erw [intervalIntegral.integral_const_mul]
  rfl

lemma fourierCoeff_sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) (m : ℕ) :
    fourierCoeff (fun x => ∑ i ∈ s, f i x) m = ∑ i ∈ s, fourierCoeff (f i) m := by
  simp only [fourierCoeff,map_sum,Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum]
  exact fun i hi => (fourier_integrand_cont (hf i hi) m).intervalIntegrable ..

variable (W : Wave) {n : ℕ} {y : ℝ}

lemma triangle_pos {q : ℕ × ℕ} (hq : q ∈ n.divisorsAntidiagonal) :
    0 < q.1 ∧ 0 < q.2 := by
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hq
  have h0 : q.1 * q.2 ≠ 0 := he.symm ▸ hn
  exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul h0),Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)⟩

theorem hecke_modes (n m : ℕ) (hy : 0 < y) :
    fourierCoeff (heckeValue W n y) m = (↑(√n):ℂ)⁻¹ *
      ∑ q ∈ n.divisorsAntidiagonal, if q.1 ∣ m then
        (q.2:ℂ) * W.coeff (q.2*(m/q.1)) (q.1*y/q.2) else 0 := by
  unfold heckeValue
  rw [fourierCoeff_mul,
    map_inv₀,Complex.conj_ofReal,fourierCoeff_sum n.divisorsAntidiagonal (f:=triangle W y)]
  · congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨ha,hd⟩ := triangle_pos hq
    have hp : 0 < q.1*y/q.2 := by positivity
    unfold triangle
    rw [heckeRow_mode (W.horizontal hp) (W.periodic hp) hd ha,W.fourierCoeff]
  · intro q hq
    obtain ⟨ha,hd⟩ := triangle_pos hq
    have hp : 0 < q.1*y/q.2 := by positivity
    exact (heckeRow_cont (W.horizontal hp) q.2).comp (continuous_const.mul continuous_id)



theorem hecke_zero (hz : ∀ v : ℝ, 0 < v → W.coeff 0 v = 0) (n : ℕ) (hy : 0 < y) :
    fourierCoeff (heckeValue W n y) 0 = 0 := by
  rw [hecke_modes W n 0 hy,Finset.sum_eq_zero,mul_zero]
  intro q hq
  obtain ⟨ha,hd⟩ := triangle_pos hq
  have hp : 0 < q.1*y/q.2 := by positivity
  simp [hz _ hp]

theorem hecke_first (hn : 0 < n) (hy : 0 < y) :
    fourierCoeff (heckeValue W n y) 1 = (↑(√n):ℂ) * W.coeff n (y/n) := by
  rw [hecke_modes W n 1 hy,Finset.sum_eq_single_of_mem (1,n)
    (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hn.ne'⟩)]
  · simp only [one_dvd,ite_true,Nat.div_one,mul_one,Nat.cast_one,one_mul]
    have h : (↑(√n):ℂ)^2 = (n:ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
    have h0 : (↑(√n):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have h1 : (↑(√n):ℂ)⁻¹ * (n:ℂ) = (↑(√n):ℂ) := by
      field_simp
      exact h.symm
    rw [← mul_assoc,h1]
  · rintro ⟨a,d⟩ had hne
    apply if_neg
    intro h
    have ha : a = 1 := Nat.eq_one_of_dvd_one h
    subst a
    have hd := (Nat.mem_divisorsAntidiagonal.mp had).1
    exact hne (by simpa using hd)

#print axioms hecke_modes
#print axioms hecke_first


def HeckeEigen (W : Wave) (n : ℕ) (ev : ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → ∀ x : ℝ, heckeValue W n y x = ev * W (y,x)

theorem HeckeEigen.mode {ev : ℂ} (hn : 0 < n) (h : HeckeEigen W n ev) (hy : 0 < y) :
    (↑(√n):ℂ) * W.coeff n y = conj ev * W.coeff 1 (n*y) := by
  have hp : 0 < n*y := by positivity
  have he := hecke_first W hn hp
  have heq : heckeValue W n (n*y) = fun x => ev * W (n*y,x) := funext (h _ hp)
  rw [mul_div_cancel_left₀ y (by positivity : (n:ℝ) ≠ 0),heq,fourierCoeff_mul,W.fourierCoeff] at he
  exact he.symm

theorem HeckeEigen.bessel {ev A : ℂ} {t : ℝ} (hn : 0 < n) (h : HeckeEigen W n ev)
    (h1 : ∀ v : ℝ, 0 < v → W.coeff 1 v = A * (√v:ℂ) * waveK t v) (hy : 0 < y) :
    W.coeff n y = A * conj ev * (√y:ℂ) * waveK t (n*y) := by
  apply mul_left_cancel₀ (show (↑(√n):ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (by positivity))
  rw [HeckeEigen.mode W hn h hy,h1 _ (by positivity),Real.sqrt_mul (by positivity),
    Complex.ofReal_mul]
  ring

#print axioms HeckeEigen.bessel

end Maass.Kuz
