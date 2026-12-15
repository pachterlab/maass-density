import Maass.Plancherel

/-!
# Fourier coefficients of triangular Hecke sums

For a continuous periodic function we average over the upper-right
entries of a triangular representative. Integrating over the resulting
adjacent intervals computes all nonnegative Fourier modes, including zero.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real
open scoped ComplexConjugate
namespace Maass.Kuz

lemma Wave.periodic (W : Wave) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x => W (y,x)) 1 := by
  have h (x : ℝ) : W (y,fold x) = W (y,x) := by
    simpa [chart,mat,frac] using W.invariant (.inl ()) (y,x) hy
  intro x
  change W (y,x+1) = W (y,x)
  rw [← h (x+1),← h x,show fold (x+1) = fold x by
    simp only [fold,Int.ceil_add_one]; push_cast; ring]

lemma Wave.horizontal (W : Wave) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x => W (y,x)) :=
  W.cont.comp_continuous (by fun_prop : Continuous fun x : ℝ => (y,x))
    (fun _ => ⟨hy,mem_univ _⟩)

def heckeRow (f : ℝ → ℂ) (d : ℕ) (x : ℝ) : ℂ :=
  ∑ b ∈ Finset.range d, f ((x+b)/d)

def fourierCoeff (f : ℝ → ℂ) (m : ℕ) : ℂ :=
  ∫ x in (0:ℝ)..1, e (m*x) * conj (f x)

lemma Wave.fourierCoeff (W : Wave) (m : ℕ) (y : ℝ) :
    Maass.Kuz.fourierCoeff (fun x => W (y,x)) m = W.coeff m y :=
  intervalIntegral.integral_of_le zero_le_one

variable {f : ℝ → ℂ} {d a m : ℕ}

lemma heckeRow_cont (hf : Continuous f) (d : ℕ) : Continuous (heckeRow f d) := by
  unfold heckeRow
  fun_prop

lemma heckeRow_periodic (hp : Function.Periodic f 1) (hd : 0 < d) :
    Function.Periodic (heckeRow f d) 1 := by
  intro x
  have h : ∀ b : ℕ, f ((x+1+b)/d) = f ((x+↑(b+1:ℕ))/d) := by
    intro b
    push_cast
    ring_nf
  unfold heckeRow
  simp_rw [h]
  have ht := Finset.sum_range_succ' (fun b : ℕ => f ((x+b)/d)) d
  rw [Finset.sum_range_succ] at ht
  have h1 : (x+d)/(d:ℝ) = x/d+1 := by field_simp
  simp only [h1,hp _,Nat.cast_zero,add_zero] at ht
  exact (add_right_cancel ht).symm



lemma fourier_integrand_cont (hf : Continuous f) (m : ℕ) :
    Continuous (fun x => e (m*x) * conj (f x)) := by
  unfold e
  fun_prop

lemma fourier_integrand_periodic (hp : Function.Periodic f 1) (m : ℕ) :
    Function.Periodic (fun x => e (m*x) * conj (f x)) 1 := by
  intro x
  have h : e (↑m : ℝ) = 1 := by exact_mod_cast e_int m
  simp only [hp x,mul_add,mul_one,e_add,h,mul_one]

lemma heckeRow_fourier (hf : Continuous f) (hd : 0 < d) (m : ℕ) :
    fourierCoeff (heckeRow f d) m = (d:ℂ) * fourierCoeff f (d*m) := by
  let g := fun x : ℝ => e (↑(d*m:ℕ)*x) * conj (f x)
  have hg : Continuous g := fourier_integrand_cont hf _
  have hn : (d:ℝ) ≠ 0 := by positivity
  have he (b : ℕ) (x : ℝ) :
      e (m*x) * conj (f ((x+b)/d)) = g (b/(d:ℝ)+x/d) := by
    have h1 : (↑(d*m:ℕ):ℝ)*(b/(d:ℝ)+x/d) = m*x + ↑((m:ℤ)*b) := by
      push_cast
      field_simp
      ring
    unfold g
    rw [h1,e_add,e_int,mul_one,← add_div,add_comm (b:ℝ)]
  simp only [fourierCoeff,heckeRow,map_sum,Finset.mul_sum,he]
  rw [intervalIntegral.integral_finset_sum]
  · have ha := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
      (a := fun k : ℕ => k/(d:ℝ)) (n:=d) (fun _ _ => hg.intervalIntegrable ..)
    simp only [Nat.cast_zero,zero_div,div_self hn,Nat.cast_add,Nat.cast_one,add_div] at ha
    simp only [intervalIntegral.integral_comp_add_div g hn,zero_div,add_zero,
      ← Finset.smul_sum,ha]
    rfl
  · exact fun b _ => (show Continuous (fun x : ℝ => g (b/(d:ℝ)+x/d)) by fun_prop).intervalIntegrable ..


lemma periodic_stretch (hf : Continuous f) (hp : Function.Periodic f 1) (ha : 0 < a) :
    (∫ x in (0:ℝ)..1, f (a*x)) = ∫ x in (0:ℝ)..1, f x := by
  have hn : (a:ℝ) ≠ 0 := by positivity
  have ht := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun k : ℕ => (k:ℝ)) (n:=a) (fun _ _ => hf.intervalIntegrable ..)
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] at ht
  rw [intervalIntegral.integral_comp_mul_left f hn,mul_zero,mul_one,← ht]
  have h (k : ℕ) : (∫ x in (k:ℝ)..k+1, f x) = ∫ x in (0:ℝ)..1, f x := by
    simpa using hp.intervalIntegral_add_eq k 0
  simp only [h,Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hn]

lemma phase_nontrivial (ha : 0 < a) (hn : ¬ a ∣ m) : e (m/(a:ℝ)) ≠ 1 := by
  intro h
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  rw [mul_comm] at hk
  have hk' : (m:ℝ)/(a:ℝ) = (k:ℝ) := by
    have hv : (↑(m/(a:ℝ)):ℂ) = (k:ℂ) := mul_right_cancel₀ (by
      exact mul_ne_zero (by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity)) Complex.I_ne_zero) hk
    exact_mod_cast hv
  have hm : (m:ℤ) = k*(a:ℤ) := by exact_mod_cast (div_eq_iff (by positivity)).mp hk'
  exact hn (by exact_mod_cast (show (a:ℤ) ∣ (m:ℤ) from ⟨k,hm.trans (mul_comm _ _)⟩))


lemma fourierCoeff_stretch (hf : Continuous f) (hp : Function.Periodic f 1) (ha : 0 < a)
    (m : ℕ) : fourierCoeff (fun x => f (a*x)) m =
      if a ∣ m then fourierCoeff f (m/a) else 0 := by
  split
  next h =>
    obtain ⟨k,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ ha,fourierCoeff,fourierCoeff,
      ← periodic_stretch (fourier_integrand_cont hf k) (fourier_integrand_periodic hp k) ha]
    simp only [Nat.cast_mul,mul_assoc,mul_left_comm (k:ℝ) (a:ℝ)]
  next h =>
    let g := fun x : ℝ => e (m*x) * conj (f (a*x))
    have ht (x : ℝ) : g (x+1/a) = e (m/(a:ℝ))*g x := by
      have he : (a:ℝ)*(x+1/a) = a*x + 1 := by field_simp
      simp only [g,he,hp _,mul_add,mul_one_div,e_add,mul_left_comm,mul_assoc]
    have hg : Function.Periodic g 1 := by
      apply fourier_integrand_periodic
      intro x
      have hz := hp.nat_mul a ((a:ℝ)*x)
      simpa [mul_add] using hz
    let I := ∫ x in (0:ℝ)..1, g x
    have he : e (m/(a:ℝ))*I = I := by
      have h1 := intervalIntegral.integral_comp_add_right (a:=0) (b:=1) g (1/a)
      simp_rw [ht] at h1
      erw [intervalIntegral.integral_const_mul,zero_add,add_comm (1:ℝ) (1/a),
        hg.intervalIntegral_add_eq _ 0,zero_add] at h1
      exact h1
    exact (mul_eq_zero.mp (show (e (m/(a:ℝ))-1)*I = 0 by
      rw [sub_mul,he,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr (phase_nontrivial ha h))

theorem heckeRow_mode (hf : Continuous f) (hp : Function.Periodic f 1)
    (hd : 0 < d) (ha : 0 < a) (m : ℕ) :
    fourierCoeff (fun x => heckeRow f d (a*x)) m =
      if a ∣ m then (d:ℂ) * fourierCoeff f (d*(m/a)) else 0 := by
  rw [fourierCoeff_stretch (heckeRow_cont hf d) (heckeRow_periodic hp hd) ha,
    heckeRow_fourier hf hd]

#print axioms heckeRow_mode

end Maass.Kuz
