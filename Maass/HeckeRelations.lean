import Maass.HeckeModes

/-!
# Hecke relations from one nonvanishing Fourier coefficient

The calculation uses triangular sums on the upper half-plane and
works before constructing the operators on the Hilbert space.
-/
noncomputable section
set_option autoImplicit false
open Real
open scoped ComplexConjugate
namespace Maass.Kuz

variable {W : Wave} {g : ℕ → ℂ} {m n a d : ℕ}

lemma mode_normalization (ha : 0 < a) (hd : 0 < d) (hm : 0 < m) (hn : a * d = n)
    (h : a ∣ m) :
    (↑(√m):ℂ) * (↑(√n):ℂ)⁻¹ * d = ↑(√(d*(m/a):ℕ)) := by
  have h1 : 0 < n := hn ▸ Nat.mul_pos ha hd
  have h2 : (↑(m/a:ℕ):ℝ)*a = m := by exact_mod_cast Nat.div_mul_cancel h
  have h3 : (a:ℝ)*d = n := by exact_mod_cast hn
  have he : √m * (√n)⁻¹ * d = √(d*(m/a):ℕ) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,inv_pow,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Nat.cast_mul]
    rw [← h3,← h2]
    field_simp
  exact_mod_cast he

lemma mode_height (hd : 0 < d) (h : a ∣ m) (y : ℝ) :
    (↑(d*(m/a):ℕ):ℝ)*(a*y/d) = m*y := by
  have h2 : (↑(m/a:ℕ):ℝ)*a = m := by exact_mod_cast Nat.div_mul_cancel h
  rw [Nat.cast_mul,← h2]
  field_simp



def JointHecke (W : Wave) (g : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → HeckeEigen W n (conj (g n))

lemma JointHecke.coeff (he : JointHecke W g) (hn : 0 < n) {y : ℝ} (hy : 0 < y) :
    (↑(√n):ℂ) * W.coeff n y = g n * W.coeff 1 (n*y) := by
  rw [HeckeEigen.mode W hn (he n hn) hy,starRingEnd_self_apply]

lemma JointHecke.mode_product (he : JointHecke W g) (hn : 0 < n) (hm : 0 < m)
    {y : ℝ} (hy : 0 < y) :
    g n * g m * W.coeff 1 (m*y) = (∑ q ∈ n.divisorsAntidiagonal,
      if q.1 ∣ m then g (q.2*(m/q.1)) else 0) * W.coeff 1 (m*y) := by
  have h0 : heckeValue W n y = fun x => conj (g n)*W (y,x) := funext (he n hn y hy)
  have hs := hecke_modes W n m hy
  rw [h0,fourierCoeff_mul,W.fourierCoeff,starRingEnd_self_apply] at hs
  rw [mul_assoc,← he.coeff hm hy,mul_left_comm,hs,← mul_assoc,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨ha,hd⟩ := triangle_pos hq
  split
  next h =>
    have hk : 0 < q.2*(m/q.1) := Nat.mul_pos hd
      (Nat.div_pos (Nat.le_of_dvd hm h) ha)
    rw [← mul_assoc,mode_normalization ha hd hm (Nat.mem_divisorsAntidiagonal.mp hq).1 h,
      he.coeff hk (by positivity),mode_height hd h]
  next => rw [mul_zero,zero_mul]


/-- A coefficient sequence with the level-one Hecke product law. -/
def HeckeLaw (g : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m : ℕ, 0 < m → g n * g m =
    ∑ q ∈ n.divisorsAntidiagonal, if q.1 ∣ m then g (q.2*(m/q.1)) else 0

theorem JointHecke.law (he : JointHecke W g) {v : ℝ} (hv : 0 < v)
    (hc : W.coeff 1 v ≠ 0) : HeckeLaw g := by
  intro n hn m hm
  have h := he.mode_product hn hm (y:=v/m) (by positivity)
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at h
  exact mul_right_cancel₀ hc h

theorem HeckeLaw.coprime (he : HeckeLaw g) (hn : 0 < n) (hm : 0 < m)
    (h : n.Coprime m) : g n * g m = g (n*m) := by
  rw [he n hn m hm,Finset.sum_eq_single_of_mem (1,n)
    (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hn.ne'⟩)]
  · simp
  · rintro ⟨a,d⟩ had hne
    apply if_neg
    intro ha
    have hd : a*d = n := (Nat.mem_divisorsAntidiagonal.mp had).1
    have ha' := (h.of_dvd_left (show a ∣ n from ⟨d,hd.symm⟩)).eq_one_of_dvd ha
    subst a
    exact hne (by simpa using hd)

lemma prime_pairs {p : ℕ} (hp : p.Prime) :
    p.divisorsAntidiagonal = {(1,p),(p,1)} := by
  ext ⟨a,d⟩
  simp only [Nat.mem_divisorsAntidiagonal,Finset.mem_insert,Finset.mem_singleton,
    Prod.mk.injEq,hp.ne_zero,ne_eq,not_false_eq_true,and_true]
  constructor
  · intro h
    rcases (Nat.dvd_prime hp).mp (show a ∣ p from ⟨d,h.symm⟩) with ha|ha
    · exact Or.inl ⟨ha,by simpa [ha] using h⟩
    · exact Or.inr ⟨ha,mul_left_cancel₀ hp.ne_zero (by simpa [ha] using h)⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp


theorem HeckeLaw.prime (he : HeckeLaw g) {p : ℕ} (hp : p.Prime) (hm : 0 < m) :
    g p * g m = g (p*m) + if p ∣ m then g (m/p) else 0 := by
  have hn : (1,p) ∉ ({(p,1)} : Finset (ℕ × ℕ)) := by simp [hp.ne_one.symm]
  rw [he p hp.pos m hm,prime_pairs hp,Finset.sum_insert hn,Finset.sum_singleton]
  simp

theorem HeckeLaw.recurrence (he : HeckeLaw g) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    g p * g (p^(k+1)) = g (p^(k+2)) + g (p^k) := by
  have h : p ∣ p^(k+1) := dvd_pow_self p (by omega)
  rw [he.prime hp (pow_pos hp.pos _),if_pos h,← pow_succ',pow_succ p k,Nat.mul_div_cancel _ hp.pos]

#print axioms JointHecke.law
#print axioms HeckeLaw.recurrence


/-- Bounding the wave uniformly bounds each Fourier coefficient. -/
lemma mode_bound {B : ℝ} (h : ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖W (y,x)‖ ≤ B)
    (m : ℕ) {y : ℝ} (hy : 0 < y) : ‖W.coeff m y‖ ≤ B := by
  rw [← W.fourierCoeff,fourierCoeff]
  have hh (x : ℝ) (_ : x ∈ Set.uIoc 0 1) : ‖e (m*x) * conj (W (y,x))‖ ≤ B := by
    rw [norm_mul,Complex.norm_conj,show ‖e (m*x)‖ = 1 by simp [e,Complex.norm_exp],one_mul]
    exact h y hy x
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hh

theorem JointHecke.bound (he : JointHecke W g) {v B : ℝ} (hv : 0 < v)
    (hc : W.coeff 1 v ≠ 0) (h : ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖W (y,x)‖ ≤ B)
    (hn : 0 < n) : ‖g n‖ ≤ (B / ‖W.coeff 1 v‖) * √n := by
  have hp : 0 < v/n := by positivity
  have hi := congrArg norm (he.coeff hn hp)
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)] at hi
  rw [div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr hc),← hi,mul_comm B]
  exact mul_le_mul_of_nonneg_left (mode_bound h n hp) (sqrt_nonneg _)

#print axioms JointHecke.bound

end Maass.Kuz
