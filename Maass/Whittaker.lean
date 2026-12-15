import Maass.Orbital
import Maass.MellinK

/-!
# Whittaker integrals and the continuous spectrum at a prime power

The variable y is the height before rescaling the strip. The square root
in the standard Fourier expansion cancels the normalization of P_n.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
namespace Maass.Kuz
open Maass.Density

def waveK (t y : ℝ) := Maass.MellinK.besselK (t*Complex.I) (2*π*y)

def hat (F : ℝ → ℂ) (t : ℝ) :=
  ∫ y in Set.Ioi (0:ℝ), F y * (√y:ℂ) * waveK t y / (y:ℂ)^2

def modeIntegral (F : ℝ → ℂ) (n : ℕ) (t : ℝ) :=
  (∫ y in Set.Ioi (0:ℝ), F (n*y) * (√y:ℂ) * waveK t (n*y) / (y:ℂ)^2) / (√(n:ℝ):ℂ)

lemma modeIntegral_eq (F : ℝ → ℂ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    modeIntegral F n t = hat F t := by
  let g := fun y : ℝ => F y * (√y:ℂ) * waveK t y / (y:ℂ)^2
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : (√(n:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h (y : ℝ) : F (n*y) * (√y:ℂ) * waveK t (n*y) / (y:ℂ)^2 =
      ((√(n:ℝ):ℂ) * n) * g (n*y) := by
    have he : (√(n:ℝ):ℂ)^2 = n := by norm_cast; exact Real.sq_sqrt hn'.le
    dsimp only [g]
    rw [sqrt_mul hn'.le,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
    have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [mul_pow,← div_div,div_eq_mul_inv]
    ring_nf
    simp only [he]
    field_simp
  unfold modeIntegral
  simp_rw [h]
  erw [integral_const_mul,integral_comp_mul_left_Ioi g 0 hn',mul_zero,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  change _ = ∫ y in Set.Ioi (0:ℝ), g y
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- The positive divisors of p^j are p^k for 0 ≤ k ≤ j. -/
def divisorWave (p j : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (j+1), Complex.exp (↑(((2:ℝ)*k-j)*t*log p) * Complex.I)

lemma divisorWave_eq (p j : ℕ) (t : ℝ) : divisorWave p j t = divisorCos p j t := by
  let f := fun k : ℕ => Complex.exp (↑(((2:ℝ)*k-j)*t*log p) * Complex.I)
  have hr := sum_range_reflect f (j+1)
  change (∑ k ∈ range (j+1), f k) = _
  rw [← add_self_div_two (∑ k ∈ range (j+1), f k)]
  conv_lhs => lhs; rhs; rw [← hr]
  rw [← sum_add_distrib,sum_div,divisorCos,Complex.ofReal_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ j := by simpa using hk
  dsimp only [f]
  rw [Nat.add_sub_cancel,Nat.cast_sub hk',Complex.ofReal_cos,Complex.cos]
  congr 3
  push_cast
  ring

lemma divisorWave_one (p : ℕ) (t : ℝ) : divisorWave p 0 t = 1 := by
  simp [divisorWave]

#print axioms modeIntegral_eq
#print axioms divisorWave_eq

open scoped InnerProductSpace

abbrev Line := Lp ℂ 2 (volume : Measure ℝ)
abbrev Space (H : Type) := WithLp 2 (H × Line)

def eig (s : Spectrum) (u n : ℕ) := if n = 1 then (1:ℂ) else s.hecke u n

def density (t : ℝ) : ℝ := cosh (π*t) / (π * ‖riemannZeta (1 + 2 * t * Complex.I)‖^2)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {s : Spectrum} {b : HilbertBasis ℕ ℂ H}

/-- Input from automorphic spectral theory for the incomplete Poincaré
series divided by √n. The two coordinates of P are its cuspidal projection
and its unitary Eisenstein transform. The first coefficient is conjugated
since the first entry of the inner product is conjugate linear. -/
structure Resolution (s : Spectrum) (b : HilbertBasis ℕ ℂ H) where
  P : Test → ℕ → Space H
  amp : ℝ → ℂ
  amp_sq : ∀ᵐ t : ℝ, ‖amp t‖^2 = density t
  unit : ∀ u, s.normSq u = 1
  unfold_one : ∀ G F n, 0 < n → ⟪P G 1,P F n⟫_ℂ = strip G F n
  cuspidal : ∀ F n, 0 < n → ∀ u, ⟪b u,(P F n).ofLp.1⟫_ℂ =
    conj (s.first u) * eig s u n * modeIntegral F n (s.t u)
  continuous_part : ∀ F p, p.Prime → ∀ j, ∀ᵐ t : ℝ,
    (P F (p^j)).ofLp.2 t = amp t * divisorWave p j t * modeIntegral F (p^j) t

/-- Spectral coordinates of a vector at an arbitrary test transform. -/
structure Coordinates (d : Resolution s b) (x : Space H) (p j : ℕ) (f : ℝ → ℂ) : Prop where
  disc : ∀ u, ⟪b u,x.ofLp.1⟫_ℂ = conj (s.first u) * eig s u (p^j) * f (s.t u)
  line : ∀ᵐ t : ℝ, x.ofLp.2 t = d.amp t * divisorWave p j t * f t

lemma Resolution.coords (d : Resolution s b) (F : Test) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    Coordinates d (d.P F (p^j)) p j (hat F) := by
  have hn := pow_pos hp.pos j
  constructor
  · intro u
    rw [d.cuspidal _ _ hn,modeIntegral_eq F hn]
  filter_upwards [d.continuous_part F p hp j] with t ht
  rwa [modeIntegral_eq F hn] at ht

def discTerm (s : Spectrum) (n : ℕ) (g f : ℝ → ℂ) (u : ℕ) :=
  (↑‖s.first u‖:ℂ)^2 * (conj (g (s.t u)) * f (s.t u)) * eig s u n

def lineTerm (p j : ℕ) (g f : ℝ → ℂ) (t : ℝ) :=
  (density t:ℂ) * (conj (g t) * f t) * divisorCos p j t

theorem spectral {d : Resolution s b} {x y : Space H} {g f : ℝ → ℂ} {p j : ℕ}
    (hg : Coordinates d x p 0 g) (hf : Coordinates d y p j f) :
    HasSum (discTerm s (p^j) g f) ⟪x.ofLp.1,y.ofLp.1⟫_ℂ ∧
    ⟪x,y⟫_ℂ = (∑' u, discTerm s (p^j) g f u) + ∫ t, lineTerm p j g f t := by
  have h (u : ℕ) : ⟪x.ofLp.1,b u⟫_ℂ * ⟪b u,y.ofLp.1⟫_ℂ =
      discTerm s (p^j) g f u := by
    rw [← inner_conj_symm,hg.disc,hf.disc,pow_zero,show eig s u 1 = 1 by simp [eig],
      mul_one,map_mul,starRingEnd_self_apply,discTerm,← Complex.conj_mul']
    ring
  have hs := b.hasSum_inner_mul_inner x.ofLp.1 y.ofLp.1
  simp only [h] at hs
  refine ⟨hs,?_⟩
  rw [WithLp.prod_inner_apply,hs.tsum_eq,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hg.line,hf.line,d.amp_sq] with t h1 h2 h3
  rw [RCLike.inner_apply,h1,h2,divisorWave_one,mul_one,map_mul,lineTerm,← h3,
    Complex.ofReal_pow,← Complex.conj_mul',divisorWave_eq]
  ring

/-- The compact-test identity with both parts of the spectrum. -/
theorem preKuznetsov (d : Resolution s b) (G F : Test) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (∑' u, discTerm s (p^j) (hat G) (hat F) u) +
      (∫ t, lineTerm p j (hat G) (hat F) t) =
    (if j = 0 then direct G F else 0) + ∑' m, geomTerm G F (p^j) m := by
  have h := (spectral (d.coords G hp 0) (d.coords F hp j)).2
  rw [pow_zero,d.unfold_one G F _ (pow_pos hp.pos _),(geometric G F _).2] at h
  have he : p^j = 1 ↔ j = 0 := by simp [hp.ne_one]
  simpa only [he] using h.symm

#print axioms preKuznetsov

end Maass.Kuz
