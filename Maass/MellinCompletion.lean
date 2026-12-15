import Maass.ExplicitFormula
import Maass.MellinK

/-!
# From a normalized Fourier expansion to the completed functions

The restriction and inversion hypotheses belong to the eigenforms.
Absolute convergence, nonvanishing and the Euler expansion here concern
the ordinary Dirichlet series. The completed function is its Mellin model.
-/
noncomputable section
set_option autoImplicit false
open Filter Topology MeasureTheory Set Asymptotics
open scoped Real ContDiff
namespace Maass.Density.Explicit
open Maass.MellinK

/-- Nonvanishing and logarithmic derivative of the archimedean product
obtained from the Mellin transform. -/
theorem factor_facts {δ : ℝ} (hd : 0 ≤ δ) (t : ℝ) {s : ℂ} (hs : 0 < s.re) :
    factor δ t s ≠ 0 ∧ DifferentiableAt ℂ (factor δ t) s ∧
      logDeriv (factor δ t) s = gammaPart δ t s := by
  let A := fun z : ℂ => (π:ℂ)^(-(z+δ))
  let B := fun (r : ℝ) (z : ℂ) => Complex.Gamma (argument δ r z)
  have he : factor δ t = (fun z => A z * B (-t) z * B t z) := by
    funext z
    simp [A,B,factor,argument,sub_eq_add_neg]
  have hn : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ha : A s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hn)
  have ha' : HasDerivAt A (A s * Complex.log π * (-1)) s :=
    ((hasDerivAt_id' s).add_const (δ:ℂ)).neg.const_cpow (.inl hn)
  have hb (r : ℝ) : B r s ≠ 0 ∧ DifferentiableAt ℂ (B r) s ∧
      logDeriv (B r) s = Complex.digamma (argument δ r s) * (1/2) := by
    have hp : 0 < (argument δ r s).re := by simp [argument]; linarith
    have hn' : ∀ n : ℕ, argument δ r s ≠ -↑n := by
      intro n h
      rw [h,Complex.neg_re,Complex.natCast_re] at hp
      exact (neg_nonpos.mpr (Nat.cast_nonneg _)).not_gt hp
    have hh := Complex.differentiableAt_Gamma _ hn'
    have hg : HasDerivAt (argument δ r) (1/2) s :=
      (((hasDerivAt_id' s).add_const (δ:ℂ)).add_const (r*Complex.I)).div_const 2
    refine ⟨Complex.Gamma_ne_zero hn',hh.comp s hg.differentiableAt,?_⟩
    exact (logDeriv_comp (g := argument δ r) hh hg.differentiableAt).trans
      (by rw [hg.deriv]; rfl)
  have hal : logDeriv A s = -↑(Real.log π) := by
    rw [logDeriv_apply,ha'.deriv,Complex.ofReal_log Real.pi_pos.le]
    field_simp
  obtain ⟨h1,h1d,h1l⟩ := hb (-t)
  obtain ⟨h2,h2d,h2l⟩ := hb t
  rw [he]
  refine ⟨mul_ne_zero (mul_ne_zero ha h1) h2,(ha'.differentiableAt.mul h1d).mul h2d,?_⟩
  rw [logDeriv_mul (f := fun z => A z * B (-t) z) (g := B t) s (mul_ne_zero ha h1) h2 (ha'.differentiableAt.mul h1d) h2d,
    logDeriv_mul s ha h1 ha'.differentiableAt h1d,hal,h1l,h2l,gammaPart]
  ring

/-- Hypotheses on the normalized restriction or derivative. -/
structure Profile (a : ℕ → ℂ) (t : ℝ) where
  f : ℝ → ℂ
  δ : ℝ
  parity : δ = 0 ∨ δ = 1
  fourier : Expansion f δ t a
  localInt : LocallyIntegrableOn f (Ioi 0)
  infinity : ∀ r : ℝ, f =O[atTop] (fun x : ℝ => x^r)
  inversion : ∃ ε : ℂ, ε ≠ 0 ∧ ∀ y : ℝ, 0 < y → f y⁻¹ = ε * (y * f y)
  abs : ∀ z : ℂ, 1 < z.re → MellinK.Absolute a z
  nonzero : ∀ z : ℂ, 1 < z.re → dirichlet a z ≠ 0

namespace Profile

variable {a : ℕ → ℂ} {t : ℝ}

/-- Inversion transfers the decay at infinity to the origin. -/
lemma origin (p : Profile a t) (r : ℝ) :
    p.f =O[𝓝[>] 0] (fun x : ℝ => x^r) := by
  obtain ⟨ε,_,he⟩ := p.inversion
  obtain ⟨C,hC⟩ := isBigO_iff.mp (p.infinity (-(r+1)))
  refine isBigO_iff.mpr ⟨‖ε‖*C,?_⟩
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually hC,self_mem_nhdsWithin] with y hy h
  have h : 0 < y := h
  have he' := he y⁻¹ (inv_pos.mpr h)
  rw [inv_inv] at he'
  change ‖p.f y⁻¹‖ ≤ C * ‖(y⁻¹ : ℝ)^(-(r+1))‖ at hy
  rw [Real.inv_rpow h.le,Real.rpow_neg h.le,inv_inv,Real.rpow_add h,Real.rpow_one,norm_mul,
    Real.norm_of_nonneg h.le] at hy
  rw [he',norm_mul,norm_mul,Complex.norm_of_nonneg (inv_nonneg.mpr h.le)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr h.le))
    (norm_nonneg ε)).trans_eq
  field_simp

theorem entire (p : Profile a t) : Differentiable ℂ (mellin p.f) :=
  fun z => mellin_differentiableAt_of_isBigO_rpow (a := z.re+1) (b := z.re-1)
    p.localInt (p.infinity _) (by linarith) (p.origin _) (by linarith)

theorem symmetry (p : Profile a t) : Symmetry (mellin p.f) := by
  obtain ⟨ε,hε,h⟩ := p.inversion
  refine ⟨ε⁻¹,inv_ne_zero hε,fun z => ?_⟩
  have he : mellin (fun y => p.f y⁻¹) (-z) =
      mellin (fun y => ε • ((y:ℂ)^(1:ℂ) • p.f y)) (-z) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    simp only [h y hy,Complex.cpow_one,smul_eq_mul]
  rw [mellin_comp_inv,neg_neg,mellin_const_smul,mellin_cpow_smul,smul_eq_mul,
    neg_add_eq_sub] at he
  exact (inv_mul_eq_iff_eq_mul₀ hε).mpr he |>.symm

lemma parity_nn (p : Profile a t) : 0 ≤ p.δ := by
  rcases p.parity with h|h <;> simp [h]

theorem product (p : Profile a t) {z : ℂ} (h : 1 < z.re) :
    mellin p.f z = factor p.δ t z * dirichlet a z :=
  p.fourier.mellin_eq p.parity_nn (one_pos.trans h) (p.abs z h)

lemma right_ne (p : Profile a t) {z : ℂ} (h : 1 < z.re) : mellin p.f z ≠ 0 := by
  rw [p.product h]
  exact mul_ne_zero (factor_facts p.parity_nn t (one_pos.trans h)).1 (p.nonzero z h)

theorem strip (p : Profile a t) (z : ℂ) (hz : mellin p.f z = 0) : z.re ∈ Icc (0:ℝ) 1 := by
  refine ⟨le_of_not_gt fun h => ?_,le_of_not_gt fun h => p.right_ne h hz⟩
  obtain ⟨ε,_,hε⟩ := p.symmetry
  apply p.right_ne (z := 1-z) (by simp; linarith)
  rw [hε,hz,mul_zero]

theorem derivative (p : Profile a t) {z : ℂ} (hz : 1 < z.re) :
    logDeriv (mellin p.f) z = gammaPart p.δ t z + logDeriv (dirichlet a) z := by
  obtain ⟨hn,hd,hl⟩ := factor_facts p.parity_nn t (one_pos.trans hz)
  have hr : ∀ᶠ w : ℂ in 𝓝 z, 1 < w.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz)
  have he : mellin p.f =ᶠ[𝓝 z] fun w => factor p.δ t w * dirichlet a w :=
    hr.mono fun _ h => p.product h
  have hD : DifferentiableAt ℂ (dirichlet a) z := by
    apply ((p.entire z).div hd hn).congr_of_eventuallyEq
    filter_upwards [hr] with w hw
    simp only [Pi.div_apply,p.product hw]
    exact (mul_div_cancel_left₀ _ (factor_facts p.parity_nn t (one_pos.trans hw)).1).symm
  have hh : logDeriv (mellin p.f) z = logDeriv
      (fun w => factor p.δ t w * dirichlet a w) z := by
    rw [logDeriv_apply,logDeriv_apply,he.deriv_eq,he.eq_of_nhds]
  rw [hh,logDeriv_mul z hn (p.nonzero z hz) hd hD,hl]

end Profile

/-- Remaining inputs on the Fourier and Dirichlet side, together with
the zero enumeration, growth and contour heights of the Mellin transforms. -/
structure MellinData (s : Spectrum) where
  profile : ∀ u, Profile (eig s u) (s.t u)
  c : ℝ
  right : 1 < c
  absolute : ∀ u, Explicit.Absolute (eig s u) c
  euler : ∀ u (y : ℝ), logDeriv (dirichlet (eig s u)) (c + y*Complex.I) =
    -series (eig s u) c y
  zero : ∀ u j, mellin (profile u).f (s.rho u j) = 0
  cutoff : ℕ → ℝ → Finset ℕ
  mem : ∀ u j Y, j ∈ cutoff u Y ↔ |(s.rho u j).im| ≤ Y
  mult : ∀ u (z : ℂ) (Y : ℝ), |z.im| ≤ Y →
    ((cutoff u Y).filter (fun j => s.rho u j = z)).card =
      analyticOrderNatAt (mellin (profile u).f) z
  count : ∀ u, ∃ C : ℝ, 0 < C ∧ ∀ V : ℝ, 1 ≤ V → ((cutoff u V).card : ℝ) ≤ C * V^2
  heights : ∀ u, GoodHeights (mellin (profile u).f) c

variable {s : Spectrum}

def MellinData.hecke (m : MellinData s) : HeckeData s where
  L u := mellin (m.profile u).f
  c := m.c
  right := m.right
  zeros u := ⟨(m.profile u).entire,(m.profile u).strip,m.zero u,m.cutoff u,m.mem u,m.mult u⟩
  count := m.count
  fe u := (m.profile u).symmetry
  heights := m.heights
  parity u := (m.profile u).δ
  parity_cases u := (m.profile u).parity
  absolute := m.absolute
  expansion u y := by
    have h : 1 < ((m.c:ℂ) + y*Complex.I).re := by simpa using m.right
    exact ((m.profile u).derivative h).trans (by rw [m.euler,sub_eq_add_neg])

#print axioms factor_facts
#print axioms Profile.strip
#print axioms Profile.derivative
#print axioms MellinData.hecke

end Maass.Density.Explicit

namespace Maass.Density.Cuspidal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {R : H →L[ℂ] H} {T : ℕ → H →L[ℂ] H}

/-- The operator reduction using normalized Fourier restrictions.
Lean constructs the completions and proves the explicit formula. -/
theorem KernelModel.from_mellin (m : KernelModel μ R T)
    (first : H → ℂ) (zeros : H → ℕ → ℂ)
    {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (htr : ∀ b t a, Realizes R T b t a →
      PrimePowerKuznetsov (spectrum b t a first zeros) (window h))
    (hl : ∀ b t a, Realizes R T b t a →
      Nonempty (Explicit.MellinData (spectrum b t a first zeros))) :
    ∃ (b : HilbertBasis ℕ ℂ H) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ),
      Realizes R T b t a ∧
      let s := spectrum b t a first zeros
      Discrete s ∧ (∀ᶠ Y : ℝ in atTop, trace s (window h) Y 1 ≠ 0) ∧
      Tendsto (average s (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
      Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
        atTop (𝓝 (F 0 + test F 0 / 2)) := by
  apply m.from_completion first zeros hm hw hc he hs htr
  intro b t a hr
  obtain ⟨d⟩ := hl b t a hr
  exact ⟨d.hecke⟩

#print axioms KernelModel.from_mellin

end Maass.Density.Cuspidal
