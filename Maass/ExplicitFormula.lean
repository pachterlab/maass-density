import Maass.GammaLine
import Maass.Cuspidal

/-!
# From completed functions to the harmonic density theorem

The analytic inputs below concern the functions themselves and do not
mention the test function, the averaging scale or the explicit formula.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Real
open scoped ContDiff
namespace Maass.Density.Explicit

/-- The logarithmic derivative on one line of absolute convergence, with
the level-one gamma factors of parity 0 or 1. -/
structure HeckeData (s : Spectrum) extends Completion s where
  parity : ℕ → ℝ
  parity_cases : ∀ u, parity u = 0 ∨ parity u = 1
  absolute : ∀ u, Absolute (eig s u) c
  expansion : ∀ u (y : ℝ), logDeriv (L u) (c + y*Complex.I) =
    gammaPart (parity u) (s.t u) (c + y*Complex.I) - series (eig s u) c y

variable {s : Spectrum} {F : ℝ → ℂ} {b T : ℝ}

lemma HeckeData.parity_mem (d : HeckeData s) (u : ℕ) : d.parity u ∈ Set.Icc (0:ℝ) 1 := by
  rcases d.parity_cases u with h|h <;> simp [h]

theorem HeckeData.right_line (d : HeckeData s) (hF : ContDiff ℝ ∞ F)
    (hf : tsupport F ⊆ Set.Icc (-b) b) (hb : 0 < b)
    (ht : 1 < T) (hl : 1 < log T) (u : ℕ) :
    Integrable (vertical (d.L u) F T d.c) ∧
    (π:ℂ)⁻¹ * (∫ y, vertical (d.L u) F T d.c y) =
      F 0 * ↑(log (1+(s.t u)^2) / (2*log T)) - 2 * heckeEuler s F b T u +
        arch F T d.c (d.parity u) (s.t u) := by
  have h := d.right
  have hw := W_integrable hF hf ht hl d.c
  have hm := hw.mul_const (mainTerm (s.t u))
  have he := (d.absolute u).integrable hw
  have ha := rem_integrable hF hf hb hl h (d.parity_mem u) (s.t u)
    (x := d.c) ⟨by linarith,le_rfl⟩
  have hv : vertical (d.L u) F T d.c =
      fun y : ℝ => (W F T d.c y * mainTerm (s.t u) -
        W F T d.c y * series (eig s u) d.c y) +
        remainder F T (d.parity u) (s.t u) (d.c + y*Complex.I) := by
    funext y
    rw [vertical,integrand,d.expansion,W,remainder]
    ring
  rw [hv]
  refine ⟨(hm.sub he).add ha,?_⟩
  erw [integral_add (hm.sub he) ha,integral_sub hm he,mul_add,mul_sub,
    main_integral hF hf ht hl,euler_integral (d.absolute u) hF hf ht hl]
  rfl

/-- A pointwise explicit formula including the actual remainder. -/
theorem HeckeData.per_form (d : HeckeData s) (hF : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hf : tsupport F ⊆ Set.Icc (-b) b) (hb : 0 < b) (hr : b < 2)
    (ht : 1 < T) (hl : 1 < log T) (u : ℕ) :
    HasSum (fun j => test F (↑(2*log T:ℝ) * (s.rho u j-1/2) / (2*π*Complex.I)))
      (F 0 * ↑(log (1+(s.t u)^2) / (2*log T)) - 2 * heckeEuler s F b T u +
        arch F T d.c (d.parity u) (s.t u)) := by
  have hv := d.right_line hF hf hb ht hl u
  rw [← hv.2]
  exact (d.zeros u).hasSum (d.count u) (d.fe u) d.right (d.heights u) hF he hf hb hr ht hl hv.1

theorem HeckeData.formula (d : HeckeData s) (hF : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hf : tsupport F ⊆ Set.Icc (-b) b) (hb : 0 < b) (hr : b < 2) :
    HeckeFormula s F b := by
  let C := size F * gammaSize d.c / 2
  refine ⟨|C| + 1,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_gt_atTop 1)] with T ht hl
  intro u
  refine ⟨_,?_,d.per_form hF he hf hb hr ht hl u⟩
  exact (arch_bound hF hf hb hl d.right (d.parity_mem u) _).trans
    (div_le_div_of_nonneg_right (by linarith [le_abs_self C] : C ≤ |C|+1) (log_pos ht).le)

/-- Density from the trace identity and analytic data, with a single
completion for all F, T and support bounds. -/
theorem HeckeData.harmonic (d : HeckeData s) {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hd : Discrete s) (htr : PrimePowerKuznetsov s (window h)) :
    (∀ᶠ T : ℝ in atTop, trace s (window h) T 1 ≠ 0) ∧
    Tendsto (average s (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
    Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
      atTop (𝓝 (F 0 + test F 0 / 2)) := by
  apply harmonic_one_level hm hw hc he hs hd htr
  intro b hb hr hf
  exact d.formula hc he hf hb (hr.trans (by unfold radius; exact sub_lt_self _ (by positivity)))

#print axioms HeckeData.per_form
#print axioms HeckeData.formula
#print axioms HeckeData.harmonic

end Maass.Density.Explicit

namespace Maass.Density.Cuspidal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {R : H →L[ℂ] H} {T : ℕ → H →L[ℂ] H}

/-- Use the compact-operator basis, trace identity and completed functions
on the same eigenvectors. Neither discreteness nor the explicit formula
is an input to this theorem. -/
theorem KernelModel.from_completion (m : KernelModel μ R T)
    (first : H → ℂ) (zeros : H → ℕ → ℂ)
    {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (htr : ∀ b t a, Realizes R T b t a →
      PrimePowerKuznetsov (spectrum b t a first zeros) (window h))
    (hl : ∀ b t a, Realizes R T b t a →
      Nonempty (Explicit.HeckeData (spectrum b t a first zeros))) :
    ∃ (b : HilbertBasis ℕ ℂ H) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ),
      Realizes R T b t a ∧
      let s := spectrum b t a first zeros
      Discrete s ∧ (∀ᶠ Y : ℝ in atTop, trace s (window h) Y 1 ≠ 0) ∧
      Tendsto (average s (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
      Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
        atTop (𝓝 (F 0 + test F 0 / 2)) := by
  obtain ⟨b,t,a,hb,hd⟩ := m.basis
  obtain ⟨d⟩ := hl b t a hb
  exact ⟨b,t,a,hb,hd first zeros,d.harmonic hm hw hc he hs (hd first zeros) (htr b t a hb)⟩

#print axioms KernelModel.from_completion

end Maass.Density.Cuspidal
