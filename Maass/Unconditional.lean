import Maass.GaussianSeparation

/-!
# Level-one prime-power Kuznetsov and harmonic one-level density

The spectral basis is built on the modular surface. One basis works for
all windows. For the density theorem the zero lists are also chosen
before any window, test function, or scale.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology MeasureTheory Maass.Density Maass.Density.Cuspidal
open scoped ContDiff
namespace Maass.Kuz

/-- First index one and second index any prime power, including 1.
The trace is independent of the zero lists in the spectrum record. -/
theorem levelOne_kuznetsov :
    ∃ m : ModeBasis, ∀ zeros : levelCusp → ℕ → ℂ,
      ∀ {h : ℂ → ℂ} {M : ℕ}, PaleyWiener h M → 1 ≤ M →
        PrimePowerKuznetsov (m.spec zeros) (window h) := by
  obtain ⟨m⟩ := Hyperbolic.basis
  exact ⟨m,fun zeros _ _ hw hm => m.trace_formula zeros hw hm⟩

/-- The harmonic formulation of Alpoge–Miller Theorem 1.2. The same
discrete spectrum has the stated trace identity and both density limits.
Zeros are those of the completed Mellin transforms, with multiplicity. -/
theorem harmonic_one_level_density :
    ∃ (m : ModeBasis) (zeros : levelCusp → ℕ → ℂ),
    let s := m.spec zeros
    Nonempty (Explicit.MellinData s) ∧ Discrete s ∧
    (∀ {h : ℂ → ℂ} {M : ℕ}, PaleyWiener h M → 1 ≤ M →
      PrimePowerKuznetsov s (window h)) ∧
    ∀ {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ}, 4 ≤ M →
      PaleyWiener h M → ContDiff ℝ ∞ F → Function.Even F →
      tsupport F ⊆ Set.Ioo (-(radius M)) (radius M) →
      (∀ᶠ Y : ℝ in atTop, trace s (window h) Y 1 ≠ 0) ∧
      Tendsto (average s (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
      Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
        atTop (𝓝 (F 0 + test F 0 / 2)) := by
  obtain ⟨m,ht⟩ := levelOne_kuznetsov
  obtain ⟨zeros,hd,hdisc,hl⟩ := m.density
  exact ⟨m,zeros,hd,hdisc,ht zeros,hl⟩

#print axioms levelOne_kuznetsov
#print axioms harmonic_one_level_density


end Maass.Kuz
