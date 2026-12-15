import Maass.SpectralEscape

/-!
# Reduction to existence of a geometric Hilbert basis

No operator or counting law occurs in this reduction. On a basis of
joint geometric modes the first coefficients, spectrum, and zeros are
constructed from the modes. Index zero of the Hecke array is unused.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology MeasureTheory Maass.Density Maass.Density.Cuspidal
open scoped ComplexConjugate InnerProductSpace ContDiff
namespace Maass.Kuz

structure ModeBasis where
  b : HilbertBasis ℕ ℂ levelCusp
  t : ℕ → ℝ
  a : ℕ → ℕ → ℂ
  nonnegative : ∀ u, 0 ≤ t u
  mode : ∀ u, GeometricMode (b u) (t u) (a u)

namespace ModeBasis

variable (m : ModeBasis)

def first (v : levelCusp) :=
  Function.extend m.b (fun u => (m.mode u).first) 0 v

lemma first_eq (u : ℕ) : m.first (m.b u) = (m.mode u).first :=
  m.b.orthonormal.linearIndependent.injective.extend_apply _ _ u

def eigenvalue (u n : ℕ) := if n = 0 then (0:ℂ) else normalized (m.a u) n
def spec (zeros : levelCusp → ℕ → ℂ) :=
  Cuspidal.spectrum m.b m.t m.eigenvalue m.first zeros

lemma eigen (u : ℕ) : CuspEigen (m.mode u).W (normalized (m.eigenvalue u)) := by
  have hn := m.b.orthonormal.ne_zero u
  have h := ((m.mode u).toEigen hn).eigen hn
  refine ⟨h.representative,h.reflection,?_,h.bounded⟩
  intro n hn'
  by_cases he : n = 1 <;> simpa [normalized,eigenvalue,hn'.ne',he] using (m.mode u).joint n hn'

variable (zeros : levelCusp → ℕ → ℂ)

theorem first_modes : FirstModes (m.spec zeros) m.b := by
  intro u
  refine ⟨(m.mode u).W,(m.mode u).rep,?_,?_⟩
  · simpa only [spec,Cuspidal.spectrum,Function.comp_apply,first_eq] using (m.mode u).coeff
  · intro n hn hne
    simpa only [spec,Cuspidal.spectrum,normalized,if_neg hne] using (m.eigen u).joint n hn

lemma unit (u : ℕ) : (m.spec zeros).normSq u = 1 := by
  change ‖m.b u‖ ^ 2 = (1:ℝ)
  rw [m.b.orthonormal.1 u,one_pow]

theorem discrete : Discrete (m.spec zeros) := by
  have hlow (u) : 1 ≤ FirstBound.constant * ‖(m.spec zeros).first u‖ := by
    have hh := FirstBound.norm_bound (m.mode u) (m.b.orthonormal.ne_zero u)
    rw [m.b.orthonormal.1 u] at hh
    simpa only [spec,Cuspidal.spectrum,Function.comp_apply,first_eq] using hh
  refine ⟨m.nonnegative,Escape.escapes (m.first_modes zeros) m.nonnegative hlow,
    fun u => by rw [m.unit]; norm_num,fun n => ⟨(n:ℝ)^2,fun u => ?_⟩⟩
  change ‖m.eigenvalue u n‖ ≤ _
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [eigenvalue]
  by_cases he : n = 1
  · simp [he,eigenvalue,normalized]
  simpa only [normalized,if_neg he] using (m.eigen u).polynomial hn

theorem completion : ∃ zeros, Nonempty (Explicit.MellinData (m.spec zeros)) := by
  let p := fun u => Classical.choice (Axis.profile (m.eigen u) (m.mode u).coeff)
  exact profile_zeros m.first p fun u => (m.eigen u).hecke.2

#print axioms discrete
#print axioms completion




theorem trace_formula {h : ℂ → ℂ} {M : ℕ} (hw : PaleyWiener h M) (hm : 1 ≤ M) :
    PrimePowerKuznetsov (m.spec zeros) (window h) :=
  first_kuznetsov (m.first_modes zeros) (m.unit zeros) (m.discrete zeros) hw hm

/-- One choice of zero lists works for every window, test and scale. -/
theorem density :
    ∃ zeros : levelCusp → ℕ → ℂ,
    let s := m.spec zeros
    Nonempty (Explicit.MellinData s) ∧ Discrete s ∧
    ∀ {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ}, 4 ≤ M →
      PaleyWiener h M → ContDiff ℝ ∞ F → Function.Even F →
      tsupport F ⊆ Set.Ioo (-(radius M)) (radius M) →
      (∀ᶠ Y : ℝ in atTop, trace s (window h) Y 1 ≠ 0) ∧
      Tendsto (average s (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
      Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
        atTop (𝓝 (F 0 + test F 0 / 2)) := by
  obtain ⟨Z,⟨d⟩⟩ := m.completion
  refine ⟨Z,⟨d⟩,m.discrete Z,?_⟩
  intro F h M hm hw hc he hs
  exact d.hecke.harmonic hm hw hc he hs (m.discrete Z) (m.trace_formula Z hw (by omega))

#print axioms trace_formula
#print axioms density

end ModeBasis

end Maass.Kuz
