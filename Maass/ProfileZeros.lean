import Maass.InfiniteZeros

import Maass.FirstMode

/-!
# From normalized Fourier profiles to the explicit formula

Choose the zeros only after constructing the simultaneous eigenbasis.
The Euler expansion, multiplicities, count and contour heights are
theorems about these very same Mellin transforms.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology MeasureTheory Maass.Density Maass.Density.Cuspidal
open scoped ComplexConjugate ContDiff Function
namespace Maass.Kuz

def normalized (a : ℕ → ℂ) (n : ℕ) := if n = 1 then 1 else a n

variable {b : HilbertBasis ℕ ℂ levelCusp} {t : ℕ → ℝ} {a : ℕ → ℕ → ℂ}

theorem profile_zeros (first : levelCusp → ℂ)
    (p : ∀ u, Explicit.Profile (normalized (a u)) (t u))
    (he : ∀ u, HeckeLaw (normalized (a u))) :
    ∃ zeros : levelCusp → ℕ → ℂ,
      Nonempty (Explicit.MellinData (spectrum b t a first zeros)) := by
  have h1 (u) : normalized (a u) 1 = 1 := by simp [normalized]
  choose ρ q hq using fun u => Growth.zero_list (p u) (he u) (h1 u)
  let zeros : levelCusp → ℕ → ℂ := Function.extend b ρ 0
  have hz (u) : zeros (b u) = ρ u :=
    b.orthonormal.linearIndependent.injective.extend_apply ρ 0 u
  refine ⟨zeros,⟨{
    profile := p
    c := 2
    right := by norm_num
    absolute := fun u => PrimeLog.prime_absolute (p u).abs (h1 u) (by norm_num)
    euler := fun u => PrimeLog.euler (p u).abs (h1 u) (he u) (by norm_num)
    zero := ?_
    cutoff := fun u => (q u).cutoff
    mem := ?_
    mult := ?_
    count := hq
    heights := fun u => Growth.good_heights (p u) (he u) (h1 u)
  }⟩⟩
  · intro u j
    change mellin (p u).f (zeros (b u) j) = 0
    rw [hz]
    exact (q u).zero j
  · intro u j Y
    change j ∈ (q u).cutoff Y ↔ |(zeros (b u) j).im| ≤ Y
    rw [hz]
    exact (q u).mem j Y
  · intro u z Y hy
    change ((q u).cutoff Y |>.filter (fun j => zeros (b u) j = z)).card =
      analyticOrderNatAt (mellin (p u).f) z
    rw [hz]
    exact (q u).mult z Y hy

#print axioms profile_zeros



/-- What remains to be identified on a simultaneous eigenvector. -/
structure EigenMode (v : levelCusp) (t : ℝ) (a : ℕ → ℂ) where
  W : Wave
  rep : ⇑v.val =ᵐ[quotientArea] W.f
  reflection : ∃ ε, W.parity ε
  joint : JointHecke W (normalized a)
  bounded : ∃ B : ℝ, ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖W (y,x)‖ ≤ B
  first : ℂ
  coeff : ∀ y : ℝ, 0 < y → W.coeff 1 y = conj first * (√y:ℂ) * waveK t y

lemma EigenMode.eigen {v : levelCusp} {s : ℝ} {g : ℕ → ℂ}
    (w : EigenMode v s g) (hv : v ≠ 0) : CuspEigen w.W (normalized g) :=
  ⟨⟨v.val,w.rep,v.property,fun h => hv (Subtype.ext h)⟩,w.reflection,w.joint,w.bounded⟩

theorem profile_density (K : SurfaceKernel) (T : ℕ → levelCusp →L[ℂ] levelCusp)
    (hp : (cuspOperator K).IsPositive) (hi : Function.Injective (cuspOperator K))
    (hg : ‖cuspOperator K‖ ≤ 4/5)
    (hs : ∀ i, (T i).IsSymmetric)
    (ht : Pairwise (Commute on (fun i => (T i).toLinearMap)))
    (hc : ∀ i, Commute (cuspOperator K).toLinearMap (T i).toLinearMap)
    (hmodes : ∀ b t a, Realizes (cuspOperator K) T b t a → ∀ u,
      Nonempty (EigenMode (b u) (t u) (a u)))
    (haxis : ∀ v s g, v ≠ 0 → EigenMode v s g → Nonempty (Explicit.Profile (normalized g) s))
    {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hcont : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hsupp : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M)) :
    ∃ (b : HilbertBasis ℕ ℂ levelCusp) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ)
      (first : levelCusp → ℂ) (zeros : levelCusp → ℕ → ℂ),
      Realizes (cuspOperator K) T b t a ∧
      let spec := spectrum b t a first zeros
      FirstModes spec b ∧ Nonempty (Explicit.MellinData spec) ∧ Discrete spec ∧
      (∀ᶠ Y : ℝ in atTop, trace spec (window h) Y 1 ≠ 0) ∧
      Tendsto (average spec (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
      Tendsto (fun n : ℕ => average spec (window h) F ((2*n+1:ℕ):ℝ))
        atTop (𝓝 (F 0 + test F 0 / 2)) := by
  obtain ⟨B,s,g,hr,hd⟩ := (cuspModel K T hp hi hg hs ht hc).basis
  let w := fun u => Classical.choice (hmodes B s g hr u)
  let first : levelCusp → ℂ := Function.extend B (fun u => (w u).first) 0
  have hf (u) : first (B u) = (w u).first :=
    B.orthonormal.linearIndependent.injective.extend_apply _ _ u
  let p := fun u => Classical.choice (haxis _ _ _ (B.orthonormal.ne_zero u) (w u))
  obtain ⟨zeros,⟨m⟩⟩ := profile_zeros (b:=B) first p
    fun u => ((w u).eigen (B.orthonormal.ne_zero u)).hecke.2
  let spec := spectrum B s g first zeros
  have hfirst : FirstModes spec B := by
    intro u
    refine ⟨(w u).W,(w u).rep,?_,?_⟩
    · simpa only [spec,Cuspidal.spectrum,Function.comp_apply,hf] using (w u).coeff
    · intro n hn hne
      simpa only [normalized,if_neg hne] using (w u).joint n hn
  have hnorm (u) : spec.normSq u = 1 := by
    change ‖B u‖ ^ 2 = (1:ℝ)
    rw [B.orthonormal.1 u,one_pow]
  have hk := first_kuznetsov hfirst hnorm (hd first zeros) hw (by omega)
  exact ⟨B,s,g,first,zeros,hr,hfirst,⟨m⟩,hd first zeros,
    m.hecke.harmonic hm hw hcont he hsupp (hd first zeros) hk⟩

#print axioms profile_density

end Maass.Kuz
