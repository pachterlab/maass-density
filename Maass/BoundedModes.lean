import Maass.SquareModes

/-!
# Boundedness from the first Bessel mode

Use the line of real part two to bound the Fourier series uniformly
above height one half. Every orbit meets that region. This argument
uses square integrability only through the weighted strip estimate.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology MeasureTheory ModularGroup UpperHalfPlane
open scoped ComplexConjugate UpperHalfPlane
namespace Maass.Kuz

lemma Wave.translate (W : Wave) {y : ℝ} (hy : 0 < y) (x : ℝ) (k : ℤ) :
    W (y,x+k) = W (y,x) := by
  simpa using (W.periodic hy).zsmul k x

lemma Wave.deck_eq (W : Wave) (q : Cell × ℤ) (w : ℍ) : W (xy (deck q • w)) = W (xy w) := by
  obtain ⟨i,k⟩ := q
  have he := W.invariant i (xy w) w.im_pos
  rw [chart_xy,deck_xy,W.translate (mat i • w).im_pos] at he
  rw [deck_xy,W.translate (mat i • w).im_pos,he]

lemma Wave.reduce (W : Wave) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ∃ Y : ℝ, 1/2 ≤ Y ∧ ∃ X : ℝ, W (y,x) = W (Y,X) := by
  let w : ℍ := ⟨point x y,by simpa using hy⟩
  have hh : xy w = (y,x) := Prod.ext (im_point _ _) (re_point _ _)
  obtain ⟨q,hq⟩ := deck_exists w
  let z := (deck q)⁻¹ • w
  have hz : 3 ≤ 4*z.im^2 := three_le_four_mul_im_sq_of_mem_fd hq
  refine ⟨z.im,by nlinarith [z.im_pos],z.re,?_⟩
  have he := W.deck_eq q z
  rw [show deck q • z = w from smul_inv_smul _ _,hh] at he
  exact he

namespace StripWeight

variable {W : Wave} {g : ℕ → ℂ} {t y : ℝ} {A : ℂ}

lemma uniform_coeff (hg : PrimeLog.Right g) (hj : JointHecke W g)
    (hA : ∀ v : ℝ, 0 < v → W.coeff 1 v = A * (√v:ℂ) * waveK t v) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ (i : ℕ) (y : ℝ), 1/2 ≤ y → ‖W.coeff (i+1) y‖ ≤ M i := by
  have hs := hg (2:ℂ) (by norm_num)
  simp only [Maass.MellinK.Absolute,Complex.re_ofNat,Real.rpow_two] at hs
  let C := ‖waveK 0 (1/2/2)‖ * (↑(Nat.factorial 2):ℝ)
  refine ⟨_,hs.mul_right (‖A‖*4*C),fun i y hy => ?_⟩
  let n : ℝ := ↑(i+1:ℕ)
  have hn : 1 ≤ n := by simp [n]
  have hy' : 0 < y := by linarith
  have hny : 1/2 ≤ n*y := hy.trans (le_mul_of_one_le_left hy'.le hn)
  have hb : ‖waveK t (n*y)‖ * (n*y)^2 ≤ C := Axis.wave_power t (by norm_num) hny _
  have hsq : √y ≤ 4*y^2 := by
    have hh : √y ≤ 2*y := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    nlinarith
  rw [Axis.coeffs hj hA hy' (by omega : 0 < i+1),norm_mul,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖A‖ * ‖g (i+1)‖ * (4*y^2) * ‖waveK t (n*y)‖ * n^2 := by gcongr
    _ = ‖g (i+1)‖ * (‖A‖*4*(‖waveK t (n*y)‖ * (n*y)^2)) := by ring
    _ ≤ _ := by gcongr




lemma uniform_all {ε : ℂ} (hp : W.parity ε) (h0 : ∀ y, 0 < y → W.coeff 0 y = 0)
    (hg : PrimeLog.Right g) (hj : JointHecke W g)
    (hA : ∀ v : ℝ, 0 < v → W.coeff 1 v = A * (√v:ℂ) * waveK t v) :
    ∃ B : ℤ → ℝ, Summable B ∧ ∀ (k : ℤ) (y : ℝ) (hy : 0 < y), 1/2 ≤ y →
      ‖_root_.fourierCoeff (W.circle hy) k‖ ≤ B k := by
  obtain ⟨M,hm,hb⟩ := uniform_coeff hg hj hA
  let N (n : ℕ) := if n = 0 then 0 else M (n-1)
  have hn : Summable N := (summable_nat_add_iff 1).mp (by simpa [N] using hm)
  have ht (n : ℕ) (y : ℝ) (hy : 1/2 ≤ y) : ‖W.coeff n y‖ ≤ N n := by
    cases n with
    | zero => simp [N,h0 y (by linarith)]
    | succ i => simpa [N] using hb i y hy
  refine ⟨fun k => (1+‖ε‖) * N k.natAbs,?_,?_⟩
  · apply Summable.mul_left
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using And.intro hn hn
  · rintro (n|n) y hy hy'
    · rw [Int.ofNat_eq_natCast,W.circle_coeff,Complex.norm_conj]
      exact (ht n y hy').trans (le_mul_of_one_le_left ((norm_nonneg _).trans (ht n y hy'))
        (by simp))
    · change ‖_root_.fourierCoeff (W.circle hy) (-↑(n+1:ℕ))‖ ≤ (1+‖ε‖) * N (n+1)
      rw [hp.coeff hy,norm_mul,Complex.norm_conj]
      exact mul_le_mul (by linarith) (ht _ y hy') (norm_nonneg _) (by positivity)

lemma bounded {ε : ℂ} (hp : W.parity ε) (h0 : ∀ y, 0 < y → W.coeff 0 y = 0)
    (hg : PrimeLog.Right g) (hj : JointHecke W g)
    (hA : ∀ v : ℝ, 0 < v → W.coeff 1 v = A * (√v:ℂ) * waveK t v) :
    ∃ B : ℝ, ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖W (y,x)‖ ≤ B := by
  obtain ⟨M,hm,hb⟩ := uniform_all hp h0 hg hj hA
  refine ⟨∑' k, M k, fun y hy x => ?_⟩
  obtain ⟨Y,hY,X,h⟩ := W.reduce hy x
  have hy' : 0 < Y := by linarith
  have hs := Summable.of_norm_bounded hm (fun k => hb k Y hy' hY)
  have he := has_pointwise_sum_fourier_series_of_summable hs (X : AddCircle (1:ℝ))
  rw [h,← W.circle_coe hy',← he.tsum_eq]
  refine (norm_tsum_le_tsum_norm he.summable.norm).trans (he.summable.norm.tsum_le_tsum ?_ hm)
  intro k
  rw [norm_smul,fourier_coe_apply,Complex.norm_exp]
  simpa using hb k Y hy' hY

#print axioms bounded

end StripWeight


/-- Geometric data for one simultaneous eigenvector, with no growth hypotheses. -/
structure GeometricMode (v : levelCusp) (t : ℝ) (a : ℕ → ℂ) where
  W : Wave
  rep : ⇑v.val =ᵐ[quotientArea] W.f
  reflection : ∃ ε, W.parity ε
  joint : JointHecke W (normalized a)
  first : ℂ
  coeff : ∀ y : ℝ, 0 < y → W.coeff 1 y = conj first * (√y:ℂ) * waveK t y

theorem GeometricMode.bound {v : levelCusp} {t : ℝ} {a : ℕ → ℂ}
    (d : GeometricMode v t a) (hv : v ≠ 0) :
    ∃ B : ℝ, ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖d.W (y,x)‖ ≤ B := by
  obtain ⟨ε,hp⟩ := d.reflection
  obtain ⟨y,hy,hh⟩ := d.joint.first_nonzero hp d.rep v.property (fun h => hv (Subtype.ext h))
  have hg := StripWeight.right d.rep d.joint hy hh
  exact StripWeight.bounded hp ((levelCusp_iff_zero d.rep).mp v.property) hg d.joint d.coeff

def GeometricMode.toEigen {v : levelCusp} {t : ℝ} {a : ℕ → ℂ}
    (d : GeometricMode v t a) (hv : v ≠ 0) : EigenMode v t a :=
  ⟨d.W,d.rep,d.reflection,d.joint,d.bound hv,d.first,d.coeff⟩

#print axioms GeometricMode.bound


open Maass.Density Maass.Density.Cuspidal
open scoped Function ContDiff

/-- A geometric first mode on the simultaneous eigenvectors suffices.
The quotient norm controls the strip integrals and gives boundedness. -/
theorem geometric_density (K : SurfaceKernel) (T : ℕ → levelCusp →L[ℂ] levelCusp)
    (hp : (cuspOperator K).IsPositive) (hi : Function.Injective (cuspOperator K))
    (hg : ‖cuspOperator K‖ ≤ 4/5)
    (hs : ∀ i, (T i).IsSymmetric)
    (ht : Pairwise (Commute on (fun i => (T i).toLinearMap)))
    (hc : ∀ i, Commute (cuspOperator K).toLinearMap (T i).toLinearMap)
    (hmodes : ∀ b t a, Realizes (cuspOperator K) T b t a → ∀ u,
      Nonempty (GeometricMode (b u) (t u) (a u)))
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
  apply mode_density K T hp hi hg hs ht hc _ hm hw hcont he hsupp
  intro B s g hr u
  obtain ⟨d⟩ := hmodes B s g hr u
  exact ⟨d.toEigen (B.orthonormal.ne_zero u)⟩

#print axioms geometric_density

end Maass.Kuz
