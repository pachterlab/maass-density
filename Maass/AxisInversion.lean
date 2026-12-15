import Maass.AxisExpansion

/-!
# Modular inversion of the normalized Fourier restriction

Away from the imaginary axis, the odd prefactor is proportional to x/y.
Inversion changes its sign. Cancel that prefactor before passing to the
axis, where both sides of the original odd identity would be zero.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology MeasureTheory Maass.Density
open scoped ComplexConjugate ContDiff Function
namespace Maass.Kuz
namespace Axis

variable {g : ℕ → ℂ} {t y x : ℝ} {W : Wave} {A : ℂ}

def invPt (y x : ℝ) : Plane := (y / (x^2+y^2), -x / (x^2+y^2))

lemma height (hy : 0 < y) (x : ℝ) : 0 < (invPt y x).1 := by
  simp only [invPt]
  positivity

lemma at_zero (y : ℝ) : invPt y 0 = (y⁻¹,0) := by
  simp [invPt, pow_two]

lemma modular (W : Wave) (hy : 0 < y) (x : ℝ) : W (invPt y x) = W (y,x) := by
  let i : Cell := .inr ⟨0,1,0⟩
  have he : frac (mat i) (point x y) = -(point x y)⁻¹ := by
    change frac (rep (1 : (ZMod 1)ˣ) 0) _ = _
    rw [rep_frac _ _ _ (by simpa using hy)]
    have h0 : (1 : ZMod 1).val = 0 := rfl
    simp [row,a0,h0]
  have he' : chart i (y,x) = ((invPt y x).1, fold (invPt y x).2) := by
    simp only [chart,he,Complex.neg_re,Complex.neg_im,Complex.inv_re,Complex.inv_im,
      Complex.normSq_apply,im_point,re_point,invPt,pow_two,neg_div,neg_neg]
  have hh := W.invariant i (y,x) hy
  rw [he'] at hh
  have hf : W ((invPt y x).1,fold (invPt y x).2) = W (invPt y x) := by
    simpa [chart,mat,frac] using W.invariant (.inl ()) (invPt y x) (height hy x)
  exact hf.symm.trans hh

lemma scale_inv (odd : Bool) (hy : 0 < y) (x : ℝ) :
    scale odd (invPt y x).1 (invPt y x).2 = sign odd * scale odd y x := by
  cases odd
  · simp [scale,sign]
  · have hd : ((x:ℂ)^2+(y:ℂ)^2) ≠ 0 := by
      exact_mod_cast (show x^2+y^2 ≠ 0 by positivity)
    simp [scale,invPt,sign]
    field_simp




def weighted (odd : Bool) (g : ℕ → ℂ) (t : ℝ) (z : Plane) : ℂ :=
  (√z.1:ℂ) * sum odd g t z

lemma scaled (h : CuspEigen W g) (odd : Bool) (hp : W.parity (sign odd))
    (hA : ∀ v : ℝ, 0 < v → W.coeff 1 v = A * (√v:ℂ) * waveK t v)
    (hy : 0 < y) (hx : x ≠ 0) :
    weighted odd g t (invPt y x) = sign odd * weighted odd g t (y,x) := by
  have ha : A ≠ 0 := by
    intro h0
    obtain ⟨v,hv,hn⟩ := h.first
    exact hn (by rw [hA v hv,h0,zero_mul,zero_mul])
  have hs : scale odd y x ≠ 0 := by
    cases odd <;> simp [scale,hy.ne',hx,Real.pi_ne_zero]
  have hsign : sign odd ^ 2 = 1 := by cases odd <;> norm_num [sign]
  have he := congrArg (starRingEnd ℂ) (modular W hy x)
  rw [show W (invPt y x) = W ((invPt y x).1,(invPt y x).2) from rfl,
    reconstruct h odd hp hA (height hy x),reconstruct h odd hp hA hy,scale_inv odd hy] at he
  apply mul_left_cancel₀ (mul_ne_zero ha hs)
  unfold weighted
  dsimp only
  linear_combination 2 * sign odd * he -
    A * ↑(√(invPt y x).1) * scale odd y x * sum odd g t (invPt y x) * hsign

lemma cont_weighted (hg : PrimeLog.Right g) (odd : Bool) (t : ℝ)
    {z : Plane} (hz : 0 < z.1) : ContinuousAt (weighted odd g t) z :=
  (show ContinuousAt (fun p : Plane => (√p.1:ℂ)) z by fun_prop).mul (continuousAt hg odd t hz)

lemma axis_limit (h : CuspEigen W g) (odd : Bool) (hp : W.parity (sign odd))
    (hA : ∀ v : ℝ, 0 < v → W.coeff 1 v = A * (√v:ℂ) * waveK t v)
    (hy : 0 < y) :
    weighted odd g t (y⁻¹,0) = sign odd * weighted odd g t (y,0) := by
  have hg : PrimeLog.Right g := fun z hz => (h.half_plane z hz).1
  have hi : ContinuousAt (invPt y) 0 := by
    have hd : (0:ℝ)^2 + y^2 ≠ 0 := by positivity
    unfold invPt; fun_prop (disch:=assumption)
  have hl := (cont_weighted hg odd t (height hy 0)).comp hi
  have hr := (cont_weighted hg odd t (z:=(y,0)) hy).comp
    (f:=fun x => (y,x)) (by fun_prop : ContinuousAt (fun x : ℝ => (y,x)) 0)
  have he : ∀ᶠ x in 𝓝[≠] (0:ℝ), weighted odd g t (invPt y x) =
      sign odd * weighted odd g t (y,x) :=
    by filter_upwards [self_mem_nhdsWithin] with x hx using scaled h odd hp hA hy hx
  rw [← at_zero y]
  exact tendsto_nhds_unique
    ((hl.continuousWithinAt (s:={0}ᶜ)).tendsto.congr' he)
    ((hr.const_mul (sign odd)).continuousWithinAt.tendsto)



theorem inversion (h : CuspEigen W g) (odd : Bool) (hp : W.parity (sign odd))
    (hA : ∀ v : ℝ, 0 < v → W.coeff 1 v = A * (√v:ℂ) * waveK t v)
    (y : ℝ) (hy : 0 < y) :
    axis odd g t y⁻¹ = sign odd * (y * axis odd g t y) := by
  have he := axis_limit h odd hp hA hy
  change (↑(√y⁻¹):ℂ) * axis odd g t y⁻¹ =
    sign odd * (↑(√y) * axis odd g t y) at he
  rw [sqrt_inv,Complex.ofReal_inv,inv_mul_eq_iff_eq_mul₀
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne')] at he
  rw [he,← show (↑(√y):ℂ)^2 = y by exact_mod_cast Real.sq_sqrt hy.le]
  ring

theorem profile (h : CuspEigen W g)
    (hA : ∀ v : ℝ, 0 < v → W.coeff 1 v = A * (√v:ℂ) * waveK t v) :
    Nonempty (Explicit.Profile g t) := by
  obtain ⟨odd,hp⟩ := parity_cases h
  have hg : PrimeLog.Right g := fun z hz => (h.half_plane z hz).1
  exact ⟨h.profile (axis odd g t) (shift odd) t (by cases odd <;> simp [shift])
    (expansion hg odd t) (local_int hg odd t) (decay hg odd t)
    ⟨sign odd, by cases odd <;> simp [sign], inversion h odd hp hA⟩⟩

#print axioms inversion
#print axioms profile

end Axis


open Maass.Density.Cuspidal

/-- Construct the zeros, Mellin transforms, explicit formula and trace
from a joint eigenbasis with the stated geometric mode properties. -/
theorem mode_density (K : SurfaceKernel) (T : ℕ → levelCusp →L[ℂ] levelCusp)
    (hp : (cuspOperator K).IsPositive) (hi : Function.Injective (cuspOperator K))
    (hg : ‖cuspOperator K‖ ≤ 4/5)
    (hs : ∀ i, (T i).IsSymmetric)
    (ht : Pairwise (Commute on (fun i => (T i).toLinearMap)))
    (hc : ∀ i, Commute (cuspOperator K).toLinearMap (T i).toLinearMap)
    (hmodes : ∀ b t a, Realizes (cuspOperator K) T b t a → ∀ u,
      Nonempty (EigenMode (b u) (t u) (a u)))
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
  exact profile_density K T hp hi hg hs ht hc hmodes
    (fun _ _ _ hv w => Axis.profile (w.eigen hv) w.coeff) hm hw hcont he hsupp

#print axioms mode_density

end Maass.Kuz
