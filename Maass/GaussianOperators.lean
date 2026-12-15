import Maass.GaussianAffine

/-!
# Commutation with the geometric operators

Symmetry and separation extend identities tested on continuous waves to
the whole Hilbert space. No density assumption on the continuous
representatives is needed.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter Set Topology
open scoped InnerProductSpace
namespace Maass.Kuz
namespace Covariance

variable {v w z : levelCusp} {W V Z : Wave} {u : ℝ}

lemma wave_eq (h : ∀ y : ℝ, 0 < y → ∀ᵐ x, V (y,x) = Z (y,x))
    (hv : ⇑v.val =ᵐ[quotientArea] V.f) (hz : ⇑z.val =ᵐ[quotientArea] Z.f) : v = z := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hv,hz,fundamental.upper] with p hp hq hy
  rw [hp,hq]
  exact congrFun (Measure.eq_of_ae_eq (h p.1 hy) (V.horizontal hy) (Z.horizontal hy)) p.2

lemma Matches.unique (h : Matches u W V) (g : Matches u W Z)
    (hv : ⇑v.val =ᵐ[quotientArea] V.f) (hz : ⇑z.val =ᵐ[quotientArea] Z.f) : v = z := by
  apply wave_eq _ hv hz
  intro y hy
  have ha := (show (fun x => V (exp (log y),x)) =ᵐ[HorizontalL2.μ]
      (fun x => Z (exp (log y),x)) by
    filter_upwards [h (log y),g (log y)] with x hx hx'
    exact hx.symm.trans hx')
  rw [exp_log hy] at ha
  apply ae_period ha
  intro x
  dsimp only
  exact congrArg₂ Eq (V.periodic hy x) (Z.periodic hy x)

variable {A : levelCusp →L[ℂ] levelCusp}

theorem wave_reflection (ha : Cancellation.Acts u A) (hv : Tri.HasWave v) :
    A (cuspReflection v) = cuspReflection (A v) := by
  obtain ⟨W,hw⟩ := hv
  obtain ⟨V,hV,h⟩ := ha v W hw
  obtain ⟨Z,hZ,g⟩ := ha _ _ (Tri.reflected_ae v W hw)
  exact Matches.unique g (Matches.reflect h hw) hZ (Tri.reflected_ae _ _ hV)

theorem wave_hecke (ha : Cancellation.Acts u A) (hv : Tri.HasWave v) (n : ℕ) :
    A (Tri.cuspHecke n v) = Tri.cuspHecke n (A v) := by
  obtain ⟨W,hw⟩ := hv
  obtain ⟨V,hV,h⟩ := ha v W hw
  obtain ⟨Z,hZ,g⟩ := ha _ _ (Tri.cuspHecke_ae n v W hw)
  exact Matches.unique g (Matches.hecke h hw n) hZ (Tri.cuspHecke_ae n _ _ hV)

#print axioms wave_hecke
#print axioms wave_reflection
end Covariance


namespace Joint

/-- One symmetric operator at each scale with the prescribed Gaussian
action. This structure imposes no commutation relations. -/
structure RadialFamily where
  op : ℝ → levelCusp →L[ℂ] levelCusp
  symmetric : ∀ u, (op u).IsSymmetric
  probe : ℕ → ℝ
  separates : ∀ x, (∀ n, op (probe n) x = 0) → x = 0
  regular : ∀ j v, Tri.HasWave (op (probe j) v)
  action : ∀ u, Cancellation.Acts u (op u)

namespace RadialFamily

variable (g : RadialFamily)

include g in
theorem extend {A B : levelCusp →L[ℂ] levelCusp} (ha : A.IsSymmetric) (hb : B.IsSymmetric)
    (h : ∀ v, Tri.HasWave v → A (B v) = B (A v)) (w : levelCusp) : A (B w) = B (A w) := by
  apply sub_eq_zero.mp
  apply g.separates
  intro i
  let P := g.op (g.probe i)
  have hp (x y : levelCusp) : ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ := g.symmetric _ x y
  have ha' (x y : levelCusp) : ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ := ha x y
  have hb' (x y : levelCusp) : ⟪B x,y⟫_ℂ = ⟪x,B y⟫_ℂ := hb x y
  apply ext_inner_right ℂ
  intro y
  change ⟪P (A (B w)- B (A w)),y⟫_ℂ = _
  rw [hp,inner_sub_left,ha',hb',hb',ha',h (P y) (g.regular i y),sub_self,inner_zero_left]

theorem reflection (u : ℝ) (v : levelCusp) :
    g.op u (cuspReflection v) = cuspReflection (g.op u v) :=
  g.extend (g.symmetric u) cuspReflection_symmetric
    (fun _ => Covariance.wave_reflection (g.action u)) v

theorem hecke (u : ℝ) (n : ℕ) (v : levelCusp) :
    g.op u (Tri.cuspHecke n v) = Tri.cuspHecke n (g.op u v) :=
  g.extend (g.symmetric u) (Tri.cuspHecke_symmetric n)
    (fun _ hv => Covariance.wave_hecke (g.action u) hv n) v

def gaussian (h : ∀ u v, Commute (g.op u).toLinearMap (g.op v).toLinearMap) :
    GaussianFamily where
  op := g.op
  symmetric := g.symmetric
  commute := h
  probe := g.probe
  separates := g.separates
  regular := g.regular
  action := g.action
  reflect := g.reflection
  hecke u n _ := g.hecke u n

#print axioms reflection
#print axioms hecke
end RadialFamily
end Joint

end Maass.Kuz
