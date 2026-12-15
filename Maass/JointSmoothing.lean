import Maass.HeckeCommutation

/-!
# Adjoining the Hecke operators to a smoothing family

The compact members have continuous representatives in their ranges.
To compare two products on an arbitrary cusp vector, first apply each
of these smoothing operators. Separation upgrades the equality on
continuous representatives to an equality of bounded operators.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Real
open scoped ComplexConjugate
namespace Maass.Kuz
namespace Joint
variable {ι : Type}

structure Smoothing (ι : Type) extends Family ι levelCusp where
  regular : ∀ j v, Tri.HasWave (op (probe j) v)
  reflect : ∀ i v, op i (cuspReflection v) = cuspReflection (op i v)
  hecke : ∀ i n, 0 < n → ∀ v, op i (Tri.cuspHecke n v) = Tri.cuspHecke n (op i v)

namespace Smoothing
variable (s : Smoothing ι)

lemma ext {v w : levelCusp} (h : ∀ j, s.op (s.probe j) v = s.op (s.probe j) w) : v = w :=
  sub_eq_zero.mp (s.separates _ (fun j => by rw [map_sub,h j,sub_self]))

include s in
theorem hecke_commute {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (v : levelCusp) :
    Tri.cuspHecke m (Tri.cuspHecke n v) = Tri.cuspHecke n (Tri.cuspHecke m v) := by
  apply s.ext
  intro j
  simp only [s.hecke _ m hm,s.hecke _ n hn]
  exact (s.regular j v).commute hm hn

include s in
theorem reflect_commute {n : ℕ} (hn : 0 < n) (v : levelCusp) :
    Tri.cuspHecke n (cuspReflection v) = cuspReflection (Tri.cuspHecke n v) := by
  apply s.ext
  intro j
  simp only [s.hecke _ n hn,s.reflect]
  exact (s.regular j v).reflect_commute n

def action (s : Smoothing ι) : ι ⊕ ℕ → levelCusp →L[ℂ] levelCusp
  | .inl i => s.op i
  | .inr 0 => cuspReflection
  | .inr (n+1) => Tri.cuspHecke (n+1)

def full (s : Smoothing ι) : Family (ι ⊕ ℕ) levelCusp where
  op := s.action
  symmetric i := by
    rcases i with i|(_|n)
    · exact s.symmetric i
    · exact cuspReflection_symmetric
    · exact Tri.cuspHecke_symmetric _
  commute i j := by
    change _ * _ = _ * _
    apply LinearMap.ext
    intro v
    change s.action i (s.action j v) = s.action j (s.action i v)
    rcases i with i|(_|m) <;> rcases j with j|(_|n)
    · exact LinearMap.congr_fun (s.commute i j) v
    · exact s.reflect i v
    · exact s.hecke i _ (Nat.succ_pos n) v
    · exact (s.reflect j v).symm
    · rfl
    · exact (s.reflect_commute (Nat.succ_pos n) v).symm
    · exact (s.hecke j _ (Nat.succ_pos m) v).symm
    · exact s.reflect_commute (Nat.succ_pos m) v
    · exact s.hecke_commute (Nat.succ_pos m) (Nat.succ_pos n) v
  probe j := .inl (s.probe j)
  compact := s.compact
  separates := s.separates

#print axioms full


lemma eigen_wave {v : levelCusp} {χ : ι → ℂ} (hv : v ≠ 0)
    (he : ∀ i, s.op i v = χ i • v) : Tri.HasWave v := by
  obtain ⟨j,hj⟩ : ∃ j, χ (s.probe j) ≠ 0 := by
    by_contra! h
    exact hv (s.separates v fun j => by rw [he,h,zero_smul])
  let c := χ (s.probe j)
  obtain ⟨W,hw⟩ := s.regular j v
  let V : Wave := {
    f := fun z => c⁻¹ * W z
    cont := continuousOn_const.mul W.cont
    invariant := fun i z hz => congrArg (c⁻¹ * ·) (W.invariant i z hz) }
  refine ⟨V,?_⟩
  rw [he] at hw
  filter_upwards [hw,Lp.coeFn_smul c v.val] with z h h'
  have hx : c * v.val z = W z := h'.symm.trans h
  change _ = c⁻¹ * W z
  rw [← hx,inv_mul_cancel_left₀ hj]

def FirstSpectrum (s : Smoothing ι) : Prop :=
  ∀ (v : levelCusp) (χ : ι → ℂ), v ≠ 0 → (∀ i, s.op i v = χ i • v) →
    ∀ W : Wave, ⇑v.val =ᵐ[quotientArea] W.f →
      ∃ (t : ℝ) (A : ℂ), 0 ≤ t ∧
        ∀ y : ℝ, 0 < y → W.coeff 1 y = conj A * (√y:ℂ) * waveK t y

theorem modes (h : s.FirstSpectrum) : Nonempty ModeBasis := by
  refine with_operators s.full (.inr 0) rfl Sum.inr ?_ ?_
  · rintro (_|n) hn
    · omega
    · rfl
  intro v χ hv he
  let ψ : ι → ℂ := fun i => χ (.inl i)
  have he' : ∀ i, s.op i v = ψ i • v := fun i => he (.inl i)
  obtain ⟨W,hw⟩ := s.eigen_wave hv he'
  obtain ⟨t,A,ht,hA⟩ := h v ψ hv he' W hw
  exact ⟨W,t,A,hw,ht,hA⟩

#print axioms eigen_wave
#print axioms modes

end Smoothing
end Joint

end Maass.Kuz
