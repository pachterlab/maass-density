import Maass.Unfold
import Maass.TracePowers

/-!
# Geometric expansion on the strip

The second height integral introduces a common cutoff on the modulus.
In particular, there is no conditional rearrangement over moduli here.
The normalization is for P_n / √n paired against P_1.
-/

noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
namespace Maass.Kuz
open Maass.Density

/-- A compactly supported positive-height test function. -/
structure Test where
  f : ℝ → ℂ
  cut : Cutoff f
  bounded : ∃ B : ℝ, ∀ x > B, f x = 0

instance : CoeFun Test (fun _ => ℝ → ℂ) := ⟨Test.f⟩

variable (G F : Test)

lemma radial_cont (r : ℝ) : ContinuousOn (radial F r) (Set.Ioi 0) := by
  obtain ⟨a,ha,h⟩ := F.cut.small
  refine continuousOn_integral_of_compact_support (f := orbital F r)
    (isCompact_Icc (a := -(|r|/a)) (b := |r|/a)) ?_ ?_
  · have hf := F.cut.cont
    have hd : ContinuousOn (fun p : ℝ × ℝ => -(r:ℂ)/point p.2 p.1)
        (Set.Ioi 0 ×ˢ Set.univ) :=
      continuousOn_const.div (by unfold point; fun_prop) fun p hp => point_ne p.2 hp.1
    unfold Function.uncurry orbital e
    fun_prop
  · intro y x hy hx
    by_contra hn
    exact hx (abs_le.mp (orb_bound F ha h hy hn).1)

def dual (y : ℝ) : ℂ := conj (G y) / (y:ℂ)^2

lemma dual_integrable {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Ioi 0)) :
    IntegrableOn (fun y => dual G y * f y) (Set.Ioi 0) := by
  obtain ⟨a,ha,h⟩ := G.cut.small
  obtain ⟨B,hB⟩ := G.bounded
  have hi : ContinuousOn (fun y => dual G y * f y) (Set.Icc a B) := by
    refine ContinuousOn.mul ?_ (hf.mono fun x hx => ha.trans_le hx.1)
    have hg := G.cut.cont
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun y hy =>
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ha.trans_le hy.1).ne'))
  refine (hi.integrableOn_compact isCompact_Icc).of_forall_diff_eq_zero measurableSet_Ioi ?_
  intro y hy
  have hv : G y = 0 := by
    by_cases hs : y < a
    · exact h y hs
    exact hB y (lt_of_not_ge fun ht => hy.2 ⟨le_of_not_gt hs,ht⟩)
  simp [dual,hv]

def direct : ℂ := ∫ y in Set.Ioi (0:ℝ), dual G y * F y

def orbitalPair (r : ℝ) : ℂ :=
  (∫ y in Set.Ioi (0:ℝ), dual G y * radial F r y) / (√r:ℂ)

def strip (n : ℕ) : ℂ :=
  (∫ y in Set.Ioi (0:ℝ), dual G y * coeff (poincare F n) y) / (√(n:ℝ):ℂ)

def geomTerm (n m : ℕ) := kl n (m+1) * orbitalPair G F (radiusSq n (m+1))

lemma geomTerm_eq (n m : ℕ) :
    geomTerm G F n m =
    Maass.Kloosterman.K (1:ZMod (m+1)) n *
      (∫ y in Set.Ioi (0:ℝ), dual G y * radial F (radiusSq n (m+1)) y) /
        (√(n:ℝ):ℂ) := by
  unfold geomTerm kl Maass.Kloosterman.normalized orbitalPair
  rw [dif_neg (Nat.succ_ne_zero m)]
  have hr : √(radiusSq n (m+1)) = √(n:ℝ) / (↑(m+1:ℕ):ℝ) := by
    rw [radiusSq,sqrt_div (by positivity),sqrt_sq (by positivity)]
  rw [hr,Complex.ofReal_div,Complex.ofReal_natCast,div_div_eq_mul_div]
  have hn : ((m+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [← mul_div_assoc,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ hn]


theorem geometric (n : ℕ) :
    Summable (geomTerm G F n) ∧
    strip G F n = (if n = 1 then direct G F else 0) + ∑' m, geomTerm G F n m := by
  obtain ⟨b,hb,h⟩ := G.cut.small
  obtain ⟨N,hN,hc⟩ := first_coeff F n F.cut hb
  let A (m : ℕ) := Maass.Kloosterman.K (1:ZMod (m+1)) n
  let D (y : ℝ) := dual G y * (if n = 1 then F y else 0)
  let L (m : ℕ) (y : ℝ) := dual G y * radial F (radiusSq n (m+1)) y
  have hz (y : ℝ) (hy : y < b) : dual G y = 0 := by simp [dual,h y hy]
  have htail (m : ℕ) (hm : m ∉ range N) : geomTerm G F n m = 0 := by
    have hl : L m = 0 := by
      ext1 y
      by_cases hy : y < b
      · simp [L,hz y hy]
      simp [L,hN m (by simpa using hm) _ (le_of_not_gt hy)]
    rw [geomTerm_eq]
    change A m * (∫ y in Set.Ioi (0:ℝ), L m y) / _ = 0
    simp [hl]
  refine ⟨summable_of_ne_finset_zero htail,?_⟩
  have hd : IntegrableOn D (Set.Ioi 0) := by
    apply dual_integrable
    split_ifs
    · exact F.cut.cont.continuousOn
    exact continuousOn_const
  have hl (m : ℕ) (_ : m ∈ range N) :
      Integrable (fun y => A m * L m y) (volume.restrict (Set.Ioi 0)) :=
    (dual_integrable G (radial_cont F _)).const_mul _
  have hu (y : ℝ) : dual G y * coeff (poincare F n) y =
      D y + ∑ m ∈ range N, A m * L m y := by
    by_cases hy : y < b
    · simp [D,L,hz y hy]
    rw [hc y (le_of_not_gt hy),mul_add,mul_sum]
    exact congrArg (D y + ·) (sum_congr rfl fun m _ => mul_left_comm _ _ _)
  rw [tsum_eq_sum htail,strip]
  simp_rw [hu]
  rw [integral_add hd (integrable_finset_sum _ hl),integral_finset_sum _ hl,add_div,sum_div]
  congr 1
  · by_cases hn : n = 1
    · simp [D,hn,direct]
    simp [D,hn]
  · refine sum_congr rfl (fun m _ => ?_)
    erw [integral_const_mul,geomTerm_eq]
    rfl

#print axioms geometric

end Maass.Kuz
