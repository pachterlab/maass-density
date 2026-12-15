import Maass.IncompleteWave

/-!
# The geometric Fourier expansion of an incomplete Eisenstein series

The modulus c contributes the Ramanujan sum at n times a Fourier integral
over the real line. At height y ≥ b > 0 only finitely many moduli occur.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Maass.Kuz

variable (F : Test) (n : ℕ) {c : ℕ} [NeZero c]

def arcMode (c : ℕ) (y x : ℝ) := e (n*x) * conj (arcHeight F c y x)

def ramPhase (u : (ZMod c)ˣ) := e (-(n:ℝ)*(u.val.val/(c:ℝ)))

def ramSum (c : ℕ) [NeZero c] : ℂ := ∑ u : (ZMod c)ˣ, ramPhase n u

lemma ramPhase_eq (u : (ZMod c)ˣ) :
    ramPhase n u = ZMod.stdAddChar (u.val * (-(n:ZMod c))) := by
  let j : ℤ := -(n:ℤ) * u.val.val
  have h : u.val * (-(n:ZMod c)) = (j:ZMod c) := by simp [j,mul_comm]
  rw [ramPhase,h,ZMod.stdAddChar_coe,e]
  dsimp only [j]
  push_cast
  ring_nf

theorem ramSum_zero : ramSum 0 c = (Nat.totient c:ℂ) := by
  simp [ramSum,ramPhase,e,ZMod.card_units_eq_totient]

omit [NeZero c] in
lemma arcMode_bound {a : ℝ} (ha : 0 < a) (hf : ∀ x < a, F x = 0)
    {y x : ℝ} (hy : 0 < y) (hn : arcMode F n c y x ≠ 0) :
    |x| ≤ radiusSq 1 c/a :=
  (arc_bounds F ha hf hy (fun h => hn (by simp [arcMode,h]))).1

omit [NeZero c] in
lemma arcMode_int {y : ℝ} (hy : 0 < y) : Integrable (arcMode F n c y) := by
  obtain ⟨a,ha,hf⟩ := F.cut.small
  apply Continuous.integrable_of_hasCompactSupport
  · have hh := F.cut.cont
    have hd : Continuous (fun x => -(radiusSq 1 c:ℂ) / point x y) :=
      continuous_const.div (by unfold point; fun_prop) fun x => point_ne _ hy
    unfold arcMode arcHeight e
    fun_prop
  · exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(radiusSq 1 c/a)) (b := radiusSq 1 c/a))
      fun _ hx => abs_le.mp (arcMode_bound F n ha hf hy hx)

omit [NeZero c] in
lemma arcPeriod_int (t : ℝ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => ∑' k : ℤ, arcMode F n c y (x + k + t)) (Set.Ioc 0 1) := by
  obtain ⟨a,ha,h⟩ := F.cut.small
  obtain ⟨N,hN⟩ := exists_nat_gt (radiusSq 1 c/a + |t| + 1)
  let s := Icc (-(N:ℤ)) (N:ℤ)
  let f (k : ℤ) (x : ℝ) := arcMode F n c y (x+k+t)
  have hi (k : ℤ) (_ : k ∈ s) : Integrable (f k) (volume.restrict (Set.Ioc 0 1)) :=
    (((arcMode_int F n hy).comp_add_right t).comp_add_right (k:ℝ)).integrableOn
  apply (integrable_finset_sum s hi).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  refine (tsum_eq_sum (s := s) (fun k hk => ?_)).symm
  by_contra hne
  obtain ⟨hl,hu⟩ := abs_le.mp (arcMode_bound F n ha h hy hne)
  have h' : -(N:ℝ) ≤ (k:ℝ) ∧ (k:ℝ) ≤ N := by
    constructor <;> linarith [hx.1,hx.2,le_abs_self t,neg_le_abs t]
  exact hk (mem_Icc.mpr (by exact_mod_cast h'))

def arcShell (c : ℕ) [NeZero c] (y x : ℝ) :=
  ∑ u : (ZMod c)ˣ, ramPhase n u *
    ∑' k : ℤ, arcMode F n c y (x+k+u.val.val/(c:ℝ))

theorem arcShell_fourier {y : ℝ} (hy : 0 < y) :
    IntegrableOn (arcShell F n c y) (Set.Ioc 0 1) ∧
    (∫ x in Set.Ioc (0:ℝ) 1, arcShell F n c y x) =
      ramSum n c * ∫ x, arcMode F n c y x := by
  let f (u : (ZMod c)ˣ) (x : ℝ) := ramPhase n u *
    ∑' k : ℤ, arcMode F n c y (x+k+u.val.val/(c:ℝ))
  have hi (u : (ZMod c)ˣ) (_ : u ∈ univ) :
      Integrable (f u) (volume.restrict (Set.Ioc 0 1)) :=
    (arcPeriod_int F n _ hy).const_mul _
  refine ⟨integrable_finset_sum _ hi,?_⟩
  unfold arcShell
  rw [integral_finset_sum _ hi,ramSum,sum_mul]
  refine sum_congr rfl (fun u _ => ?_)
  dsimp only [f]
  erw [integral_const_mul,period _ (arcMode_int F n hy)]



omit [NeZero c] in
lemma arcShift (u : (ZMod c)ˣ) (k : ℤ) (x y : ℝ) :
    e (n*x) * conj (arcHeight F c y (x+k+u.val.val/(c:ℝ))) =
      ramPhase n u * arcMode F n c y (x+k+u.val.val/(c:ℝ)) := by
  unfold ramPhase arcMode
  rw [← mul_assoc,← e_add,show -(n:ℝ)*(u.val.val/(c:ℝ)) +
    n*(x+k+u.val.val/(c:ℝ)) = n*(x+k) by ring,e_shift]

lemma arc_decomposition (x : ℝ) {y : ℝ} (hy : 0 < y) :
    e (n*x) * conj (incompleteWave F (y,x)) =
      e (n*x) * conj (F y) + ∑' m, arcShell F n (m+1) y x := by
  let f := incompleteTerm F (y,x)
  obtain ⟨S,hS⟩ := incomplete_box F hy |x|
  have ht : Summable f := summable_of_ne_finset_zero (s := S)
    fun i hi => by_contra fun h => hi (hS (y,x) le_rfl le_rfl i h)
  have hs : Summable (f ∘ (Sum.inr : Positive → Cell)) :=
    ht.comp_injective Sum.inr_injective
  change e (n*x) * conj (∑' i : Cell, f i) = _
  rw [Summable.tsum_sum (f := f) ((hasSum_fintype _).summable) hs,tsum_fintype,
    Fintype.sum_unique,map_add,mul_add]
  have h0 : f (.inl ()) = F y := by simp [f,incompleteTerm,chart,mat,frac,point]
  rw [h0]
  congr 1
  change e (n*x) * conj (∑' p : Positive, (f ∘ Sum.inr) p) = _
  rw [hs.tsum_sigma,Complex.conj_tsum,← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [(hs.sigma_factor m).tsum_prod,tsum_fintype,map_sum,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Complex.conj_tsum,← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [Function.comp_apply,f,term_arc F m u k x hy]
  exact arcShift F n u k x y

lemma arc_diagonal (y : ℝ) :
    IntegrableOn (fun x : ℝ => e (n*x)*conj (F y)) (Set.Ioc 0 1) ∧
    (∫ x in Set.Ioc (0:ℝ) 1, e (n*x)*conj (F y)) = if n = 0 then conj (F y) else 0 := by
  let z : ℂ := (n:ℂ) * (2*π*Complex.I)
  have hh (x : ℝ) : e (n*x) = Complex.exp (z*x) := by
    unfold e z
    push_cast
    ring_nf
  simp_rw [hh]
  refine ⟨(show Continuous (fun x : ℝ => Complex.exp (z*x)*conj (F y)) by
    fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self,?_⟩
  split_ifs with h
  · subst n
    simp [z,Real.volume_real_Ioc]
  · have hn : z ≠ 0 := by
      unfold z
      exact mul_ne_zero (by exact_mod_cast h) (mul_ne_zero
        (by exact_mod_cast (show 2*π ≠ 0 by positivity)) Complex.I_ne_zero)
    erw [integral_mul_const,← intervalIntegral.integral_of_le zero_le_one,
      integral_exp_mul_complex hn]
    have hz : Complex.exp z = 1 := by
      simp [z,Complex.exp_nat_mul_two_pi_mul_I]
    simp [hz]

theorem incomplete_fourier {b : ℝ} (hb : 0 < b) :
    ∃ N : ℕ, (∀ m ≥ N, ∀ y ≥ b, ∀ x, arcMode F n (m+1) y x = 0) ∧
      ∀ y ≥ b, (incompleteWave F).coeff n y =
        (if n = 0 then conj (F y) else 0) +
        ∑ m ∈ range N, ramSum n (m+1) * ∫ x, arcMode F n (m+1) y x := by
  obtain ⟨N,hN⟩ := arc_vanish F hb
  have hv : ∀ m ≥ N, ∀ y ≥ b, ∀ x, arcMode F n (m+1) y x = 0 :=
    fun m hm y hy x => by simp [arcMode,hN m hm y hy]
  refine ⟨N,hv,fun y hy => ?_⟩
  have h (x : ℝ) : e (n*x) * conj (incompleteWave F (y,x)) =
      e (n*x) * conj (F y) + ∑ m ∈ range N, arcShell F n (m+1) y x := by
    rw [arc_decomposition F n x (hb.trans_le hy)]
    refine congrArg (_ + ·) (tsum_eq_sum fun m hm => ?_)
    simp [arcShell,hv m (by simpa using hm) y hy]
  have hi (m : ℕ) (_ : m ∈ range N) :
      Integrable (arcShell F n (m+1) y) (volume.restrict (Set.Ioc 0 1)) :=
    (arcShell_fourier F n (hb.trans_le hy)).1
  unfold Wave.coeff
  simp_rw [h]
  rw [integral_add (arc_diagonal F n y).1 (integrable_finset_sum _ hi),
    (arc_diagonal F n y).2,integral_finset_sum _ hi]
  exact congrArg (_ + ·) (sum_congr rfl fun m _ =>
    (arcShell_fourier F n (hb.trans_le hy)).2)

#print axioms incomplete_fourier

end Maass.Kuz
