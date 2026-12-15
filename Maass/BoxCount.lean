import Maass.AvoidZeros

/-!
# Quadratic zero count in the critical strip

Cover the strip by pairs of unit-height windows. Each estimate includes
multiplicities. Overcounting in the intersections only enlarges the bound.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology Metric Maass.Density.Explicit
namespace Maass.Kuz
namespace Growth

variable {L : ℂ → ℂ} {r D : ℝ}

lemma count_union (L : ℂ → ℂ) (s t : Finset ℂ) :
    count L (s ∪ t) ≤ count L s + count L t := by
  unfold count
  exact (Nat.le_add_right _ _).trans_eq
    (Finset.sum_union_inter (f:=analyticOrderNatAt L) (s₁:=s) (s₂:=t))

lemma Control.cover (h : Control L r D) (n : ℕ) :
    ∃ s : Finset ℂ, (∀ z : ℂ, L z = 0 → |z.im| < n → z ∈ s) ∧
      (count L s:ℝ) ≤ 4*D*(n:ℝ)^2 := by
  have hd := h.pos
  induction n with
  | zero =>
    refine ⟨∅,fun z _ hz => False.elim ?_,by simp [count]⟩
    simp at hz
    exact not_lt_of_ge (abs_nonneg _) hz
  | succ n ih =>
    obtain ⟨s,hs,hc⟩ := ih
    obtain ⟨p,hp,hp',_⟩ := h.window n
    obtain ⟨m,hm,hm',_⟩ := h.window (-n)
    rw [abs_neg,Nat.abs_cast] at hm'
    rw [Nat.abs_cast] at hp'
    refine ⟨s ∪ (p ∪ m),?_,?_⟩
    · intro z hz hi
      rw [Nat.cast_succ] at hi
      rcases lt_or_ge |z.im| (n:ℝ) with hsmall|hbig
      · exact Finset.mem_union_left _ (hs z hz hsmall)
      have hstrip := h.strip z hz
      have hx : z.re ∈ Icc (1-2:ℝ) 2 := ⟨by linarith [hstrip.1],by linarith [hstrip.2]⟩
      apply Finset.mem_union_right
      rcases le_total 0 z.im with hsign|hsign
      · rw [abs_of_nonneg hsign] at hbig hi
        exact Finset.mem_union_left _ ((hp z).mpr ⟨closedBall_subset_closedBall (by norm_num)
          (near_edge h.line hx (abs_le.mpr ⟨by linarith,by linarith⟩)),hz⟩)
      · rw [abs_of_nonpos hsign] at hbig hi
        exact Finset.mem_union_right _ ((hm z).mpr ⟨closedBall_subset_closedBall (by norm_num)
          (near_edge h.line hx (abs_le.mpr ⟨by linarith,by linarith⟩)),hz⟩)
    · have hu := (count_union L s (p ∪ m)).trans
        (Nat.add_le_add_left (count_union L p m) _)
      have hu' := Nat.cast_le (α:=ℝ) |>.mpr hu
      push_cast at hu' ⊢
      have hh : √(1+(n:ℝ)) ≤ 1+n := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [Nat.cast_nonneg (α:=ℝ) n]⟩
      have hd' : 0 < D := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hh hd'.le,
        mul_nonneg hd'.le (Nat.cast_nonneg (α:=ℝ) n)]




lemma Control.box (h : Control L r D) (Y : ℝ) :
    ∃ s : Finset ℂ, (∀ z, z ∈ s ↔ L z = 0 ∧ |z.im| ≤ Y) ∧
      (1 ≤ Y → (count L s : ℝ) ≤ 16*D*Y^2) := by
  classical
  obtain ⟨s,hs,hc⟩ := h.cover (⌊Y⌋₊+1)
  let S := s.filter fun z => L z = 0 ∧ |z.im| ≤ Y
  refine ⟨S,fun z => ⟨fun hz => (Finset.mem_filter.mp hz).2, fun hz => ?_⟩, fun hy => ?_⟩
  · exact Finset.mem_filter.mpr ⟨hs z hz.1 (by push_cast; exact hz.2.trans_lt (Nat.lt_floor_add_one Y)),hz⟩
  · have hle : count L S ≤ count L s := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
    refine (Nat.cast_le.mpr hle).trans (hc.trans ?_)
    have hd := h.pos
    push_cast
    calc
      _ ≤ 4*D*(2*Y)^2 := by
        have hp : 0 ≤ D := by linarith
        gcongr
        linarith [Nat.floor_le (show 0 ≤ Y by linarith)]
      _ = _ := by ring

theorem Control.quadratic (h : Control L r D) {ρ : ℕ → ℂ} (q : ZeroList L ρ) :
    q.Quadratic := by
  classical
  refine ⟨16*D,by linarith [h.pos],fun Y hy => ?_⟩
  obtain ⟨S,hs,hc⟩ := h.box Y
  have hm : ∀ j ∈ q.cutoff Y, ρ j ∈ S :=
    fun j hj => (hs _).mpr ⟨q.zero j,(q.mem j Y).mp hj⟩
  have he : (q.cutoff Y).card = count L S := by
    calc
      _ = ∑ _j ∈ q.cutoff Y, (1:ℕ) := by simp
      _ = _ := by
        rw [← Finset.sum_fiberwise_of_maps_to hm]
        exact Finset.sum_congr rfl fun z hz => by
          simpa using q.mult z Y ((hs z).mp hz).2
  rw [he]
  exact hc hy

#print axioms Control.quadratic



abbrev Copies (L : ℂ → ℂ) := Σ z : {z : ℂ // L z = 0}, Fin (analyticOrderNatAt L z.val)

lemma Control.numbering (h : Control L r D) (hi : {z | L z = 0}.Infinite) :
    Nonempty (ℕ ≃ Copies L) := by
  have hc : {z | L z = 0}.Countable := by
    choose s hs _ using fun n : ℕ => h.box n
    refine (Set.countable_iUnion (fun n => (s n).finite_toSet.countable)).mono ?_
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt |z.im|
    exact mem_iUnion.mpr ⟨n,(hs n z).mpr ⟨hz,hn.le⟩⟩
  letI : Countable {z : ℂ // L z = 0} := countable_coe_iff.mpr hc
  letI : Infinite {z : ℂ // L z = 0} := hi.to_subtype
  letI : Infinite (Copies L) := Infinite.of_surjective Sigma.fst fun z =>
    ⟨⟨z,⟨0,order_pos h.entire (h.ne 0) z.property⟩⟩,rfl⟩
  exact nonempty_equiv_of_countable

lemma fiber (hd : Differentiable ℂ L) (e : ℕ ≃ Copies L) (z : ℂ) :
    {j | (e j).1.val = z}.Finite ∧
    {j | (e j).1.val = z}.ncard = analyticOrderNatAt L z := by
  by_cases hz : L z = 0
  · let k : Fin (analyticOrderNatAt L z) → ℕ := fun i => e.symm ⟨⟨z,hz⟩,i⟩
    have hk : Function.Injective k := by
      intro i j hij
      exact eq_of_heq (Sigma.mk.inj (e.symm.injective hij)).2
    have he : {j | (e j).1.val = z} = Set.range k := by
      ext j
      constructor
      · intro hj
        change (e j).1.val = z at hj
        rcases h : e j with ⟨⟨w,hw⟩,i⟩
        rw [h] at hj
        change w = z at hj
        subst w
        exact ⟨i,by apply e.injective; simp [k,h]⟩
      · rintro ⟨i,rfl⟩
        simp [k]
    rw [he,Set.ncard_range_of_injective hk]
    exact ⟨finite_range k,by simp⟩
  · have he : {j | (e j).1.val = z} = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun j hj =>
        hz ((show (e j).1.val = z from hj) ▸ (e j).1.property)
    simp [he,analyticOrderNatAt,(hd.analyticAt z).analyticOrderAt_eq_zero.mpr hz]



/-- A single sequence indexed by the naturals, with each zero repeated
according to the order of vanishing of the completion. -/
theorem Control.enumerate (h : Control L r D) (hi : {z | L z = 0}.Infinite) :
    ∃ (ρ : ℕ → ℂ) (q : ZeroList L ρ), q.Quadratic := by
  classical
  obtain ⟨e⟩ := h.numbering hi
  let ρ := fun j => (e j).1.val
  have hz (j : ℕ) : L (ρ j) = 0 := (e j).1.property
  have hf (Y : ℝ) : {j | |(ρ j).im| ≤ Y}.Finite := by
    obtain ⟨S,hs,_⟩ := h.box Y
    refine Set.Finite.of_finite_fibers ρ (S.finite_toSet.subset ?_) ?_
    · rintro _ ⟨j,hj,rfl⟩
      exact (hs _).mpr ⟨hz j,hj⟩
    · exact fun z _ => (fiber h.entire e z).1.subset inter_subset_right
  let A := fun Y => (hf Y).toFinset
  have hm (j : ℕ) (Y : ℝ) : j ∈ A Y ↔ |(ρ j).im| ≤ Y := (hf Y).mem_toFinset
  suffices hq : Nonempty (ZeroList L ρ) by
    obtain ⟨q⟩ := hq
    exact ⟨ρ,q,h.quadratic q⟩
  refine ⟨⟨h.entire,h.strip,hz,A,hm,fun z Y hy => ?_⟩⟩
  have he : ↑((A Y).filter fun j => ρ j = z) = {j | ρ j = z} := by
    ext j
    simp only [Finset.mem_coe,Finset.mem_filter,hm,Set.mem_setOf_eq]
    exact ⟨And.right,fun hj => ⟨hj.symm ▸ hy,hj⟩⟩
  rw [← Set.ncard_coe_finset,he]
  exact (fiber h.entire e z).2

#print axioms Control.enumerate

end Growth

end Maass.Kuz
