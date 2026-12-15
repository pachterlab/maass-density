import Maass.PacketTrace

/-!
# Automorphy and unfolding of incomplete Eisenstein series

On every box bounded away from the real axis the sum is locally finite.
This gives a continuous representative on the upper half-plane and lets
us unfold both pairings into ordinary integrals of Fourier coefficients.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ComplexConjugate UpperHalfPlane
namespace Maass.Kuz

variable (F : Test)

/-- Height data after a nontrivial translate, with the rational shift removed. -/
def arcHeight (c : ℕ) (y x : ℝ) :=
  F (-(radiusSq 1 c:ℂ)/point x y).im

lemma term_arc (m : ℕ) (u : (ZMod (m+1))ˣ) (k : ℤ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    incompleteTerm F (y,x) (.inr ⟨m,u,k⟩) =
      arcHeight F (m+1) y (x+k+u.val.val/((m+1:ℕ):ℝ)) := by
  have he := congrArg Complex.im (scaled_frac 1 u k x hy)
  simp only [Nat.cast_one,one_mul,Complex.add_im,Complex.ofReal_im,zero_add] at he
  exact congrArg F.f he

lemma arc_bounds {a : ℝ} (ha : 0 < a) (hf : ∀ x < a, F x = 0)
    {c : ℕ} {y x : ℝ} (hy : 0 < y) (hn : arcHeight F c y x ≠ 0) :
    |x| ≤ radiusSq 1 c/a ∧ y ≤ radiusSq 1 c/a := by
  have he : orbital F (radiusSq 1 c) y x ≠ 0 := mul_ne_zero hn (Complex.exp_ne_zero _)
  have hb := orb_bound F ha hf hy he
  rwa [abs_of_nonneg (show 0 ≤ radiusSq 1 c by unfold radiusSq; positivity)] at hb

lemma arc_vanish {b : ℝ} (hb : 0 < b) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ y ≥ b, ∀ x, arcHeight F (m+1) y x = 0 := by
  obtain ⟨a,ha,h⟩ := F.cut.small
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(b*a))
  refine ⟨N,fun m hm y hy x => ?_⟩
  by_contra hn
  have hle := hy.trans (arc_bounds F ha h (hb.trans_le hy) hn).2
  unfold radiusSq at hle
  rw [le_div_iff₀ ha,le_div_iff₀ (by positivity),
    mul_comm,← le_div_iff₀ (by positivity : 0 < b*a)] at hle
  have h1 : (N:ℝ) ≤ m := by exact_mod_cast hm
  push_cast at hle
  nlinarith [hN.trans_le h1]

lemma incomplete_box {b : ℝ} (hb : 0 < b) (X : ℝ) :
    ∃ S : Finset Cell, ∀ z : Plane, b ≤ z.1 → |z.2| ≤ X →
      ∀ i, incompleteTerm F z i ≠ 0 → i ∈ S := by
  classical
  obtain ⟨a,ha,hf⟩ := F.cut.small
  obtain ⟨M,hM⟩ := arc_vanish F hb
  obtain ⟨N,hN⟩ := exists_nat_gt (1/a+X+1)
  let S : Finset Positive := (Finset.range M).sigma fun m =>
    (Finset.univ : Finset (ZMod (m+1))ˣ) ×ˢ Finset.Icc (-(N:ℤ)) (N:ℤ)
  refine ⟨insert (.inl ()) (S.image Sum.inr),?_⟩
  rintro ⟨y,x⟩ hy hx (⟨⟩|⟨m,u,k⟩) h
  · exact Finset.mem_insert_self _ _
  change b ≤ y at hy
  change |x| ≤ X at hx
  rw [term_arc F m u k x (hb.trans_le hy)] at h
  refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem Sum.inr ?_)
  refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
    (lt_of_not_ge fun hm => h (hM m hm y hy _)), Finset.mem_product.mpr
      ⟨Finset.mem_univ _,Finset.mem_Icc.mpr ?_⟩⟩
  have hk := (arc_bounds F ha hf (hb.trans_le hy) h).1
  have hc : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by simp
  have hle := div_le_div_of_nonneg_right
    (div_le_self (show (0:ℝ) ≤ 1 by norm_num) (one_le_pow₀ (n := 2) hc)) ha.le
  have hu : (u.val.val:ℝ)/((m+1:ℕ):ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast (ZMod.val_lt u.val).le)
  simp only [radiusSq,Nat.cast_one] at hk
  have ht : -(N:ℝ) ≤ (k:ℝ) ∧ (k:ℝ) ≤ N := by
    obtain ⟨hl,hr⟩ := abs_le.mp (hk.trans hle)
    constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,
      show (0:ℝ) ≤ u.val.val/((m+1:ℕ):ℝ) by positivity]
  exact_mod_cast ht



lemma incompleteTerm_cont (i : Cell) :
    ContinuousOn (fun z : Plane => incompleteTerm F z i) (Ioi 0 ×ˢ univ) := by
  have hf := F.cut.cont
  rcases i with ⟨⟩|⟨m,u,k⟩
  · simpa [incompleteTerm,chart,mat,frac,point] using
      (hf.comp (continuous_fst : Continuous (Prod.fst : Plane → ℝ))).continuousOn
        (s := Ioi (0:ℝ) ×ˢ (univ : Set ℝ))
  let t : ℝ := u.val.val/((m+1:ℕ):ℝ)
  refine ContinuousOn.congr (f := fun z : Plane => arcHeight F (m+1) z.1 (z.2+k+t)) ?_
    fun z hz => term_arc F m u k z.2 hz.1
  have hd : ContinuousOn (fun z : Plane =>
      -(radiusSq 1 (m+1):ℂ) / point (z.2+k+t) z.1) (Ioi 0 ×ˢ univ) :=
    continuousOn_const.div (by unfold point; fun_prop) fun z hz => point_ne _ hz.1
  exact hf.comp_continuousOn (Complex.continuous_im.comp_continuousOn hd)

theorem incompleteFn_cont : ContinuousOn (incompleteFn F) (Ioi 0 ×ˢ univ) := by
  intro z hz
  have hy : 0 < z.1 := hz.1
  obtain ⟨S,hS⟩ := incomplete_box F (half_pos hy) (|z.2|+1)
  have hs := continuousOn_finset_sum S (fun i _ => incompleteTerm_cont F i)
  apply ContinuousAt.continuousWithinAt
  refine (hs.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hz)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (half_lt_self hy)),
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |z.2|))] with w hw hx
  exact tsum_eq_sum fun i hi => by
    by_contra hn
    exact hi (hS w (le_of_lt hw) (le_of_lt hx) i hn)

lemma incomplete_automorphic (g : Gamma) (z : ℍ) :
    incompleteFn F (xy (g • z)) = incompleteFn F (xy z) := by
  rw [incompleteFn,incompleteFn,← (perm g).tsum_eq (incompleteTerm F (xy z))]
  apply tsum_congr
  intro i
  simp only [incompleteTerm,chart,point_xy,frac_eq,← SemigroupAction.mul_smul]
  exact congrArg F.f (rel_im (index_rel (mat i*g)) z)

def incompleteWave : Wave where
  f := incompleteFn F
  cont := incompleteFn_cont F
  invariant i z hz := by
    let w : ℍ := ⟨point z.2 z.1,by simpa using hz⟩
    have he : xy w = z := by simp [xy,w]
    rw [← he,chart_xy,incomplete_automorphic]

lemma incomplete_probe (v : Surface) :
    ⟪incomplete F,v⟫_ℂ = probe (incompleteWave F) v := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(incomplete_mem F).coeFn_toLp] with z hz
  rw [RCLike.inner_apply,incomplete,hz]
  rfl

theorem incomplete_inner (G : Test) :
    ⟪incomplete F,incomplete G⟫_ℂ =
      ∫ y in Ioi (0:ℝ), G y * (incompleteWave F).coeff 0 y / (y:ℂ)^2 := by
  rw [incomplete_probe,unfold_incomplete]

theorem incomplete_vector (G : Test) {n : ℕ} (hn : 0 < n) :
    ⟪incomplete F,vector G hn⟫_ℂ =
      (∫ y in Ioi (0:ℝ), G (n*y) * (incompleteWave F).coeff n y / (y:ℂ)^2) /
        (√(n:ℝ):ℂ) := by
  rw [incomplete_probe,unfold_wave]

#print axioms incomplete_inner
#print axioms incomplete_vector

end Maass.Kuz
