import Mathlib

/-!
# An elementary bound for normalized Kloosterman sums

A fourth moment over both frequencies counts collisions on the modular
hyperbola. We retain all moduli, including powers of two, by keeping one
extra bit in the parametrization. This suffices for the kernel with exponent
15/16 at the origin.
-/

noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped ComplexConjugate
namespace Maass.Kloosterman

lemma local_factor :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ p k : ℕ, 2 ≤ p →
      (k+1)^6 ≤ (if p < 64 then C else 1) * p^k := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 6 (show (1:ℝ) < 2 by norm_num)).eventually
      (gt_mem_nhds zero_lt_one))
  refine ⟨(N+1)^6+2,by omega, fun p k hp => ?_⟩
  split
  · by_cases h : N ≤ k+1
    · have he : (k+1)^6 ≤ 2^(k+1) := by
        have hh := (div_lt_one (by positivity : (0:ℝ) < 2^(k+1))).mp (hN _ h)
        exact_mod_cast hh.le
      refine he.trans ?_
      rw [pow_succ']
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hp _)
    · exact (Nat.pow_le_pow_left (by omega : k+1 ≤ N+1) 6).trans
        ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  · rename_i h
    rw [one_mul]
    have he : k+1 ≤ 2^k := Nat.lt_two_pow_self
    refine (Nat.pow_le_pow_left he 6).trans ?_
    rw [← pow_mul,mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num; omega) _

lemma divisor_bound :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n : ℕ, 0 < n → n.divisors.card^6 ≤ B*n := by
  obtain ⟨C,hc,h⟩ := local_factor
  refine ⟨C^64,one_le_pow₀ hc,fun n hn => ?_⟩
  let f (p : ℕ) := if p < 64 then C else 1
  have hf : ∏ p ∈ n.primeFactors, f p ≤ C^64 := by
    rw [show (∏ p ∈ n.primeFactors, f p) = C^((n.primeFactors.filter (· < 64)).card) by
      simp [f,← prod_filter]]
    apply pow_le_pow_right₀ hc
    exact (card_le_card (show n.primeFactors.filter (· < 64) ⊆ range 64 from fun _ hp =>
      mem_range.mpr (mem_filter.mp hp).2)).trans (card_range _).le
  rw [Nat.card_divisors hn.ne',← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (f p * p ^ n.factorization p) :=
      prod_le_prod' fun p hp => h p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ _ := by rw [prod_mul_distrib,← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hn.ne']
                exact Nat.mul_le_mul_right n hf

lemma totient_bound (n : ℕ) (hn : 0 < n) :
    n ≤ n.divisors.card * n.totient := by
  calc
    _ = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _ ∈ n.divisors, n.totient := sum_le_sum fun d hd =>
      Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp


variable {n : ℕ} [NeZero n]

def multiples (n d : ℕ) [NeZero n] := univ.filter (fun x : ZMod n => d ∣ x.val)

lemma multiples_card {d : ℕ} (hd : d ∣ n) : (multiples n d).card ≤ n / d := by
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  rw [← card_range (n / d)]
  apply card_le_card_of_injOn (fun x => x.val / d)
  · intro x _
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul hp, Nat.div_mul_cancel hd]
    exact x.val_lt
  · intro x hx y hy he
    apply ZMod.val_injective n
    dsimp at he
    rw [← Nat.div_mul_cancel (mem_filter.mp hx).2,← Nat.div_mul_cancel (mem_filter.mp hy).2,he]

def box (n d e : ℕ) [NeZero n] :=
  multiples n d ×ˢ multiples n e ×ˢ multiples n (n/d/e)

lemma box_card {d e : ℕ} (hd : d ∣ n) (he : e ∣ n/d) :
    (box n d e).card ≤ n^2 := by
  let f := n/d/e
  have h : n = d*(e*f) := by unfold f; rw [Nat.mul_div_cancel' he,Nat.mul_div_cancel' hd]
  have hp : 0 < n := NeZero.pos n
  have hd' : 0 < d := Nat.pos_of_dvd_of_pos hd hp
  have he' : 0 < e := Nat.pos_of_dvd_of_pos he (Nat.div_pos (Nat.le_of_dvd hp hd) hd')
  have hf' : 0 < f := by
    by_contra! h0
    have hf0 : f = 0 := Nat.eq_zero_of_le_zero h0
    rw [hf0,mul_zero,mul_zero] at h
    omega
  have hen : e ∣ n := ⟨d*f,by rw [h]; ring⟩
  have hfn : f ∣ n := ⟨d*e,by rw [h]; ring⟩
  unfold box
  rw [card_product,card_product]
  refine (Nat.mul_le_mul (multiples_card hd)
    (Nat.mul_le_mul (multiples_card hen) (multiples_card hfn))).trans ?_
  have h1 : n/d = e*f := by rw [h,Nat.mul_div_cancel_left _ hd']
  have h2 : n/e = d*f := by rw [show n = e*(d*f) by rw [h]; ring, Nat.mul_div_cancel_left _ he']
  have h3 : n/f = d*e := by rw [show n = f*(d*e) by rw [h]; ring, Nat.mul_div_cancel_left _ hf']
  rw [h1,h2,h3,h]
  exact le_of_eq (by ring)

def cover (n : ℕ) [NeZero n] :=
  n.divisors.biUnion fun d => (n/d).divisors.biUnion fun e => box n d e

lemma cover_card (n : ℕ) [NeZero n] : (cover n).card ≤ n.divisors.card^2 * n^2 := by
  unfold cover
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ n.divisors, n.divisors.card * n^2 := by
      apply sum_le_sum
      intro d hd
      have hdn := (Nat.mem_divisors.mp hd).1
      have hs : (n/d).divisors ⊆ n.divisors := by
        intro i hi
        exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hi).1
          (Nat.div_dvd_of_dvd hdn),NeZero.ne n⟩
      refine card_biUnion_le.trans ?_
      refine (sum_le_sum (fun e he => box_card hdn (Nat.mem_divisors.mp he).1)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card hs)
    _ = _ := by simp [sq,mul_assoc]

lemma mem_cover (a b c : ZMod n) (h : a*b*c = 0) : (a,b,c) ∈ cover n := by
  have hd : n ∣ a.val * (b.val * c.val) := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_mul]
    simpa [mul_assoc] using h
  obtain ⟨d,q,hda,hq,heq⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨e,f,heb,hfc,hqf⟩ := exists_dvd_and_dvd_of_dvd_mul hq
  have hdn : d ∣ n := ⟨q,heq⟩
  have hd' := Nat.pos_of_dvd_of_pos hdn (NeZero.pos n)
  have hq' : q ≠ 0 := fun he => NeZero.ne n (by rw [heq,he,mul_zero])
  have he' : 0 < e := Nat.pos_of_dvd_of_pos (show e ∣ q from ⟨f,hqf⟩) (Nat.pos_of_ne_zero hq')
  apply mem_biUnion.mpr
  refine ⟨d,Nat.mem_divisors.mpr ⟨hdn,NeZero.ne _⟩, mem_biUnion.mpr ⟨e,?_,?_⟩⟩
  · rw [show n/d=q by rw [heq,Nat.mul_div_cancel_left _ hd']]
    exact Nat.mem_divisors.mpr ⟨⟨f,hqf⟩,hq'⟩
  · have he : n/d/e = f := by rw [heq,Nat.mul_div_cancel_left _ hd',hqf,Nat.mul_div_cancel_left _ he']
    simp [box,multiples,he,hda,heb,hfc]


abbrev Pair (n : ℕ) := (ZMod n)ˣ × (ZMod n)ˣ
abbrev Quad (n : ℕ) := Pair n × Pair n

def L (x : Pair n) : ZMod n := x.1.val + x.2.val
def R (x : Pair n) : ZMod n := (x.1⁻¹).val + (x.2⁻¹).val

omit [NeZero n] in
lemma inv_sum (x : Pair n) : R x * (x.1.val*x.2.val) = L x := by
  unfold L R
  rw [add_mul,← mul_assoc,Units.inv_mul,one_mul,
    mul_left_comm (x.2⁻¹).val,Units.inv_mul,mul_one,add_comm]

def collisions (n : ℕ) [NeZero n] :=
  univ.filter fun q : Quad n => L q.1 = L q.2 ∧ R q.1 = R q.2

def code (q : Quad n) :=
  ((L q.1,q.1.1.val - q.2.1.val,q.1.2.val - q.2.1.val), (2*q.2.1.val.val)/n)

lemma code_mem {q : Quad n} (h : q ∈ collisions n) : code q ∈ cover n ×ˢ range 2 := by
  obtain ⟨hl,hr⟩ := (mem_filter.mp h).2
  apply mem_product.mpr
  constructor
  · apply mem_cover
    have h1 := inv_sum q.1
    have h2 := inv_sum q.2
    rw [← hr,← hl] at h2
    have ht : L q.1 * (q.1.1.val*q.1.2.val - q.2.1.val*q.2.2.val) = 0 := by
      rw [mul_sub]
      nth_rw 1 [← h2]
      rw [← h1]
      ring
    have h3 : q.2.2.val = q.1.1.val + q.1.2.val - q.2.1.val := by
      change _ = L q.1 - _
      rw [hl,L,add_sub_cancel_left]
    rw [h3] at ht
    convert ht using 1
    ring
  · simp only [code,mem_range]
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos n)]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by norm_num)

lemma collision_card (n : ℕ) [NeZero n] :
    (collisions n).card ≤ n.divisors.card^2 * n^2 * 2 := by
  refine le_trans ?_ (Nat.mul_le_mul_right 2 (cover_card n))
  rw [show (cover n).card * 2 = (cover n ×ˢ range 2).card by simp]
  apply card_le_card_of_injOn code (fun _ h => code_mem h)
  intro q hq r hr he
  obtain ⟨hq',_⟩ := (mem_filter.mp hq).2
  obtain ⟨hr',_⟩ := (mem_filter.mp hr).2
  simp only [code,Prod.mk.injEq] at he
  obtain ⟨⟨hl,ha,hb⟩,hi⟩ := he
  have hu : 2*q.2.1.val = 2*r.2.1.val := by
    unfold L at hl
    linear_combination hl - ha - hb
  have hv : q.2.1 = r.2.1 := by
    apply Units.ext
    apply ZMod.val_injective n
    have hmod := congrArg ZMod.val hu
    simp only [two_mul,ZMod.val_add] at hmod
    have hqv := Nat.mod_add_div (2*q.2.1.val.val) n
    have hrv := Nat.mod_add_div (2*r.2.1.val.val) n
    rw [hi] at hqv
    simp only [two_mul] at hqv hrv
    omega
  rw [hv] at ha hb
  have hx := sub_left_inj.mp ha
  have hy := sub_left_inj.mp hb
  have hw : q.2.2 = r.2.2 := by
    have h := hq'.symm.trans (hl.trans hr')
    rw [L,L,hv] at h
    exact Units.ext (add_left_cancel h)
  exact Prod.ext (Prod.ext (Units.ext hx) (Units.ext hy)) (Prod.ext hv hw)


open ZMod AddChar

def K (a b : ZMod n) : ℂ :=
  ∑ x : (ZMod n)ˣ, stdAddChar (x.val*a + (x⁻¹).val*b)

lemma square_K (a b : ZMod n) :
    K a b ^ 2 = ∑ x : Pair n, stdAddChar (L x*a + R x*b) := by
  rw [sq,K,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← map_add_eq_mul]
  congr 1
  unfold L R
  ring

lemma pow_four (a b : ZMod n) :
    (↑(‖K a b‖^4):ℂ) =
      ∑ q : Quad n, stdAddChar ((L q.1 - L q.2)*a + (R q.1 - R q.2)*b) := by
  have h : (↑(‖K a b‖^4):ℂ) = K a b ^ 2 * conj (K a b ^ 2) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow]
    ring_nf
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [h,square_K,map_sum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← map_neg_eq_conj,← map_add_eq_mul]
  congr 1
  ring

lemma orthogonal (t : ZMod n) :
    ∑ a : ZMod n, stdAddChar (t*a) = if t = 0 then (n:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n h)

lemma fourth_moment (n : ℕ) [NeZero n] :
    ∑ p : ZMod n × ZMod n, ‖K p.1 p.2‖^4 =
      ((collisions n).card:ℝ) * (n:ℝ)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [pow_four]
  rw [sum_comm,collisions,← sum_boole]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [map_add_eq_mul, ← mul_sum, ← sum_mul,orthogonal,sub_eq_zero]
  split_ifs <;> simp_all [sq]


lemma K_invariant (u : (ZMod n)ˣ) (b : ZMod n) :
    K u.val ((u⁻¹).val*b) = K 1 b := by
  unfold K
  apply Fintype.sum_equiv (Equiv.mulRight u)
  intro x
  simp only [Equiv.coe_mulRight,Units.val_mul,mul_one,mul_inv_rev]
  rw [mul_assoc, mul_left_comm (u⁻¹).val]

lemma fourth_bound (b : ZMod n) :
    (n.totient:ℝ) * ‖K 1 b‖^4 ≤ (n.divisors.card:ℝ)^2 * (n:ℝ)^4 * 2 := by
  let f := fun u : (ZMod n)ˣ => (u.val,(u⁻¹).val*b)
  have hf : Function.Injective f := fun _ _ h => Units.ext (congrArg Prod.fst h)
  calc
    _ = ∑ u : (ZMod n)ˣ, ‖K (f u).1 (f u).2‖^4 := by
      simp [f,K_invariant,ZMod.card_units_eq_totient]
    _ = ∑ p ∈ univ.image f, ‖K p.1 p.2‖^4 := by rw [sum_image hf.injOn]
    _ ≤ ∑ p : ZMod n × ZMod n, ‖K p.1 p.2‖^4 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [fourth_moment]
      have hh : ((collisions n).card:ℝ) ≤ (n.divisors.card:ℝ)^2 * (n:ℝ)^2 * 2 := by
        exact_mod_cast collision_card n
      exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (le_of_eq (by ring))

lemma eighth_bound {B : ℕ} (hb : n.divisors.card^6 ≤ B*n) (b : ZMod n) :
    ‖K 1 b‖^8 ≤ 4 * (B:ℝ) * (n:ℝ)^7 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ht : (n:ℝ) ≤ (n.divisors.card:ℝ) * n.totient := by
    exact_mod_cast totient_bound n (NeZero.pos n)
  have h1 : ‖K 1 b‖^4 ≤ (n.divisors.card:ℝ)^3 * (n:ℝ)^3 * 2 := by
    apply le_of_mul_le_mul_left _ hp
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (fourth_bound b)
      (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
  have hb' : (n.divisors.card:ℝ)^6 ≤ (B:ℝ) * n := by exact_mod_cast hb
  calc
    _ = (‖K 1 b‖^4)^2 := by ring
    _ ≤ ((n.divisors.card:ℝ)^3 * (n:ℝ)^3 * 2)^2 := by gcongr
    _ = (n.divisors.card:ℝ)^6 * (4 * (n:ℝ)^6) := by ring
    _ ≤ (B:ℝ)*n * (4 * (n:ℝ)^6) := by gcongr
    _ = _ := by ring

/-- The coefficient S(1,m;c)/c. Units encode the inverse pairs mod c. -/
def normalized (m c : ℕ) : ℂ :=
  if h : c = 0 then 0 else
    letI : NeZero c := ⟨h⟩
    K (1 : ZMod c) m / (c:ℂ)

theorem bound : ∃ A : ℝ, 0 < A ∧ ∀ m c : ℕ, 1 ≤ c →
    ‖normalized m c‖ ≤ A * (c:ℝ)^(-(1/8:ℝ)) := by
  obtain ⟨B,hB,h⟩ := divisor_bound
  have hB' : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  refine ⟨4*(B:ℝ),by positivity,fun m c hc => ?_⟩
  have hp : 0 < (c:ℝ) := by positivity
  letI : NeZero c := ⟨by omega⟩
  rw [normalized,dif_neg (NeZero.ne c),norm_div,Complex.norm_natCast,div_le_iff₀ hp]
  rw [mul_assoc,← Real.rpow_add_one hp.ne']
  apply le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast hp.le]
  norm_num
  refine (eighth_bound (h c hc) (m:ZMod c)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by linarith : (1:ℝ) ≤ 4*B) (by decide)) (by positivity)

#print axioms fourth_moment
#print axioms bound

end Maass.Kloosterman
