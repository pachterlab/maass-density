import Mathlib

/-!
# A reduction of the harmonic one-level density theorem

We give the analytic inputs as explicit hypotheses. In particular no trace
formula, explicit formula, or zero-density estimate is introduced as an axiom.
The scale variable T runs through the positive reals near infinity.
-/

noncomputable section
set_option autoImplicit false
open Real Filter Topology Finset MeasureTheory
namespace Maass.Density

/-- A real-valued majorant is negligible on the spectral mass scale. -/
def BelowMass (f : ℝ → ℝ) : Prop :=
  Tendsto (fun T : ℝ => f T / T^2) atTop (𝓝 0)

lemma BelowMass.add {f g : ℝ → ℝ} (hf : BelowMass f) (hg : BelowMass g) :
    BelowMass (fun T => f T + g T) := by
  unfold BelowMass at *
  simpa only [add_div,add_zero] using hf.add hg

lemma BelowMass.scale {f : ℝ → ℝ} (hf : BelowMass f) (c : ℝ) :
    BelowMass (fun T => c * f T) := by
  unfold BelowMass at *
  simpa only [mul_div_assoc,mul_zero] using hf.const_mul c

lemma BelowMass.mono {f g : ℝ → ℝ} (hg : BelowMass g)
    (h : ∀ᶠ T in atTop, 0 ≤ f T ∧ f T ≤ g T) : BelowMass f := by
  apply squeeze_zero' _ _ hg
  · filter_upwards [h] with T ht
    exact div_nonneg ht.1 (sq_nonneg _)
  · filter_upwards [h] with T ht
    exact div_le_div_of_nonneg_right ht.2 (sq_nonneg _)

lemma BelowMass.finite {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, BelowMass (f i)) :
    BelowMass (fun T => ∑ i ∈ s, f i T) := by
  unfold BelowMass at *
  simpa only [Finset.sum_div, sum_const_zero] using tendsto_finset_sum s h

lemma power_log {r : ℝ} (hr : r < 2) (k : ℕ) :
    BelowMass (fun T => T^r * log T ^ k) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (sub_pos.mpr hr)).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [rpow_natCast, rpow_sub ht, rpow_two]
  field_simp

lemma power {r : ℝ} (hr : r < 2) : BelowMass (fun T => T^r) := by
  simpa using power_log hr 0

lemma normalized_limit {f : ℝ → ℂ} (h : BelowMass (fun T => ‖f T‖)) :
    Tendsto (fun T : ℝ => f T / ((T:ℂ)^2)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_div, norm_pow, Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    (show Tendsto (fun T : ℝ => ‖f T‖/T^2) atTop (𝓝 0) from h)

/-- A finite list, indexed with multiplicity, of reflected real parts.
In the application the height cutoff is 2 T log² T. -/
structure Zeros where
  ids : ℝ → Finset ℕ
  beta : ℝ → ℕ → ℝ
  strip : ∀ T i, i ∈ ids T → beta T i ∈ Set.Icc (1/2:ℝ) 1

def Zeros.count (z : Zeros) (T σ : ℝ) :=
  ((z.ids T).filter fun i => σ ≤ z.beta T i).card

/-- Ingham's exponent at height 2 T log² T. A threshold and a constant
depending on σ are enough. The log exponent allows for the extra height. -/
def Ingham (z : Zeros) : Prop :=
  ∀ σ ∈ Set.Icc (1/2:ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
    (z.count T σ : ℝ) ≤ C * T^(3*(1-σ)/(2-σ)) * log T ^ 12

def growth (b β : ℝ) := 2*b*(β-1/2)

def zeroSum (z : Zeros) (b T : ℝ) :=
  ∑ i ∈ z.ids T, T ^ growth b (z.beta T i)

lemma exponent_bound (b σ : ℝ) (hs : σ ∈ Set.Icc (1/2:ℝ) 1) :
    growth b σ + 3*(1-σ)/(2-σ) ≤ max (3/2) b := by
  have h1 : 1 ≤ 2-σ := by linarith [hs.2]
  have hd := div_le_self (show 0 ≤ 3*(1-σ) by linarith [hs.2]) h1
  unfold growth
  rcases le_total b (3/2) with h|h
  · rw [max_eq_left h]; nlinarith [hs.1]
  · rw [max_eq_right h]; nlinarith [hs.2]

def threshold (N k : ℕ) := (1/2:ℝ) + k / (2*N)

lemma threshold_mem {N k : ℕ} (hn : 0 < N) (hk : k ∈ range (N+1)) :
    threshold N k ∈ Set.Icc (1/2:ℝ) 1 := by
  have h : (k:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
  unfold threshold
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have h' : (k:ℝ)/(2*N) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith

lemma grid_cover {N : ℕ} (hn : 0 < N) {β : ℝ} (h : β ∈ Set.Icc (1/2:ℝ) 1) :
    ∃ k ∈ range (N+1), threshold N k ≤ β ∧ β ≤ threshold N k + 1/(2*N:ℝ) := by
  let x := (β-1/2)*(2*N:ℝ)
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr h.1) (by positivity)
  have hlt := Nat.lt_floor_add_one x
  have hle := Nat.floor_le hx
  refine ⟨⌊x⌋₊,mem_range.mpr (Nat.lt_succ_of_le ?_),?_,?_⟩
  · have hu : x ≤ (N:ℝ) := by unfold x; nlinarith [h.2]
    exact_mod_cast hle.trans hu
  · unfold threshold
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    exact hle
  · unfold threshold
    rw [add_assoc, ← add_div, add_comm, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    exact hlt.le

def slab (z : Zeros) (b : ℝ) (N k : ℕ) (T : ℝ) :=
  (z.count T (threshold N k) : ℝ) * T^(growth b (threshold N k) + b/N)

lemma cover_sum (z : Zeros) {N : ℕ} (hn : 0 < N) {b T : ℝ} (hb : 0 < b) (ht : 1 ≤ T) :
    zeroSum z b T ≤ ∑ k ∈ range (N+1), slab z b N k T := by
  have ht0 : 0 < T := by linarith
  let B (k : ℕ) (i : ℕ) :=
    if threshold N k ≤ z.beta T i then T^(growth b (threshold N k) + b/N) else 0
  calc
    _ ≤ ∑ i ∈ z.ids T, ∑ k ∈ range (N+1), B k i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨k,hk,h1,h2⟩ := grid_cover hn (z.strip T i hi)
      apply le_trans _ (single_le_sum (f := fun j => B j i) ?_ hk)
      · dsimp only [B]
        rw [if_pos h1]
        apply rpow_le_rpow_of_exponent_le ht
        unfold growth
        have ha := mul_le_mul_of_nonneg_left h2 hb.le
        rw [mul_add, ← mul_div_assoc, mul_one] at ha
        rw [show b/(2*N:ℝ) = b/N/2 by ring] at ha
        linarith
      · intro j _
        dsimp only [B]
        split <;> positivity
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      unfold B slab Zeros.count
      rw [← sum_filter, sum_const, nsmul_eq_mul]

lemma weighted_zeros (z : Zeros) (hZ : Ingham z) {b : ℝ} (hb : 0 < b) (h2 : b < 2)
    (a : ℕ) : BelowMass (fun T => zeroSum z b T * log T ^ a) := by
  have hp : 0 < 2 - max (3/2:ℝ) b := sub_pos.mpr (max_lt (by norm_num) h2)
  obtain ⟨N,hN⟩ := exists_nat_gt (b/(2-max (3/2:ℝ) b))
  have hn' := lt_trans (div_pos hb hp) hN
  have hn : 0 < N := by exact_mod_cast hn'
  have hwidth : max (3/2:ℝ) b + b/N < 2 := by
    have h := (div_lt_iff₀ hp).mp hN
    rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hn']
    linarith
  apply BelowMass.mono (g := fun T => ∑ k ∈ range (N+1), slab z b N k T * log T ^ a)
  · apply BelowMass.finite _ (fun k T => slab z b N k T * log T ^ a)
    intro k hk
    let σ := threshold N k
    have hs := threshold_mem hn hk
    obtain ⟨C,hC,hcount⟩ := hZ σ hs
    have hx : 3*(1-σ)/(2-σ) + (growth b σ + b/N) < 2 := by
      linarith [exponent_bound b σ hs]
    apply ((power_log hx (12+a)).scale C).mono
    filter_upwards [hcount, eventually_gt_atTop (1:ℝ)] with T hc ht
    have ht0 : 0 < T := by linarith
    have hl := log_pos ht
    unfold slab
    constructor
    · positivity
    · rw [rpow_add ht0 (3*(1-σ)/(2-σ)), pow_add]
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
        (show 0 ≤ T^(growth b σ+b/N) by positivity)) (by positivity : 0 ≤ log T ^ a))
      exact le_of_eq (by ring)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    have ht0 : 0 < T := by linarith
    have hl := log_pos ht
    constructor
    · unfold zeroSum; positivity
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (cover_sum z hn hb ht.le) (by positivity)

/-! ## The off-diagonal part of the trace formula -/

/-- K n c is the Kloosterman sum already divided by the modulus c. -/
def KloostermanBound (K : ℕ → ℕ → ℂ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ n c : ℕ, 1 ≤ n → 1 ≤ c → ‖K n c‖ ≤ A * (c:ℝ)^(-(1/8:ℝ))

/-- A little less than a full power of X at zero is sufficient. -/
def KernelBound (D : ℝ → ℝ → ℂ) (m : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ X : ℝ, 0 < X →
    ‖D T X‖ ≤ B * T^(1-2*m) * (X^(15/16:ℝ) + X^m)

def klTerm (K : ℕ → ℕ → ℂ) (D : ℝ → ℝ → ℂ) (T : ℝ) (n k : ℕ) : ℂ :=
  K n (k+1) * D T (4*π*(n:ℝ)^(1/2:ℝ)/((k+1:ℕ):ℝ))

def offDiag (K : ℕ → ℕ → ℂ) (D : ℝ → ℝ → ℂ) (T : ℝ) (n : ℕ) :=
  ∑' k, klTerm K D T n k

lemma compare_kernel {u c m : ℝ} (hu : 1 ≤ u) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    (u/c)^(15/16:ℝ) + (u/c)^m ≤ 2*u^m * c^(-(15/16:ℝ)) := by
  have hu0 : 0 < u := by linarith
  have hc0 : 0 < c := by linarith
  have hm' : (15/16:ℝ) ≤ m := by linarith
  rw [div_rpow hu0.le hc0.le,div_rpow hu0.le hc0.le,rpow_neg hc0.le]
  have h1 := div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hu hm')
    (show 0 ≤ c^(15/16:ℝ) by positivity)
  have h2 := div_le_div_of_nonneg_left (show 0 ≤ u^m by positivity) (by positivity)
    (rpow_le_rpow_of_exponent_le hc hm')
  simp only [div_eq_mul_inv] at *
  linarith

def modulusMajorant (k : ℕ) := ((k+1:ℕ):ℝ)^(-(17/16:ℝ))

lemma moduli_sum : Summable modulusMajorant :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : -(17/16:ℝ) < -1))

lemma offDiag_bound {K : ℕ → ℕ → ℂ} {D : ℝ → ℝ → ℂ} {m : ℝ}
    (hK : KloostermanBound K) (hD : KernelBound D m) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, 1 ≤ n →
      Summable (klTerm K D T n) ∧
      ‖offDiag K D T n‖ ≤ C * T^(1-2*m) * (n:ℝ)^(m/2) := by
  obtain ⟨A,ha,hk⟩ := hK
  obtain ⟨B,hb,hd⟩ := hD
  let R := 2*A*B*(4*π)^m
  have hr : 0 ≤ R := by unfold R; positivity
  have hz : 0 ≤ ∑' k, modulusMajorant k := tsum_nonneg (fun k => by unfold modulusMajorant; positivity)
  refine ⟨R * ∑' k, modulusMajorant k, mul_nonneg hr hz, ?_⟩
  filter_upwards [hd,eventually_gt_atTop (0:ℝ)] with T ht ht0
  intro n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hu : 1 ≤ 4*π*(n:ℝ)^(1/2:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by linarith [pi_gt_three]) (one_le_rpow hn' (by norm_num))
  let L := R * T^(1-2*m) * (n:ℝ)^(m/2)
  have hbound (k : ℕ) : ‖klTerm K D T n k‖ ≤ L * modulusMajorant k := by
    let c := ((k+1:ℕ):ℝ)
    have hc : 1 ≤ c := by unfold c; push_cast; simp
    have hc0 : 0 < c := by linarith
    let u := 4*π*(n:ℝ)^(1/2:ℝ)
    have hu0 : 0 < u := by unfold u; positivity
    rw [klTerm,norm_mul]
    apply le_trans (mul_le_mul (hk n (k+1) hn (by omega))
      ((ht (u/c) (by positivity)).trans (mul_le_mul_of_nonneg_left
        (compare_kernel hu hc hm) (by positivity))) (norm_nonneg _) (by positivity))
    change A * c^(-(1/8:ℝ)) * (B * T^(1-2*m) * (2 * u^m * c^(-(15/16:ℝ)))) ≤ L * c^(-(17/16:ℝ))
    have he : c^(-(17/16:ℝ)) = c^(-(1/8:ℝ)) * c^(-(15/16:ℝ)) := by
      rw [← rpow_add hc0]; norm_num
    unfold L R u
    rw [he,mul_rpow (by positivity : 0 ≤ 4*π) (by positivity : 0 ≤ (n:ℝ)^(1/2:ℝ)),
      ← rpow_mul hn0.le,show (1/2:ℝ)*m=m/2 by ring]
    exact le_of_eq (by ring)
  have hi := moduli_sum.mul_left L
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hbound hi
  refine ⟨Summable.of_norm hs, (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hbound hi).trans ?_)⟩
  rw [tsum_mul_left]
  unfold L
  exact le_of_eq (by ring)

/-! ## Prime and prime-square sums -/

def primes (T d : ℝ) :=
  (Finset.Icc 1 ⌊T^d⌋₊).filter Nat.Prime

lemma card_primes {T d : ℝ} (ht : 0 < T) : ((primes T d).card : ℝ) ≤ T^d := by
  apply le_trans _ (Nat.floor_le (by positivity))
  apply Nat.cast_le.mpr
  unfold primes
  apply le_trans (card_filter_le _ _)
  simp

lemma prime_range {T d : ℝ} {p : ℕ} (h : p ∈ primes T d) :
    1 ≤ p ∧ (p:ℝ) ≤ T^d ∧ p.Prime := by
  simp only [primes,mem_filter,mem_Icc] at h
  have hpos : 0 < ⌊T^d⌋₊ := by omega
  exact ⟨h.1.1, le_trans (by exact_mod_cast h.1.2 : (p:ℝ) ≤ ⌊T^d⌋₊)
    (Nat.floor_le (Nat.floor_pos.mp hpos |>.trans' (by norm_num))),h.2⟩

def freq (T : ℝ) (p : ℕ) (j : ℕ) : ℝ := j * log p / (2*log T)

def wt (F : ℝ → ℂ) (T : ℝ) (p j : ℕ) : ℂ :=
  (↑(log p/(2*log T)) : ℂ) * F (freq T p j) * ↑(((p:ℝ)^j)^(-(1/2:ℝ)))

def block (F : ℝ → ℂ) (g : ℝ → ℕ → ℂ) (j : ℕ) (d T : ℝ) : ℂ :=
  ∑ p ∈ primes T d, wt F T p j * g T (p^j)

def BoundedTest (F : ℝ → ℂ) : Prop := ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖F x‖ ≤ A

lemma wt_bound {F : ℝ → ℂ} {A T d : ℝ} {p : ℕ} (j : ℕ)
    (hF : ∀ x, ‖F x‖ ≤ A) (ht : 1 < T) (hp : p ∈ primes T d) :
    ‖wt F T p j‖ ≤ d/2 * A * ((p:ℝ)^j)^(-(1/2:ℝ)) := by
  obtain ⟨hp1,hp2,_⟩ := prime_range hp
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp1
  have hp0 : 0 < (p:ℝ) := by linarith
  have ht0 : 0 < T := by linarith
  have hl := log_pos ht
  have hl' := log_nonneg h1
  have hlp := log_le_log hp0 hp2
  rw [log_rpow ht0] at hlp
  have hw : log p/(2*log T) ≤ d/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [wt,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hw (hF _) (norm_nonneg _)
    (le_trans (by positivity) hw)) (by positivity)

lemma prime_blocks {K : ℕ → ℕ → ℂ} {D : ℝ → ℝ → ℂ} {F : ℝ → ℂ}
    {m d : ℝ} {j : ℕ} (hK : KloostermanBound K) (hD : KernelBound D m) (hm : 1 ≤ m)
    (hf : BoundedTest F) (hd : 0 < d)
    (he : 1-2*m + d + d*j*((m-1)/2) < 2) :
    BelowMass (fun T => ‖block F (offDiag K D) j d T‖) := by
  obtain ⟨C,hC,hg⟩ := offDiag_bound hK hD hm
  obtain ⟨A,hA,hF⟩ := hf
  apply ((power he).scale (d/2*A*C)).mono
  filter_upwards [hg,eventually_gt_atTop (1:ℝ)] with T hT ht
  have ht0 : 0 < T := by linarith
  refine ⟨norm_nonneg _,?_⟩
  let U := d/2*A*C * T^(1-2*m) * T^(d*j*((m-1)/2))
  have hu : 0 ≤ U := by unfold U; positivity
  have hbd (p : ℕ) (hp : p ∈ primes T d) :
      ‖wt F T p j * offDiag K D T (p^j)‖ ≤ U := by
    obtain ⟨hp1,hp2,_⟩ := prime_range hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp1
    have hh : ((p:ℝ)^j)^((m-1)/2) ≤ T^(d*j*((m-1)/2)) := by
      rw [rpow_mul ht0.le (d*j), rpow_mul ht0.le d, rpow_natCast]
      exact rpow_le_rpow (by positivity) (pow_le_pow_left₀ hp0.le hp2 _) (by linarith)
    rw [norm_mul]
    apply le_trans (mul_le_mul (wt_bound j hF ht hp)
      (hT (p^j) (one_le_pow₀ hp1)).2 (norm_nonneg _) (by positivity))
    rw [Nat.cast_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ d/2*A*C * T^(1-2*m)))
    rw [show (m-1)/2 = -(1/2:ℝ) + m/2 by ring, rpow_add (by positivity : 0 < (p:ℝ)^j)]
    exact le_of_eq (by ring)
  unfold block
  apply le_trans (norm_sum_le _ _)
  apply le_trans (sum_le_card_nsmul _ _ _ hbd)
  rw [nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (card_primes ht0) hu)
  unfold U
  rw [rpow_add ht0 (1-2*m+d), rpow_add ht0 (1-2*m)]
  exact le_of_eq (by ring)

lemma reciprocal_sum {T d : ℝ} (ht : 0 < T) :
    ∑ p ∈ primes T d, (p:ℝ)⁻¹ ≤ T^(d/2) * √(∑' n : ℕ, 1/(n:ℝ)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (primes T d) (fun _ => (1:ℝ)) (fun p => (p:ℝ)⁻¹)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,inv_pow] at h
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum
    (primes T d) (fun _ _ => by positivity)
  have hz : 0 ≤ ∑' n : ℕ, 1/(n:ℝ)^2 := tsum_nonneg (fun n => by positivity)
  simp only [one_div] at hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hz,← rpow_mul_natCast ht.le]
  rw [show d / 2 * ((2:ℕ):ℝ) = d by push_cast; ring]
  exact h.trans (mul_le_mul (card_primes ht) (by simpa only [one_div] using hs)
    (by positivity) (by positivity))

lemma square_continuous {E : ℝ → ℕ → ℂ} {F : ℝ → ℂ} {b : ℝ}
    (hf : BoundedTest F) (hb : 0 < b) (h2 : b < 2)
    (he : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop,
      ∀ p : ℕ, p.Prime → ‖E T (p^2)‖ ≤ A * T * (log T)^20) :
    BelowMass (fun T => ‖block F E 2 b T‖) := by
  obtain ⟨A,hA,hE⟩ := he
  obtain ⟨C,hC,hF⟩ := hf
  let R := √(∑' n : ℕ, 1/(n:ℝ)^2)
  apply ((power_log (show 1 + b/2 < 2 by linarith) 20).scale (b/2*C*A*R)).mono
  filter_upwards [hE,eventually_gt_atTop (1:ℝ)] with T he' ht
  have ht0 : 0 < T := by linarith
  refine ⟨norm_nonneg _,?_⟩
  unfold block
  apply le_trans (norm_sum_le _ _)
  apply le_trans (b := ∑ p ∈ primes T b, (b/2*C*A*T*log T^20) * (p:ℝ)⁻¹)
  · apply sum_le_sum
    intro p hp
    obtain ⟨h1,_,hpr⟩ := prime_range hp
    rw [norm_mul]
    apply le_trans (mul_le_mul (wt_bound 2 hF ht hp) (he' p hpr) (norm_nonneg _) (by positivity))
    rw [rpow_neg (sq_nonneg _), ← sqrt_eq_rpow,sqrt_sq (Nat.cast_nonneg _)]
    exact le_of_eq (by ring)
  · rw [← mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (reciprocal_sum ht0) (by positivity))
    rw [rpow_add ht0,rpow_one]
    unfold R
    exact le_of_eq (by ring)

lemma support_arithmetic {m b : ℝ} (hm : 1 ≤ m) (hb : 0 < b)
    (hs : b < 2 - 2/(2*m+1)) :
    b < 2 ∧ 1-2*m + 2*b + (2*b)*1*((m-1)/2) < 2 ∧
    1-2*m + b + b*2*((m-1)/2) < 2 := by
  have hpos : 0 < 2*m+1 := by linarith
  have h := (div_lt_iff₀ hpos).mp (show 2/(2*m+1) < 2-b by linarith)
  have h2 : b < 2 := by linarith [show 0 < 2/(2*m+1) by positivity]
  refine ⟨h2,?_,?_⟩
  · nlinarith
  · nlinarith

/-! ## A smoothed prime sum in the continuous spectrum -/

def bump (t : ℝ) := (1+t^2)⁻¹

lemma bump_pos (t : ℝ) : 0 < bump t := by unfold bump; positivity

lemma bump_le (t : ℝ) : bump t ≤ 1 := by
  unfold bump
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])

lemma bump_integrable : Integrable bump := integrable_inv_one_add_sq

lemma bump_integral : ∫ t : ℝ, bump t = π := integral_univ_inv_one_add_sq

/-- Heights can be repeated. We keep both translations from the shifted test. -/
def profile (z : Zeros) (γ : ℝ → ℕ → ℝ) (b T t : ℝ) :=
  ∑ i ∈ z.ids T, T^growth b (z.beta T i) *
    (bump (t - γ T i) + bump (t + γ T i))

lemma profile_nonneg (z : Zeros) (γ : ℝ → ℕ → ℝ) (b T t : ℝ) (ht : 0 < T) :
    0 ≤ profile z γ b T t := by unfold profile bump; positivity

lemma profile_int (z : Zeros) (γ : ℝ → ℕ → ℝ) (b T : ℝ) :
    Integrable (profile z γ b T) ∧
    ∫ t : ℝ, profile z γ b T t = zeroSum z b T * (2*π) := by
  have hi (i : ℕ) : Integrable (fun t => T^growth b (z.beta T i) *
      (bump (t - γ T i) + bump (t + γ T i))) :=
    ((bump_integrable.comp_sub_right _).add (bump_integrable.comp_add_right _)).const_mul _
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  unfold profile zeroSum
  rw [integral_finset_sum _ (fun i _ => hi i), sum_mul]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_add (bump_integrable.comp_sub_right _) (bump_integrable.comp_add_right _),
    integral_sub_right_eq_self,integral_add_right_eq_self,bump_integral,two_mul]

/-- Used only at 1, primes and prime squares. -/
def tau (n : ℕ) (t : ℝ) : ℂ :=
  if n = 1 then 1 else ↑((if n.Prime then 0 else 1 : ℝ) + 2*cos (t*log n))

lemma tau_bound (n : ℕ) (t : ℝ) : ‖tau n t‖ ≤ 3 := by
  unfold tau
  split
  · norm_num
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  split <;> constructor <;> linarith [neg_one_le_cos (t*log n),cos_le_one (t*log n)]

def eisenstein (W : ℝ → ℝ → ℂ) (T : ℝ) (n : ℕ) : ℂ :=
  ∫ t : ℝ, W T t * tau n t

def primePoly (F : ℝ → ℂ) (b T t : ℝ) : ℂ :=
  ∑ p ∈ primes T (2*b), wt F T p 1 * tau (p^1) t

def ShiftedFormulaBound (z : Zeros) (γ : ℝ → ℕ → ℝ) (b : ℝ) (F : ℝ → ℂ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ T * log T ^ 2 →
    ‖primePoly F b T t‖ ≤ B * (log T ^ 2 + (T^b * bump t + profile z γ b T t))

/-- Decay and reciprocal zeta control. No uniform bound in the prime is required. -/
def WeightControl (W : ℝ → ℝ → ℂ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, AEStronglyMeasurable (W T) volume ∧
    (∀ t, ‖W T t‖ ≤ A * log T ^ 20 * bump (t/T)) ∧
    (∀ t, T * log T ^ 2 < |t| → ‖W T t‖ ≤ bump t / T^4)

lemma weight_integral {W : ℝ → ℂ} {T A : ℝ} (ht : 0 < T)
    (hs : AEStronglyMeasurable W volume) (hw : ∀ t, ‖W t‖ ≤ A * log T ^ 20 * bump (t/T)) :
    Integrable W ∧ (∫ t : ℝ, ‖W t‖) ≤ A * π * T * log T ^ 20 := by
  have hi := (bump_integrable.comp_div ht.ne').const_mul (A * log T ^ 20)
  have h := hi.mono' hs (ae_of_all _ hw)
  refine ⟨h,(integral_mono h.norm hi hw).trans ?_⟩
  rw [integral_const_mul,Measure.integral_comp_div,bump_integral,abs_of_pos ht,smul_eq_mul]
  exact le_of_eq (by ring)

lemma tau_integrable {W : ℝ → ℂ} (hi : Integrable W) (n : ℕ) :
    Integrable (fun t => W t * tau n t) := by
  apply hi.mul_bdd _ (ae_of_all _ (tau_bound n))
  apply Continuous.aestronglyMeasurable
  unfold tau
  split <;> fun_prop

lemma e_bound {W : ℝ → ℝ → ℂ} (hw : WeightControl W) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      ‖eisenstein W T n‖ ≤ A * T * log T ^ 20 := by
  obtain ⟨A,hA,hW⟩ := hw
  refine ⟨3*(A*π),by positivity,?_⟩
  filter_upwards [hW,eventually_gt_atTop (0:ℝ)] with T h ht
  obtain ⟨hi,hm⟩ := weight_integral ht h.1 h.2.1
  intro n
  unfold eisenstein
  apply le_trans (norm_integral_le_of_norm_le (hi.norm.const_mul 3) ?_)
  · rw [integral_const_mul]
    linarith
  filter_upwards with t
  rw [norm_mul, mul_comm 3]
  exact mul_le_mul_of_nonneg_left (tau_bound n t) (norm_nonneg _)

lemma e_block_eq {W : ℝ → ℝ → ℂ} {T : ℝ} (hi : Integrable (W T)) (F : ℝ → ℂ) (b : ℝ) :
    block F (eisenstein W) 1 (2*b) T = ∫ t : ℝ, W T t * primePoly F b T t := by
  simp only [primePoly,mul_sum,block,eisenstein]
  simp_rw [mul_left_comm (W T _) (wt _ _ _ _)]
  rw [integral_finset_sum _ (fun p _ => (tau_integrable hi _).const_mul _)]
  apply sum_congr rfl
  intro p _
  erw [integral_const_mul]
  rfl

lemma poly_bound {F : ℝ → ℂ} {A T b : ℝ} (ha : 0 ≤ A) (hF : ∀ x, ‖F x‖ ≤ A)
    (ht : 1 < T) (hb : 0 < b) (h2 : b < 2) (t : ℝ) :
    ‖primePoly F b T t‖ ≤ T^4 * (2*b/2*A*3) := by
  have ht0 : 0 < T := by linarith
  unfold primePoly
  apply le_trans (norm_sum_le _ _)
  apply le_trans (sum_le_card_nsmul _ _ (2*b/2*A*3) ?_)
  · rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans (card_primes ht0)
    rw [← rpow_natCast T 4]
    apply rpow_le_rpow_of_exponent_le ht.le
    push_cast; linarith
  intro p hp
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast (prime_range hp).1
  rw [norm_mul]
  apply mul_le_mul _ (tau_bound _ _) (norm_nonneg _) (by positivity)
  refine (wt_bound 1 hF ht hp).trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [pow_one]
  exact rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)

theorem prime_continuous {W : ℝ → ℝ → ℂ} {F : ℝ → ℂ} {b : ℝ}
    {z : Zeros} {γ : ℝ → ℕ → ℝ}
    (hf : BoundedTest F) (hb : 0 < b) (h2 : b < 2)
    (hw : WeightControl W) (hs : ShiftedFormulaBound z γ b F) (hz : Ingham z) :
    BelowMass (fun T => ‖block F (eisenstein W) 1 (2*b) T‖) := by
  obtain ⟨A,hA,hW⟩ := hw
  obtain ⟨B,hB,hS⟩ := hs
  obtain ⟨C,hC,hF⟩ := hf
  let L := 2*b/2*C*3
  have hL : 0 ≤ L := by unfold L; positivity
  have hp := ((power_log (by norm_num : (1:ℝ) < 2) 22).scale (B*A*π)).add
    (((power_log h2 20).scale (A*B*π)).add
      (((weighted_zeros z hz hb h2 20).scale (A*B*(2*π))).add
        ((power (by norm_num : (0:ℝ) < 2)).scale (L*π))))
  apply hp.mono
  filter_upwards [hW,hS,eventually_gt_atTop (1:ℝ)] with T hw' hs' ht
  have ht0 : 0 < T := by linarith
  have hl := log_pos ht
  obtain ⟨hi,hm⟩ := weight_integral ht0 hw'.1 hw'.2.1
  obtain ⟨hpi,hpe⟩ := profile_int z γ b T
  rw [e_block_eq hi]
  refine ⟨norm_nonneg _,?_⟩
  let a := A * B * log T ^ 20
  have ha : 0 ≤ a := by unfold a; positivity
  have h1 := hi.norm.const_mul (B * log T ^ 2)
  have h3 := bump_integrable.const_mul (a * T^b)
  have h4 := hpi.const_mul a
  have h5 := bump_integrable.const_mul L
  apply le_trans (norm_integral_le_of_norm_le (h1.add (h3.add (h4.add h5))) ?_)
  · erw [integral_add h1 (h3.add (h4.add h5)), integral_add h3 (h4.add h5),
      integral_add h4 h5, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul,bump_integral,hpe,rpow_one,rpow_zero]
    apply add_le_add
    · apply le_trans (mul_le_mul_of_nonneg_left hm (by positivity))
      exact le_of_eq (by ring)
    · unfold a
      exact le_of_eq (by ring)
  filter_upwards with t
  simp only [norm_mul, Pi.add_apply]
  have hbp := bump_pos t
  have hn := profile_nonneg z γ b T t ht0
  have hw0 : ‖W T t‖ ≤ A*log T^20 :=
    (hw'.2.1 t).trans (mul_le_of_le_one_right (by positivity) (bump_le _))
  by_cases ht' : |t| ≤ T*log T^2
  · apply le_trans (mul_le_mul_of_nonneg_left (hs' t ht') (norm_nonneg _))
    have hp' := mul_le_mul_of_nonneg_right hw0
      (by positivity : 0 ≤ B*(T^b * bump t + profile z γ b T t))
    unfold a
    linarith [mul_nonneg hL hbp.le]
  · apply le_trans (mul_le_mul (hw'.2.2 t (lt_of_not_ge ht'))
      (poly_bound hC hF ht hb h2 t) (norm_nonneg _) (by positivity))
    apply le_trans (b := L * bump t)
    · unfold L; exact le_of_eq (by field_simp)
    · linarith [show 0 ≤ B*log T^2*‖W T t‖ by positivity,
        show 0 ≤ a*T^b*bump t by positivity, mul_nonneg ha hn]

/-! ## The spectral mass and the actual zero statistic -/

/-- Intended data for a Hecke eigenbasis, indexed with multiplicity.
The location ρ of a zero is complex. No constraint on its real part
and no assertion of the existence of a basis is built into this record. -/
structure Spectrum where
  t : ℕ → ℝ
  first : ℕ → ℂ
  normSq : ℕ → ℝ
  hecke : ℕ → ℕ → ℂ
  rho : ℕ → ℕ → ℂ

def harmonic (s : Spectrum) (u : ℕ) : ℝ :=
  ‖s.first u‖^2 / (cosh (π*s.t u) * s.normSq u)

def window (h : ℂ → ℂ) (v : ℝ) : ℝ :=
  v * (h (v*Complex.I)).re / sinh (π*v)

def zetaWeight (w : ℝ → ℝ) (T t : ℝ) : ℂ :=
  ↑(w (t / T) / (π * ‖riemannZeta (1 + 2 * t * Complex.I)‖^2))

def trace (s : Spectrum) (w : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℂ :=
  ∑' u, (↑(harmonic s u * w (s.t u / T)) : ℂ) * (if n = 1 then 1 else s.hecke u n)

def test (F : ℝ → ℂ) (x : ℂ) :=
  ∫ v : ℝ, F v * Complex.exp (2*π*Complex.I*v*x)

def statistic (s : Spectrum) (F : ℝ → ℂ) (T : ℝ) (u : ℕ) :=
  ∑' j, test F (((2*log T:ℝ):ℂ) * (s.rho u j - 1/2) / (2*π*Complex.I))

def numerator (s : Spectrum) (w : ℝ → ℝ) (F : ℝ → ℂ) (T : ℝ) :=
  ∑' u, (↑(harmonic s u * w (s.t u / T)) : ℂ) * statistic s F T u

def average (s : Spectrum) (w : ℝ → ℝ) (F : ℝ → ℂ) (T : ℝ) :=
  numerator s w F T / trace s w T 1

def orthogonal (F : ℝ → ℂ) := F 0 + test F 0 / 2

def diagonal (w : ℝ → ℝ) (T : ℝ) :=
  (∫ v : ℝ, (v * w v) * tanh (T * (π*v))) / π^2

def massConst (w : ℝ → ℝ) := (∫ v : ℝ, |v| * w v) / π^2

lemma tanh_limit : Tendsto tanh atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => exp (-t) / exp t) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.div_atTop tendsto_exp_atTop
  have h' := (tendsto_const_nhds (x := (1:ℝ)) |>.sub h).div
    (tendsto_const_nhds (x := (1:ℝ)) |>.add h) (by norm_num)
  rw [show ((1:ℝ)-0)/(1+0) = 1 by norm_num] at h'
  apply h'.congr'
  filter_upwards with t
  simp only [Pi.div_apply,tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq]
  field_simp

lemma diagonal_limit {w : ℝ → ℝ} (hw : Integrable (fun v => v * w v)) :
    Tendsto (diagonal w) atTop (𝓝 (massConst w)) := by
  unfold diagonal massConst
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence
    (fun v => ‖v * w v‖) _ _ hw.norm
  · filter_upwards with v
    rcases lt_trichotomy v 0 with hv|rfl|hv
    · have h := tanh_limit.comp (tendsto_id.atTop_mul_const
        (show 0 < -(π*v) by nlinarith [pi_pos]))
      have e := (h.neg).const_mul (v*w v)
      simpa [abs_of_neg hv,Function.comp_def,tanh_neg] using e
    · simp
    · have h := tanh_limit.comp (tendsto_id.atTop_mul_const (show 0 < π*v by positivity))
      simpa [abs_of_pos hv,Function.comp_def] using h.const_mul (v*w v)
  · filter_upwards with T
    exact hw.aestronglyMeasurable.mul (by
      simp only [tanh_eq_sinh_div_cosh]
      exact Continuous.div (by fun_prop) (by fun_prop) fun x => (cosh_pos _).ne' : Continuous
      (fun v : ℝ => tanh (T*(π*v)))).aestronglyMeasurable
  · filter_upwards with T
    filter_upwards with v
    rw [norm_mul,Real.norm_eq_abs (tanh _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_tanh_lt_one _).le

/-- Restrict the trace identity to the three types of Hecke index used. The
constant 2i/π of the Bessel term is included in D. -/
def TraceFormula (s : Spectrum) (w : ℝ → ℝ) (K : ℕ → ℕ → ℂ) (D : ℝ → ℝ → ℂ) : Prop :=
  ∀ᶠ T : ℝ in atTop,
    trace s w T 1 = (T:ℂ)^2 * diagonal w T +
      offDiag K D T 1 - eisenstein (zetaWeight w) T 1 ∧
    ∀ p : ℕ, p.Prime → ∀ j : ℕ, j = 1 ∨ j = 2 →
      trace s w T (p^j) = offDiag K D T (p^j) - eisenstein (zetaWeight w) T (p^j)

theorem mass_limit {s : Spectrum} {w : ℝ → ℝ} {m : ℝ}
    {K : ℕ → ℕ → ℂ} {D : ℝ → ℝ → ℂ}
    (hw : Integrable (fun v => v * w v)) (hW : WeightControl (zetaWeight w))
    (hm : 1 ≤ m) (hk : KloostermanBound K) (hd : KernelBound D m) (ht : TraceFormula s w K D) :
    Tendsto (fun T : ℝ => trace s w T 1 / (T:ℂ)^2) atTop (𝓝 (massConst w : ℂ)) := by
  obtain ⟨C,_,hc⟩ := offDiag_bound hk hd hm
  obtain ⟨A,_,he⟩ := e_bound hW
  have h1 : BelowMass (fun T => ‖offDiag K D T 1‖) := by
    apply ((power (show 1-2*m < 2 by linarith)).scale C).mono
    filter_upwards [hc] with T h
    exact ⟨norm_nonneg _,by simpa using (h 1 le_rfl).2⟩
  have h2 : BelowMass (fun T => ‖eisenstein (zetaWeight w) T 1‖) := by
    apply ((power_log (show (1:ℝ)<2 by norm_num) 20).scale A).mono
    filter_upwards [he] with T h
    exact ⟨norm_nonneg _,by rw [rpow_one,←mul_assoc]; exact h 1⟩
  have hl := Complex.continuous_ofReal.continuousAt.tendsto.comp (diagonal_limit hw)
  have h := (hl.add (normalized_limit h1)).sub (normalized_limit h2)
  rw [add_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with T hT hp
  have ht0 : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [hT.1,sub_div,add_div,mul_div_cancel_left₀ _ (pow_ne_zero 2 ht0)]
  rfl


lemma block_trace {s : Spectrum} {w : ℝ → ℝ}
    {K : ℕ → ℕ → ℂ} {D : ℝ → ℝ → ℂ} {F : ℝ → ℂ} {j : ℕ} {d : ℝ}
    (ht : TraceFormula s w K D) (hj : j = 1 ∨ j = 2)
    (hk : BelowMass (fun T => ‖block F (offDiag K D) j d T‖))
    (he : BelowMass (fun T => ‖block F (eisenstein (zetaWeight w)) j d T‖)) :
    BelowMass (fun T => ‖block F (trace s w) j d T‖) := by
  apply (hk.add he).mono
  filter_upwards [ht] with T hT
  refine ⟨norm_nonneg _,?_⟩
  have h : block F (trace s w) j d T = block F (offDiag K D) j d T -
      block F (eisenstein (zetaWeight w)) j d T := by
    unfold block
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    rw [hT.2 p (prime_range hp).2.2 j hj, mul_sub]
  rw [h]
  exact norm_sub_le _ _

lemma bounded_test {F : ℝ → ℂ} {b : ℝ} (hc : Continuous F)
    (hs : tsupport F ⊆ Set.Icc (-b) b) : BoundedTest F := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-b) b) hc.continuousOn
  refine ⟨max A 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : F x = 0
  · simp [hx]
  exact (hA x (hs (subset_closure (show x ∈ Function.support F from hx)))).trans (le_max_left _ _)

/-- Both Hecke sums together, still before division by the mass. -/
theorem block_limits {s : Spectrum} {w : ℝ → ℝ}
    {K : ℕ → ℕ → ℂ} {D : ℝ → ℝ → ℂ} {F : ℝ → ℂ} {m b : ℝ}
    {z : Zeros} {γ : ℝ → ℕ → ℝ}
    (hm : 1 ≤ m) (hb : 0 < b) (hs : b < 2-2/(2*m+1)) (hf : BoundedTest F)
    (hk : KloostermanBound K) (hd : KernelBound D m) (ht : TraceFormula s w K D)
    (hw : WeightControl (zetaWeight w)) (hg : ShiftedFormulaBound z γ b F) (hz : Ingham z) :
    BelowMass (fun T => ‖block F (trace s w) 1 (2*b) T + block F (trace s w) 2 b T‖) := by
  obtain ⟨h2,h1,h2'⟩ := support_arithmetic hm hb hs
  have hp := block_trace ht (.inl rfl)
    (prime_blocks hk hd hm hf (show 0 < 2*b by positivity) (by push_cast; exact h1))
    (prime_continuous hf hb h2 hw hg hz)
  have hq := block_trace ht (.inr rfl)
    (prime_blocks hk hd hm hf hb (by push_cast; exact h2'))
    (square_continuous hf hb h2 (by
      obtain ⟨A,hA,he⟩ := e_bound hw
      exact ⟨A,hA,he.mono fun T h p _ => h (p^2)⟩))
  exact (hp.add hq).mono (Eventually.of_forall fun _ => ⟨norm_nonneg _,norm_add_le _ _⟩)


/-! ## Averaging the per-form explicit formula -/

def conductorError (T t : ℝ) := log (1+t^2) - 2*log T

/-- A quadratic zero at the origin suffices to absorb a log loss uniformly.
There is no lower cutoff on the spectral parameter. -/
lemma log_weight {w : ℝ → ℝ} {A T : ℝ} (ha : 0 ≤ A)
    (hw : ∀ v, |w v| ≤ A * v^2 / (1+v^2)^4) (ht : 1 ≤ T) (t : ℝ) :
    |w (t/T)| * (1 + |conductorError T t|) ≤ 3*A * bump (t/T)^2 := by
  have hp : 0 < T := by linarith
  let y := (1+t^2) / T^2
  have hy : 0 < y := by unfold y; positivity
  have h1 : (t/T)^2 ≤ y := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg T)
  have h2 : y ≤ 1 + (t/T)^2 := by
    unfold y
    rw [div_pow,add_div]
    exact add_le_add_left (div_le_one_of_le₀ (by nlinarith) (by positivity)) _
  have he : conductorError T t = log y := by
    unfold conductorError y
    rw [log_div (by positivity) (by positivity),log_pow]
    norm_num
  have hlog : |log y| ≤ y + y⁻¹ := by
    rw [abs_le]
    constructor
    · have h := log_le_sub_one_of_pos (inv_pos.mpr hy)
      rw [log_inv] at h
      linarith
    · linarith [log_le_sub_one_of_pos hy,inv_pos.mpr hy]
  rw [he]
  refine (mul_le_mul (hw _) (add_le_add_right hlog 1) (by positivity) (by positivity)).trans ?_
  have h3 : (t/T)^2 * y⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hy).mpr h1
  have h4 : (t/T)^2*(1+(y+y⁻¹)) ≤ 3*(1+(t/T)^2)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (t/T)),sq_nonneg (t/T),sq_nonneg ((t/T)^2)]
  generalize t/T = v at h4 ⊢
  calc
    _ = A * (v^2*(1+(y+y⁻¹))) / (1+v^2)^4 := by ring
    _ ≤ A * (3*(1+v^2)^2) / (1+v^2)^4 := by gcongr
    _ = _ := by unfold bump; field_simp


def coeff (s : Spectrum) (w : ℝ → ℝ) (T : ℝ) (u : ℕ) : ℂ :=
  ↑(harmonic s u * w (s.t u / T))

def eig (s : Spectrum) (u n : ℕ) : ℂ := if n = 1 then 1 else s.hecke u n

def envelope (s : Spectrum) (T : ℝ) (u : ℕ) := |harmonic s u| * bump (s.t u/T)^2

/-- A smoothed upper bound, with no main term required. -/
def WeylUpper (s : Spectrum) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    Summable (envelope s T) ∧ ∑' u, envelope s T u ≤ C*T^2

def correction (F : ℝ → ℂ) (b T : ℝ) :=
  2 * block F (fun _ _ => 1) 2 b T

def model (s : Spectrum) (F : ℝ → ℂ) (b T : ℝ) (u : ℕ) :=
  F 0 + correction F b T - 2 * (block F (fun _ => eig s u) 1 (2*b) T +
    block F (fun _ => eig s u) 2 b T)

/-- Uniform per-form explicit formula after dropping powers ≥ 3 and
estimating the gamma term. The prime-square correction is still a sum. -/
def ExplicitFormula (s : Spectrum) (F : ℝ → ℂ) (b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ u,
    Summable (fun j => test F (((2*log T:ℝ):ℂ) * (s.rho u j - 1/2) / (2*π*Complex.I))) ∧
    ‖statistic s F T u - model s F b T u‖ ≤
      C * (1 + |conductorError T (s.t u)|) / log T

def SpectralSummability (s : Spectrum) (w : ℝ → ℝ) : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ n, Summable (fun u => coeff s w T u * eig s u n)

lemma sum_block {s : Spectrum} {w : ℝ → ℝ} {T : ℝ}
    (hs : ∀ n, Summable (fun u => coeff s w T u * eig s u n))
    (F : ℝ → ℂ) (j : ℕ) (d : ℝ) :
    HasSum (fun u => coeff s w T u * block F (fun _ => eig s u) j d T)
      (block F (trace s w) j d T) := by
  have h := hasSum_sum (s := primes T d)
    (fun p _ => (hs (p^j)).hasSum.mul_left (wt F T p j))
  simpa only [block,trace,coeff,eig,mul_sum,mul_left_comm] using h

lemma sum_model {s : Spectrum} {w : ℝ → ℝ} {T : ℝ}
    (hs : ∀ n, Summable (fun u => coeff s w T u * eig s u n))
    (F : ℝ → ℂ) (b : ℝ) :
    HasSum (fun u => coeff s w T u * model s F b T u)
      (trace s w T 1 * (F 0 + correction F b T) -
        2 * (block F (trace s w) 1 (2*b) T + block F (trace s w) 2 b T)) := by
  have h1 : HasSum (coeff s w T) (trace s w T 1) := by
    simpa only [trace,eig,coeff,if_true,mul_one] using (hs 1).hasSum
  have h := (h1.mul_right (F 0 + correction F b T)).sub
    (((sum_block hs F 1 (2*b)).add (sum_block hs F 2 b)).mul_left 2)
  simpa only [model,mul_sub,mul_add,mul_left_comm] using h


def remainder (s : Spectrum) (w : ℝ → ℝ) (F : ℝ → ℂ) (b T : ℝ) (u : ℕ) :=
  coeff s w T u * (statistic s F T u - model s F b T u)

def WindowBound (w : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ v, |w v| ≤ A * v^2 / (1+v^2)^4

lemma error_estimate {s : Spectrum} {w : ℝ → ℝ} {F : ℝ → ℂ} {b : ℝ}
    (hw : WindowBound w) (hW : WeylUpper s) (he : ExplicitFormula s F b) :
    (∀ᶠ T : ℝ in atTop, Summable (remainder s w F b T)) ∧
    BelowMass (fun T => ‖∑' u, remainder s w F b T u‖) := by
  obtain ⟨A,ha,hw'⟩ := hw
  obtain ⟨C,hc,hW'⟩ := hW
  obtain ⟨B,hb,he'⟩ := he
  have h : ∀ᶠ T : ℝ in atTop, Summable (remainder s w F b T) ∧
      ‖∑' u, remainder s w F b T u‖ / T^2 ≤ (3*A*B*C) / log T := by
    filter_upwards [hW',he',eventually_gt_atTop (1:ℝ)] with T ht hf hT
    have hl := log_pos hT
    have hp : 0 < T := by linarith
    have hd : ∀ u, ‖remainder s w F b T u‖ ≤ (3*A*B/log T) * envelope s T u := by
      intro u
      rw [remainder,norm_mul,coeff,Complex.norm_real,Real.norm_eq_abs,abs_mul]
      refine (mul_le_mul_of_nonneg_left (hf u).2 (by positivity)).trans ?_
      calc
        _ = |harmonic s u| * (B/log T) *
            (|w (s.t u/T)| * (1+|conductorError T (s.t u)|)) := by ring
        _ ≤ |harmonic s u| * (B/log T) * (3*A * bump (s.t u/T)^2) := by
          exact mul_le_mul_of_nonneg_left (log_weight ha.le hw' hT.le _) (by positivity)
        _ = _ := by unfold envelope; ring
    have hs := ht.1.mul_left (3*A*B/log T)
    have hr := Summable.of_norm_bounded hs hd
    refine ⟨hr,?_⟩
    have hg := norm_tsum_le_tsum_norm hr.norm |>.trans (hr.norm.tsum_le_tsum hd hs)
    rw [tsum_mul_left] at hg
    refine (div_le_div_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left ht.2
      (by positivity))) (sq_nonneg T)).trans ?_
    exact le_of_eq (by field_simp)
  refine ⟨h.mono fun _ ht => ht.1,?_⟩
  exact squeeze_zero' (Eventually.of_forall fun _ => by positivity)
    (h.mono fun _ ht => ht.2) (tendsto_const_nhds.div_atTop tendsto_log_atTop)


lemma sum_statistic {s : Spectrum} {w : ℝ → ℝ} {F : ℝ → ℂ} {b T : ℝ}
    (hs : ∀ n, Summable (fun u => coeff s w T u * eig s u n))
    (hr : Summable (remainder s w F b T)) :
    HasSum (fun u => coeff s w T u * statistic s F T u)
      (trace s w T 1 * (F 0 + correction F b T) -
        2 * (block F (trace s w) 1 (2*b) T + block F (trace s w) 2 b T) +
        ∑' u, remainder s w F b T u) := by
  apply ((sum_model hs F b).add hr.hasSum).congr_fun
  intro u
  unfold remainder
  ring

/-- Weighted form of the prime sum in Mertens' first theorem. -/
def PrimeAsymptotic (F : ℝ → ℂ) (b : ℝ) : Prop :=
  Tendsto (correction F b) atTop (𝓝 (test F 0 / 2))

theorem numerator_limit {s : Spectrum} {w : ℝ → ℝ} {F : ℝ → ℂ} {b : ℝ}
    (hs : SpectralSummability s w) (hw : WindowBound w)
    (hW : WeylUpper s) (he : ExplicitFormula s F b) (hp : PrimeAsymptotic F b)
    (hm : Tendsto (fun T : ℝ => trace s w T 1 / (T:ℂ)^2) atTop (𝓝 (massConst w : ℂ)))
    (hc : BelowMass (fun T => ‖block F (trace s w) 1 (2*b) T + block F (trace s w) 2 b T‖)) :
    Tendsto (fun T : ℝ => numerator s w F T / (T:ℂ)^2)
      atTop (𝓝 ((massConst w:ℂ) * orthogonal F)) := by
  obtain ⟨hr,he'⟩ := error_estimate hw hW he
  have h := ((hm.mul (tendsto_const_nhds (x := F 0) |>.add hp)).sub
    ((normalized_limit hc).const_mul 2)).add (normalized_limit he')
  rw [mul_zero,sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards [hs,hr] with T h1 h2
  change _ = (∑' u, coeff s w T u * statistic s F T u) / _
  rw [(sum_statistic h1 h2).tsum_eq]
  ring


/-! ## Assemble the density limit -/

/-- Each field is an obligation for applying the theorem to a specific
family. In particular the trace and explicit formulas are hypotheses. -/
structure Inputs (s : Spectrum) (w : ℝ → ℝ) (F : ℝ → ℂ) (m b : ℝ)
    (K : ℕ → ℕ → ℂ) (D : ℝ → ℝ → ℂ) (z : Zeros) (γ : ℝ → ℕ → ℝ) : Prop where
  window_bound : WindowBound w
  integrable : Integrable (fun v => v * w v)
  positive : 0 < massConst w
  weyl : WeylUpper s
  summable : SpectralSummability s w
  kuznetsov : TraceFormula s w K D
  kloosterman : KloostermanBound K
  kernel : KernelBound D m
  reciprocal : WeightControl (zetaWeight w)
  shifted : ShiftedFormulaBound z γ b F
  ingham : Ingham z
  explicit_formula : ExplicitFormula s F b
  primes : PrimeAsymptotic F b

variable {s : Spectrum} {w : ℝ → ℝ} {F : ℝ → ℂ} {m b : ℝ}
  {K : ℕ → ℕ → ℂ} {D : ℝ → ℝ → ℂ} {z : Zeros} {γ : ℝ → ℕ → ℝ}

theorem density_of_analytic_inputs (hm : 1 ≤ m) (hb : 0 < b)
    (hs : b < 2-2/(2*m+1)) (hc : Continuous F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (h : Inputs s w F m b K D z γ) :
    Tendsto (average s w F) atTop (𝓝 (orthogonal F)) := by
  have hmass := mass_limit h.integrable h.reciprocal hm h.kloosterman h.kernel h.kuznetsov
  have hblocks := block_limits hm hb hs (bounded_test hc hf) h.kloosterman h.kernel h.kuznetsov
    h.reciprocal h.shifted h.ingham
  have hnum := numerator_limit h.summable h.window_bound h.weyl h.explicit_formula h.primes
    hmass hblocks
  have hne := Complex.ofReal_ne_zero.mpr h.positive.ne'
  have hlim := hnum.div hmass hne
  rw [mul_div_cancel_left₀ _ hne] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht.ne')) _ _

open scoped ContDiff

/-- The harmonic version of Theorem 1.2, conditional on the listed inputs.
R = T², with T going to infinity through the odd positive integers. -/
theorem theorem12_reduction {h : ℂ → ℂ} {M : ℕ} (hM : 4 ≤ M) (hb : 0 < b)
    (hs : b < 2-2/(2*(M:ℝ)+1)) (hc : ContDiff ℝ ∞ F)
    (hf : tsupport F ⊆ Set.Icc (-b) b)
    (inputs : Inputs s (window h) F M b K D z γ) :
    Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
      atTop (𝓝 (F 0 + test F 0 / 2)) := by
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  exact (density_of_analytic_inputs hm hb hs hc.continuous hf inputs).comp
    (tendsto_natCast_atTop_atTop.comp ho)

#print axioms weighted_zeros
#print axioms offDiag_bound
#print axioms prime_continuous
#print axioms mass_limit
#print axioms theorem12_reduction

end Maass.Density
