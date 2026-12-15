import Maass.Cosets

/-!
# The Fourier coefficient of a Poincaré series

The phase comes from the top left entry and the translation needed to
straighten the bottom row. We integrate over an actual period, including
all integer translates. Heights and frequencies use the convention e(nx).
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter Topology
namespace Maass.Kuz

def e (x : ℝ) := Complex.exp (2*π*Complex.I*x)

lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by
  rw [e,e,e,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma e_int (k : ℤ) : e k = 1 := by
  rw [e, Complex.ofReal_intCast,mul_comm,Complex.exp_int_mul_two_pi_mul_I]

def point (x y : ℝ) : ℂ := x + y*Complex.I

@[simp] lemma re_point (x y : ℝ) : (point x y).re = x := by simp [point]
@[simp] lemma im_point (x y : ℝ) : (point x y).im = y := by simp [point]

def seed (F : ℝ → ℂ) (n : ℕ) (z : ℂ) := F (n*z.im) * e (n*z.re)
def radiusSq (n c : ℕ) : ℝ := n/(c:ℝ)^2
def orbital (F : ℝ → ℂ) (r y x : ℝ) : ℂ :=
  let z := -(r:ℂ)/point x y
  F z.im * e (z.re-x)

variable {c : ℕ} [NeZero c] (F : ℝ → ℂ) (n : ℕ)

def phase (n : ℕ) (u : (ZMod c)ˣ) :=
  ZMod.stdAddChar (u.val*1 + (u⁻¹).val*(n:ZMod c))

lemma phase_eq (u : (ZMod c)ˣ) :
    phase n u = e (u.val.val/(c:ℝ) + n*((a0 u:ℝ)/c)) := by
  let j : ℤ := (u.val.val:ℤ) + (n:ℤ)*a0 u
  have h : u.val*1 + (u⁻¹).val*(n:ZMod c) = (j:ZMod c) := by simp [j,a0,mul_comm]
  rw [phase,h,ZMod.stdAddChar_coe,e]
  dsimp only [j]
  push_cast
  ring_nf

lemma scaled_frac (u : (ZMod c)ˣ) (k : ℤ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (n:ℂ)*frac (rep u k) (point x y) =
      ↑((n:ℝ)*((a0 u:ℝ)/c)) + (-(radiusSq n c:ℂ)/point (x+k+u.val.val/(c:ℝ)) y) := by
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have h : point x y + (row u k:ℂ)/c = point (x+k+u.val.val/(c:ℝ)) y := by
    unfold point row
    push_cast
    field_simp
    ring
  rw [rep_frac _ _ _ (by simpa using hy),h,radiusSq]
  push_cast
  ring

lemma translate (u : (ZMod c)ˣ) (k : ℤ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    e (-x) * seed F n (frac (rep u k) (point x y)) =
      phase n u * orbital F (radiusSq n c) y (x + k + u.val.val/(c:ℝ)) := by
  have hr := congrArg Complex.re (scaled_frac n u k x hy)
  have hi := congrArg Complex.im (scaled_frac n u k x hy)
  simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,zero_add,sub_zero] at hr hi
  rw [seed,hr,hi,phase_eq,orbital]
  rw [mul_left_comm,← e_add, mul_left_comm (e _) (F _), ← e_add]
  congr 1
  conv_rhs => rw [← mul_one (e _), ← e_int k, ← e_add]
  congr 1
  ring


/-- A lower cutoff suffices for local finiteness at any positive height. -/
structure Cutoff (F : ℝ → ℂ) : Prop where
  cont : Continuous F
  small : ∃ a : ℝ, 0 < a ∧ ∀ x < a, F x = 0

lemma point_ne (x : ℝ) {y : ℝ} (hy : 0 < y) : point x y ≠ 0 := by
  intro he
  exact hy.ne' (by simpa using congrArg Complex.im he)

lemma orb_cont (hf : Continuous F) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    Continuous (orbital F r y) := by
  have hd : Continuous (fun x => -(r:ℂ)/point x y) :=
    continuous_const.div (by unfold point; fun_prop) (fun x => point_ne x hy)
  unfold orbital e
  fun_prop

lemma orb_bound {a : ℝ} (ha : 0 < a) (hF : ∀ x < a, F x = 0)
    {r y x : ℝ} (hy : 0 < y) (hne : orbital F r y x ≠ 0) :
    |x| ≤ |r|/a ∧ y ≤ |r|/a := by
  have hn : a ≤ (-(r:ℂ)/point x y).im := by
    by_contra! hh
    exact hne (by simp [orbital,hF _ hh])
  have hm := hn.trans (Complex.im_le_norm _)
  rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    le_div_iff₀ (norm_pos_iff.mpr (point_ne _ hy)),mul_comm,← le_div_iff₀ ha] at hm
  constructor
  · simpa using (Complex.abs_re_le_norm (point x y)).trans hm
  · simpa using (Complex.im_le_norm (point x y)).trans hm

lemma orb_int (hf : Cutoff F) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (orbital F r y) := by
  obtain ⟨a,ha,h⟩ := hf.small
  apply (orb_cont F hf.cont r hy).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(|r|/a)) (b := |r|/a)) ?_
  exact fun _ hx => abs_le.mp (orb_bound F ha h hy hx).1

open Finset

lemma period (f : ℝ → ℂ) (hf : Integrable f) (t : ℝ) :
    (∫ x in Set.Ioc (0:ℝ) 1, ∑' k : ℤ, f (x + k + t)) = ∫ x, f x := by
  have hs := (hf.comp_add_right t).hasSum_intervalIntegral_comp_add_int
  have hs' := (hf.comp_add_right t).norm.hasSum_intervalIntegral_comp_add_int.summable
  simp only [intervalIntegral.integral_of_le zero_le_one,integral_add_right_eq_self] at hs hs'
  rw [← integral_tsum_of_summable_integral_norm (fun k : ℤ =>
    ((hf.comp_add_right t).comp_add_right (k:ℝ)).integrableOn) hs']
  exact hs.tsum_eq


lemma orb_period_int (hf : Cutoff F) (r t : ℝ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => ∑' k : ℤ, orbital F r y (x + k + t)) (Set.Ioc 0 1) := by
  obtain ⟨a,ha,h⟩ := hf.small
  obtain ⟨N,hN⟩ := exists_nat_gt (|r|/a + |t| + 1)
  let s := Icc (-(N:ℤ)) (N:ℤ)
  let f (k : ℤ) (x : ℝ) := orbital F r y (x+k+t)
  have hi (k : ℤ) (_ : k ∈ s) : Integrable (f k) (volume.restrict (Set.Ioc 0 1)) :=
    (((orb_int F hf r hy).comp_add_right t).comp_add_right (k:ℝ)).integrableOn
  apply (integrable_finset_sum s hi).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  refine (tsum_eq_sum (s := s) (fun k hk => ?_)).symm
  by_contra hne
  obtain ⟨hl,hu⟩ := abs_le.mp (orb_bound F ha h hy hne).1
  have h' : -(N:ℝ) ≤ (k:ℝ) ∧ (k:ℝ) ≤ N := by
    constructor <;> linarith [hx.1,hx.2,le_abs_self t,neg_le_abs t]
  exact hk (mem_Icc.mpr (by exact_mod_cast h'))

def shell (F : ℝ → ℂ) (n c : ℕ) [NeZero c] (y x : ℝ) : ℂ :=
  ∑ u : (ZMod c)ˣ, ∑' k : ℤ, seed F n (frac (rep u k) (point x y))

def radial (F : ℝ → ℂ) (r y : ℝ) := ∫ x, orbital F r y x

lemma shell_elt (x : ℝ) {y : ℝ} (hy : 0 < y) :
    e (-x) * shell F n c y x =
      ∑ u : (ZMod c)ˣ, phase n u *
        ∑' k : ℤ, orbital F (radiusSq n c) y (x + k + u.val.val/(c:ℝ)) := by
  simp only [shell,mul_sum,← tsum_mul_left,translate F n _ _ x hy]

lemma shell_fourier (hf : Cutoff F) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => e (-x)*shell F n c y x) (Set.Ioc 0 1) ∧
    (∫ x in Set.Ioc (0:ℝ) 1, e (-x)*shell F n c y x) =
      Maass.Kloosterman.K (1:ZMod c) n * radial F (radiusSq n c) y := by
  let f (u : (ZMod c)ˣ) (x : ℝ) := phase n u *
    ∑' k : ℤ, orbital F (radiusSq n c) y (x + k + u.val.val/(c:ℝ))
  have hi (u : (ZMod c)ˣ) (_ : u ∈ univ) :
      Integrable (f u) (volume.restrict (Set.Ioc 0 1)) :=
    (orb_period_int F hf _ _ hy).const_mul _
  simp_rw [shell_elt F n _ hy]
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi,Maass.Kloosterman.K,sum_mul]
  refine sum_congr rfl (fun u _ => ?_)
  dsimp only [f]
  erw [integral_const_mul,period _ (orb_int F hf _ hy)]
  rfl


lemma parabolic (y : ℝ) :
    IntegrableOn (fun x => e (-x)*seed F n (point x y)) (Set.Ioc 0 1) ∧
    (∫ x in Set.Ioc (0:ℝ) 1, e (-x)*seed F n (point x y)) = if n = 1 then F y else 0 := by
  let k : ℤ := n - 1
  let z : ℂ := k * (2*π*Complex.I)
  have hh (x : ℝ) : e (-x) * seed F n (point x y) = F (n*y) * Complex.exp (z*x) := by
    rw [seed,re_point,im_point,mul_left_comm,← e_add,e]
    dsimp only [z,k]
    push_cast
    ring_nf
  simp_rw [hh]
  refine ⟨(show Continuous (fun x : ℝ => F (n*y) * Complex.exp (z*x)) by
    fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self,?_⟩
  split_ifs with h
  · subst n
    simp [z,k,Real.volume_real_Ioc]
  · have hk : k ≠ 0 := by unfold k; omega
    have hn : z ≠ 0 := by
      unfold z
      exact mul_ne_zero (by exact_mod_cast hk) (mul_ne_zero (by exact_mod_cast (show 2*π ≠ 0 by positivity)) Complex.I_ne_zero)
    erw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,
      integral_exp_mul_complex hn]
    simp [z,Complex.exp_int_mul_two_pi_mul_I]

def poincare (F : ℝ → ℂ) (n : ℕ) (y x : ℝ) :=
  seed F n (point x y) + ∑' m : ℕ, shell F n (m+1) y x

def coeff (P : ℝ → ℝ → ℂ) (y : ℝ) := ∫ x in Set.Ioc (0:ℝ) 1, e (-x)*P y x

lemma large_c (hf : Cutoff F) {b : ℝ} (hb : 0 < b) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ y ≥ b, (∀ x, e (-x)*shell F n (m+1) y x = 0) ∧
      radial F (radiusSq n (m+1)) y = 0 := by
  obtain ⟨a,ha,h⟩ := hf.small
  obtain ⟨N,hN⟩ := exists_nat_gt (n/(b*a))
  refine ⟨N,fun m hm y hy => ?_⟩
  have he (x : ℝ) : orbital F (radiusSq n (m+1)) y x = 0 := by
    by_contra hn
    have hle := hy.trans (orb_bound F ha h (hb.trans_le hy) hn).2
    unfold radiusSq at hle
    rw [abs_of_nonneg (by positivity),le_div_iff₀ ha,le_div_iff₀ (by positivity),
      mul_comm,← le_div_iff₀ (by positivity : 0 < b*a)] at hle
    have h1 : (N:ℝ) ≤ m := by exact_mod_cast hm
    push_cast at hle
    nlinarith [hN.trans_le h1]
  exact ⟨fun x => by simp [shell_elt F n _ (hb.trans_le hy),he],by simp [radial,he]⟩

lemma first_coeff (hf : Cutoff F) {b : ℝ} (hb : 0 < b) :
    ∃ N : ℕ, (∀ m ≥ N, ∀ y ≥ b, radial F (radiusSq n (m+1)) y = 0) ∧
      ∀ y ≥ b, coeff (poincare F n) y =
      (if n = 1 then F y else 0) + ∑ m ∈ range N,
        Maass.Kloosterman.K (1:ZMod (m+1)) n * radial F (radiusSq n (m+1)) y := by
  obtain ⟨N,hN⟩ := large_c F n hf hb
  refine ⟨N,fun m hm y hy => (hN m hm y hy).2,fun y hy => ?_⟩
  have h (x : ℝ) : e (-x) * poincare F n y x = e (-x)*seed F n (point x y) +
      ∑ m ∈ range N, e (-x)*shell F n (m+1) y x := by
    rw [poincare,mul_add,← tsum_mul_left]
    exact congrArg (_ + ·) (tsum_eq_sum fun m hm => (hN m (by simpa using hm) _ hy).1 x)
  have hi (m : ℕ) (_ : m ∈ range N) :=
    (shell_fourier (c := m+1) F n hf (hb.trans_le hy)).1
  simp only [coeff,h]
  rw [integral_add (parabolic F n y).1 (integrable_finset_sum _ hi),
    (parabolic F n y).2,integral_finset_sum _ hi]
  exact congrArg (_ + ·) (sum_congr rfl fun m _ => (shell_fourier F n hf (hb.trans_le hy)).2)

#print axioms first_coeff

end Maass.Kuz
