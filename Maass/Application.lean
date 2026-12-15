import Maass.LevelOne

/-! # The zeta function and the Paley–Wiener weight in the application -/

noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset MeasureTheory
open scoped ContDiff
namespace Maass.Density

/-! ## Multiplicities for ζ and its completed function -/

lemma strip_ne {z : ℂ} (h : z.re ∈ Set.Ioo 0 1) : z ≠ 0 ∧ z ≠ 1 := by
  constructor
  · intro hz
    simp [hz] at h
  · intro hz
    simp [hz] at h

lemma xi_zero_iff {z : ℂ} (h : z.re ∈ Set.Ioo 0 1) :
    xi z = 0 ↔ riemannZeta z = 0 := by
  obtain ⟨h0,h1⟩ := strip_ne h
  rw [xi_eq h0 h1,riemannZeta_def_of_ne_zero h0]
  simp [h0,sub_ne_zero.mpr h1,Complex.Gammaℝ_ne_zero_of_re_pos h.1]

lemma zeta_order {z : ℂ} (h : z.re ∈ Set.Ioo 0 1) :
    analyticOrderNatAt xi z = analyticOrderNatAt riemannZeta z := by
  obtain ⟨h0,h1⟩ := strip_ne h
  let f := fun s : ℂ => (Complex.Gammaℝ s)⁻¹ / (s*(s-1))
  have hn : z*(z-1) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr h1)
  have hf : AnalyticAt ℂ f z := by
    have hd := Complex.differentiable_Gammaℝ_inv
    exact (hd.differentiableOn.analyticOnNhd isOpen_univ z (Set.mem_univ _)).div
      (by fun_prop) hn
  have he : riemannZeta =ᶠ[𝓝 z] xi * f := by
    filter_upwards [eventually_ne_nhds h0,eventually_ne_nhds h1] with s hs ht
    rw [Pi.mul_apply,xi_eq hs ht,riemannZeta_def_of_ne_zero hs]
    unfold f
    rw [← mul_div_assoc, mul_assoc,mul_div_cancel_left₀ _ (mul_ne_zero hs (sub_ne_zero.mpr ht)),
      div_eq_mul_inv]
  have hf0 : f z ≠ 0 :=
    div_ne_zero (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos h.1)) hn
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr he,analyticOrderAt_mul (xi_entire z (Set.mem_univ _)) hf,
    hf.analyticOrderAt_eq_zero.mpr hf0,add_zero]

theorem zeta_multiplicity {V : ℝ} {z : ℂ} (hz : z.re ∈ Set.Ioo 0 1) (hv : |z.im| ≤ V)
    (h0 : riemannZeta z = 0) :
    ((range (copies V).card).filter fun i => rhoAt V i = z).card =
      analyticOrderNatAt riemannZeta z := by
  rw [← zeta_order hz]
  exact multiplicity ⟨hz,hv,(xi_zero_iff hz).mpr h0⟩

lemma reflect_order (z : ℂ) :
    analyticOrderNatAt xi (1-z) = analyticOrderNatAt xi z := by
  let g := fun s : ℂ => 1-s
  have hg : AnalyticAt ℂ g z := by unfold g; fun_prop
  have hd : deriv g z ≠ 0 := ((hasDerivAt_id' z).const_sub 1).deriv.trans_ne (neg_ne_zero.mpr one_ne_zero)
  have he : xi ∘ g = xi := funext xi_reflect
  have ht := analyticOrderAt_comp_of_deriv_ne_zero (f := xi) hg hd
  rw [he] at ht
  exact congrArg ENat.toNat ht.symm

abbrev ZeroCopy := Σ _ : ℂ, ℕ

def reflect (q : ZeroCopy) : ZeroCopy := ⟨1-q.1, q.2⟩

lemma reflect_mem {q : ZeroCopy} {V : ℝ} (hq : q ∈ copies V) : reflect q ∈ copies V := by
  obtain ⟨hz,hk⟩ := mem_sigma.mp hq
  obtain ⟨⟨h0,h1⟩,ht,he⟩ := (finite_zeros V).mem_toFinset.mp hz
  refine mem_sigma.mpr ⟨(finite_zeros V).mem_toFinset.mpr ?_,?_⟩
  · refine ⟨?_,?_,(xi_reflect _).trans he⟩
    · simp only [Set.mem_Ioo,reflect,Complex.sub_re,Complex.one_re]
      constructor <;> linarith
    · simpa [reflect] using ht
  · simpa only [reflect,reflect_order] using hk

def rightZeros (V σ : ℝ) := (copies V).filter fun q => σ ≤ q.1.re

def encode (q : ZeroCopy) : ZeroCopy × Bool :=
  if 1/2 ≤ q.1.re then (q,true) else (reflect q,false)

lemma encode_injective : Function.Injective encode := by
  apply Function.LeftInverse.injective
    (g := fun p : ZeroCopy × Bool => if p.2 then p.1 else reflect p.1)
  rintro ⟨z,k⟩
  unfold encode
  split <;> simp [reflect]

lemma encode_mem {q : ZeroCopy} {V σ : ℝ} (hq : q ∈ copies V)
    (hs : σ ≤ 1/2 + |q.1.re - 1/2|) : encode q ∈ rightZeros V σ ×ˢ univ := by
  unfold encode
  split
  next h =>
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hq,by linarith⟩,mem_univ _⟩
  next h =>
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))] at hs
    refine mem_product.mpr ⟨mem_filter.mpr ⟨reflect_mem hq,?_⟩,mem_univ _⟩
    simp only [reflect,Complex.sub_re,Complex.one_re]
    linarith

/-- Both signs of the ordinate are retained. Reflection about the critical
line preserves the analytic order even for a multiple zero. -/
theorem reflected_le (V σ : ℝ) : reflectedCount V σ ≤ (rightZeros V σ).card * 2 := by
  let S := (range (copies V).card).filter fun i => σ ≤ 1/2 + |(rhoAt V i).re - 1/2|
  have hc : (rightZeros V σ ×ˢ (univ : Finset Bool)).card = (rightZeros V σ).card * 2 :=
    by simp
  rw [← hc]
  change S.card ≤ _
  let index : ↥S → Fin (copies V).card := fun i => ⟨i.val,mem_range.mp (mem_filter.mp i.property).1⟩
  let f : ↥S → ↥(rightZeros V σ ×ˢ (univ : Finset Bool)) := fun i =>
    ⟨encode (((copies V).equivFin.symm (index i)).val),by
      refine encode_mem (Subtype.property _) ?_
      have h := (mem_filter.mp i.property).2
      rwa [rhoAt,dif_pos (mem_range.mp (mem_filter.mp i.property).1)] at h⟩
  apply card_le_card_of_injective (f := f)
  intro i j he
  have hh : index i = index j := (copies V).equivFin.symm.injective
    (Subtype.ext (encode_injective (congrArg Subtype.val he)))
  exact Subtype.ext (congrArg Fin.val hh)

/-- Classical zero density to the right of the threshold, at height V. -/
def RightDensity : Prop :=
  ∀ σ ∈ Set.Icc (1/2:ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ V : ℝ in atTop,
    ((rightZeros V σ).card:ℝ) ≤ C * V^(3*(1-σ)/(2-σ)) * log V ^ 5

theorem reflect_density (h : RightDensity) : ZetaDensity := by
  intro σ hs
  obtain ⟨C,hc,hC⟩ := h σ hs
  refine ⟨C*2,by positivity,?_⟩
  filter_upwards [hC] with V hV
  have he : (reflectedCount V σ:ℝ) ≤ (rightZeros V σ).card * (2:ℝ) :=
    by exact_mod_cast reflected_le V σ
  exact he.trans ((mul_le_mul_of_nonneg_right hV (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

#print axioms zeta_multiplicity
#print axioms reflect_density

/-! ## Conditions on the weight from Section 1.2 -/

open scoped ComplexConjugate

/-- Analytic continuation of a real even square root. The band condition
is stated by giving the inverse Fourier integral of h on the complex plane. -/
structure PaleyWiener (h : ℂ → ℂ) (M : ℕ) : Prop where
  square : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ Function.Even g ∧
    (∀ x : ℝ, conj (g x) = g x) ∧ ∀ z, h z = g z ^ 2
  nonzero : ∃ z, h z ≠ 0
  vanish : ∀ j < 2*M, iteratedDeriv j h 0 = 0
  band : ∃ H : ℝ → ℂ, Integrable H ∧ Function.support H ⊆ Set.Icc (-(1/4)) (1/4) ∧
    ∀ z, h z = test H z

variable {h : ℂ → ℂ} {M : ℕ}

lemma entire_analytic {g : ℂ → ℂ} (hd : Differentiable ℂ g) :
    AnalyticOnNhd ℂ g Set.univ :=
  hd.differentiableOn.analyticOnNhd isOpen_univ

lemma line_unique {g f : ℂ → ℂ} (hg : Differentiable ℂ g) (hf : Differentiable ℂ f)
    (a : ℂ) (ha : a ≠ 0) (he : ∀ x : ℝ, g (x*a) = f (x*a)) : g = f := by
  have ht : Tendsto (fun x : ℝ => (x:ℂ)*a) (𝓝[≠] 0) (𝓝[≠] 0) := by
    have hh : Continuous (fun x : ℝ => (x:ℂ)*a) := by fun_prop
    have h₀ : ContinuousWithinAt (fun x : ℝ => (x:ℂ)*a) {0}ᶜ 0 := hh.continuousWithinAt
    have hm : Set.MapsTo (fun x : ℝ => (x:ℂ)*a) {0}ᶜ {0}ᶜ := by
      intro x hx
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) ha
    simpa using h₀.tendsto_nhdsWithin hm
  apply (entire_analytic hg).eq_of_frequently_eq (entire_analytic hf) (z₀ := 0)
  intro hn
  obtain ⟨x,hx⟩ := (ht.eventually hn).exists
  exact hx (he x)

lemma root_real {g : ℂ → ℂ} (hd : Differentiable ℂ g) (he : Function.Even g)
    (hr : ∀ x : ℝ, conj (g x) = g x) (v : ℝ) :
    ∃ r : ℝ, g (v*Complex.I) = r := by
  have hc : Differentiable ℂ (conj ∘ g ∘ conj) := by
    intro z
    simpa using (hd (conj z)).conj_conj
  have hh := line_unique hc hd 1 one_ne_zero (by intro x; simp [hr x])
  apply Complex.conj_eq_iff_real.mp
  simpa [he _] using congrFun hh (v*Complex.I)

lemma factor_entire (hd : Differentiable ℂ h) {n : ℕ} (hv : ∀ j < n, iteratedDeriv j h 0 = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, h z = z^n * g z := by
  have ha := entire_analytic hd 0 (Set.mem_univ _)
  obtain ⟨g,hg,he⟩ := (natCast_le_analyticOrderAt ha (n := n)).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr hv)
  simp only [sub_zero,smul_eq_mul] at he
  let f := fun z : ℂ => if z = 0 then g z else h z / z^n
  refine ⟨f,?_,?_⟩
  · intro z
    by_cases hz : z = 0
    · subst z
      apply hg.differentiableAt.congr_of_eventuallyEq
      filter_upwards [he] with x hx
      unfold f
      split
      · rfl
      next hx' => rw [hx,mul_div_cancel_left₀ _ (pow_ne_zero _ hx')]
    · apply ((hd z).div (differentiableAt_id.pow n) (pow_ne_zero _ hz)).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with x hx
      exact if_neg hx
  · intro z
    unfold f
    split
    next hz => subst z; exact he.self_of_nhds
    next hz => rw [mul_div_cancel₀ _ (pow_ne_zero n hz)]

lemma band_growth {H : ℝ → ℂ} (hi : Integrable H)
    (hs : Function.support H ⊆ Set.Icc (-(1/4)) (1/4)) (v : ℝ) :
    ‖test H (v*Complex.I)‖ ≤ (lOne H + 1) * exp (π/2*|v|) := by
  have hb : ∀ x : ℝ, ‖H x * Complex.exp (2*π*Complex.I*x*(v*Complex.I))‖ ≤
      ‖H x‖ * exp (π/2*|v|) := by
    intro x
    rw [norm_mul,Complex.norm_exp]
    by_cases h : H x = 0
    · simp [h]
    have hx := hs h
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply exp_le_exp.mpr
    have he : (2*π*Complex.I*(x:ℂ)*(v*Complex.I)).re = -2*π*x*v := by
      simp [Complex.mul_re,Complex.mul_im]
    rw [he]
    have hx' : |x| ≤ 1/4 := abs_le.mpr hx
    calc
      _ ≤ |-2*π*x*v| := le_abs_self _
      _ = 2*π*|x| * |v| := by simp [abs_mul,abs_of_pos pi_pos]
      _ ≤ 2*π*(1/4)*|v| := by gcongr
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le (hi.norm.mul_const (exp (π/2*|v|)))
    (Eventually.of_forall hb)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le

theorem PaleyWiener.data (hw : PaleyWiener h M) : WeightData h M := by
  obtain ⟨g,hd,he,hr,hg⟩ := hw.square
  have hh : Differentiable ℂ h := by
    rw [funext hg]
    exact hd.pow 2
  have hr' : ∀ v : ℝ, ∃ r : ℝ, h (v*Complex.I) = ↑(r^2) := by
    intro v
    obtain ⟨r,h⟩ := root_real hd he hr v
    exact ⟨r,by rw [hg,h,Complex.ofReal_pow]⟩
  refine ⟨?_,factor_entire hh hw.vanish,?_,?_,?_⟩
  · intro z
    rw [hg,hg,he]
  · intro v
    obtain ⟨r,h⟩ := hr' v
    rw [h,Complex.ofReal_re]
    exact sq_nonneg _
  · by_contra! hn
    have hz := line_unique hh (differentiable_const (0:ℂ)) Complex.I Complex.I_ne_zero (by
      intro v
      obtain ⟨r,hr⟩ := hr' v
      have ht := hn v
      rw [hr,Complex.ofReal_re] at ht
      simp [hr,ht])
    obtain ⟨z,hz'⟩ := hw.nonzero
    exact hz' (congrFun hz z)
  · obtain ⟨H,hi,hs,hH⟩ := hw.band
    refine ⟨lOne H+1,add_pos_of_nonneg_of_pos (integral_nonneg fun _ => norm_nonneg _) one_pos,?_⟩
    intro v
    rw [hH]
    exact band_growth hi hs v

#print axioms PaleyWiener.data


/-! ## Truncating the full shifted zeta formula -/

def zeroPair (F : ℝ → ℂ) (T t : ℝ) (q : ZeroCopy) :=
  pair F T t (q.1.re - 1/2) q.1.im

def zeroSumAt (F : ℝ → ℂ) (T t V : ℝ) := ∑ q ∈ copies V, zeroPair F T t q

theorem cutoff_sum (F : ℝ → ℂ) (T t : ℝ) :
    zeroTerms F zetaZeros disp ordinate T t = zeroSumAt F T t (height T) := by
  let S := copies (height T)
  apply sum_bij (fun i hi => (S.equivFin.symm ⟨i,mem_range.mp hi⟩).val)
  · exact fun _ _ => Subtype.property _
  · intro i hi j hj he
    exact congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext he))
  · intro q hq
    refine ⟨(S.equivFin ⟨q,hq⟩).val,mem_range.mpr (Fin.isLt _),?_⟩
    exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨q,hq⟩)
  · intro i hi
    have hi' : i < (copies (height T)).card := mem_range.mp hi
    simp only [disp,ordinate,rhoAt,dif_pos hi']
    rfl

theorem copies_bound (hz : RightDensity) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ V : ℝ in atTop, ((copies V).card:ℝ) ≤ C * V^2 := by
  obtain ⟨C,hc,h⟩ := reflect_density hz (1/2) (by constructor <;> norm_num)
  have he := (power_log (r := 1) (by norm_num) 5).eventually (gt_mem_nhds zero_lt_one)
  refine ⟨C,hc,?_⟩
  filter_upwards [h,he,eventually_gt_atTop (0:ℝ)] with V hv hl hp
  have hr : reflectedCount V (1/2) = (copies V).card := by
    unfold reflectedCount
    rw [filter_true_of_mem (by intro i _; exact le_add_of_nonneg_right (abs_nonneg _)),card_range]
  rw [hr,show 3*(1-(1/2:ℝ))/(2-1/2) = 1 by norm_num,mul_assoc] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left ((div_lt_one (by positivity : 0 < V^2)).mp hl).le hc)

variable {F : ℝ → ℂ} {b T t V : ℝ}

lemma fourth_decay (hc : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hb : 0 < b) (hr : b < 2) (ht : 1 < T) (hl : 1 < log T)
    {d a : ℝ} (hd : |d| ≤ 1/2) (ha : 0 < V) (hv : V ≤ 2*|a|) :
    ‖shift F T d a‖ ≤ 16 * shiftSize (deriv (deriv F)) * T^2 / V^4 := by
  have hs : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc (Set.Subset.trans subset_closure hf)
  let u := (↑(2*log T:ℝ):ℂ) * (d + Complex.I*a)
  have h1 := (contDiff_infty_iff_deriv.mp hc).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2
  have he : ‖shift F T d a‖ * ‖u‖^2 = ‖shift (deriv (deriv F)) T d a‖ := by
    change ‖laplace F u‖ * _ = ‖laplace _ u‖
    rw [sq,← mul_assoc,← norm_mul,← norm_mul,laplace_parts hc hs,neg_mul,
      laplace_parts h1 hs.deriv,neg_neg]
  have him : u.im = 2*log T*a := by simp [u,Complex.mul_im]
  have hu : |a| ≤ ‖u‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm u)
    rw [him,abs_mul,abs_of_pos (by linarith : 0 < 2*log T)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  have hsize := shiftSize_nonneg (deriv (deriv F))
  have hupper := shift_decay h2 (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hf))
    hl (zero_lt_one.trans ht) d a
  rw [bump,← div_eq_mul_inv,le_div_iff₀ (by positivity),← he] at hupper
  have hx : V^4 ≤ 16 * (‖u‖^2 * (1+a^2)) := by
    calc
      _ ≤ (2*|a|)^4 := by gcongr
      _ = 16*(|a|^2 * a^2) := by rw [mul_pow,show |a|^4 = (|a|^2)^2 by ring,sq_abs]; ring
      _ ≤ _ := by gcongr; linarith
  have hb' : T^(2*b*|d|) ≤ T^2 := by
    rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_le ht.le (by nlinarith)
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hb' hsize]

#print axioms fourth_decay

lemma copies_subset {V U : ℝ} (h : V ≤ U) : copies V ⊆ copies U := by
  intro q hq
  obtain ⟨hz,hk⟩ := mem_sigma.mp hq
  obtain ⟨hs,ht,he⟩ := (finite_zeros V).mem_toFinset.mp hz
  exact mem_sigma.mpr ⟨(finite_zeros U).mem_toFinset.mpr ⟨hs,ht.trans h,he⟩,hk⟩

lemma shell_zero (hc : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hb : 0 < b) (hr : b < 2) (ht : 1 < T) (hl : 1 < log T)
    (ha : 0 < V) (hv : 2*|t| ≤ V) (q : ZeroCopy) (hq : q ∈ copies (2*V) \ copies V) :
    ‖zeroPair F T t q‖ ≤ 32 * shiftSize (deriv (deriv F)) * T^2 / V^4 := by
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hq
  obtain ⟨hz,hk⟩ := mem_sigma.mp hu
  obtain ⟨hs,_,he⟩ := (finite_zeros (2*V)).mem_toFinset.mp hz
  have hh : V < |q.1.im| := by
    by_contra! h
    exact hn (mem_sigma.mpr ⟨(finite_zeros V).mem_toFinset.mpr ⟨hs,h,he⟩,hk⟩)
  have hd : |q.1.re - 1/2| ≤ 1/2 := by
    obtain ⟨h1,h2⟩ := hs
    rw [abs_le]
    constructor <;> linarith
  have h1 : V ≤ 2 * |q.1.im - t| := by linarith [abs_sub_abs_le_abs_sub q.1.im t]
  have h2 : V ≤ 2 * |q.1.im + t| := by
    have h := abs_sub_abs_le_abs_sub q.1.im (-t)
    rw [abs_neg,sub_neg_eq_add] at h
    linarith
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add (fourth_decay hc hf hb hr ht hl hd ha h1)
    (fourth_decay hc hf hb hr ht hl hd ha h2)).trans_eq (by ring)

lemma zero_shell_bound (hc : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hb : 0 < b) (hr : b < 2) (ht : 1 < T) (hl : 1 < log T)
    (ha : 0 < V) (hv : 2*|t| ≤ V)
    {C : ℝ} (h : ((copies (2*V)).card:ℝ) ≤ C * (2*V)^2) :
    ‖zeroSumAt F T t (2*V) - zeroSumAt F T t V‖ ≤
      (128*C*shiftSize (deriv (deriv F)))*T^2/V^2 := by
  unfold zeroSumAt
  rw [← sum_sdiff_eq_sub (copies_subset (show V ≤ 2*V by linarith))]
  have hd := shiftSize_nonneg (deriv (deriv F))
  refine (norm_sum_le _ _).trans ((sum_le_sum (shell_zero hc hf hb hr ht hl ha hv)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hh : ((copies (2*V) \ copies V).card:ℝ) ≤ C * (2*V)^2 :=
    le_trans (by exact_mod_cast card_le_card (sdiff_subset (s := copies (2*V)) (t := copies V))) h
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by field_simp; ring)

lemma dyadic_limit_bound {f : ℝ → ℂ} {L : ℂ} {U D : ℝ}
    (hu : 0 < U) (hd : 0 ≤ D) (hl : Tendsto f atTop (𝓝 L))
    (hs : ∀ V ≥ U, ‖f (2*V) - f V‖ ≤ D/V^2) :
    ‖L - f U‖ ≤ 2*D/U^2 := by
  have hstep (n : ℕ) (V : ℝ) (hv : U ≤ V) :
      ‖f (2^n*V) - f V‖ ≤ 2*D/V^2 := by
    induction n generalizing V with
    | zero => simpa using (show 0 ≤ 2*D/V^2 by positivity)
    | succ n ih =>
      have hp := hu.trans_le hv
      rw [pow_succ,mul_assoc]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (f (2*V)) _).trans ?_
      exact (add_le_add (ih _ (by linarith)) (hs V hv)).trans (by field_simp; linarith)
  have hh := (tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 2 by norm_num)).atTop_mul_const hu
  exact le_of_tendsto ((hl.comp hh).sub_const (f U)).norm
    (Eventually.of_forall fun n => hstep n U le_rfl)

#print axioms zero_shell_bound

/-- Full shifted explicit formula, with the zeros summed by height and
with a logarithmic bound for the archimedean terms at every shift. -/
def FullZetaFormula (F : ℝ → ℂ) (b : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, ∃ L : ℂ,
    Tendsto (zeroSumAt F T t) atTop (𝓝 L) ∧
    ‖2 * (primePoly F b T t + zetaPowers F b T t) + L - pole F T t‖ ≤
      A * (1 + log (1+|t|))

theorem zeta_cutoff (hc : ContDiff ℝ ∞ F) (hf : tsupport F ⊆ Set.Icc (-b) b)
    (hb : 0 < b) (hr : b < 2) (hz : RightDensity) (h : FullZetaFormula F b) :
    ZetaFormula F zetaZeros disp ordinate b := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨C,hc',hC⟩ := copies_bound hz
  obtain ⟨U,hu⟩ := eventually_atTop.mp hC
  let D := 128*C*shiftSize (deriv (deriv F))
  have hd : 0 ≤ D := by unfold D; have := shiftSize_nonneg (deriv (deriv F)); positivity
  refine ⟨5*A+2*D,by positivity,?_⟩
  filter_upwards [hA,tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    eventually_ge_atTop (2:ℝ),height_limit.eventually (eventually_ge_atTop U)]
    with T hT hl hp hU
  have ht : 1 < T := by linarith
  have ht' : 0 < T := by linarith
  have hm : T ≤ height T := le_mul_of_one_le_right ht'.le (by nlinarith : 1 ≤ 2*log T^2)
  have hm' := ht'.trans_le hm
  intro t hv
  obtain ⟨L,hL,he⟩ := hT t
  have htv : 2*|t| ≤ height T := by unfold height; linarith
  have htail : ‖L - zeroSumAt F T t (height T)‖ ≤ 2*D := by
    refine (dyadic_limit_bound hm' (show 0 ≤ D*T^2 by positivity) hL ?_).trans ?_
    · intro V hV
      exact zero_shell_bound hc hf hb hr ht hl (hm'.trans_le hV) (htv.trans hV)
        (hu _ (by linarith))
    · rw [div_le_iff₀ (by positivity),← mul_assoc]
      gcongr
  have hlog : 1+log (1+|t|) ≤ 5*(log T)^2 := by
    have h1 : 1+|t| ≤ height T := by linarith
    have h2 : height T ≤ T^4 := by
      have hlo : log T ≤ T := by linarith [log_le_sub_one_of_pos ht']
      unfold height
      calc
        _ ≤ T*(T*T^2) := by gcongr
        _ = _ := by ring
    have h3 := log_le_log (by positivity) (h1.trans h2)
    rw [log_pow] at h3
    norm_num at h3
    nlinarith
  rw [cutoff_sum]
  let P := 2 * (primePoly F b T t + zetaPowers F b T t)
  let Z := zeroSumAt F T t (height T)
  change ‖P+Z-pole F T t‖ ≤ _
  rw [show P+Z-pole F T t = (P+L-pole F T t)-(L-Z) by ring]
  refine (norm_sub_le _ _).trans ((add_le_add he htail).trans ?_)
  linarith [mul_le_mul_of_nonneg_left hlog ha.le,
    mul_le_mul_of_nonneg_left (by nlinarith : 1 ≤ (log T)^2) hd]

#print axioms zeta_cutoff

/-- Harmonic density in the full support range, conditional on the
level-one spectral, contour, zeta and explicit formula inputs displayed here. -/
theorem theorem12 {F : ℝ → ℂ} {s : Spectrum} (a : LocalFactors s) (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hc : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hs : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hd : Discrete s) (hstrip : StripBounds (window h) M)
    (htr : TraceFormula s (window h) kl (osc (transform (window h))))
    (hr : ReciprocalLog) (hz : RightDensity)
    (hf : ∀ b : ℝ, 0 < b → b < radius M → tsupport F ⊆ Set.Icc (-b) b →
      FullZetaFormula F b ∧ AllPowersFormula a F b) :
    (∀ᶠ T : ℝ in atTop, trace s (window h) T 1 ≠ 0) ∧
    Tendsto (fun n : ℕ => average s (window h) F ((2*n+1:ℕ):ℝ))
      atTop (𝓝 (F 0 + test F 0 / 2)) :=
  level_one (a := a) hm hc he hs
    ⟨hd,hw.data,hstrip,htr,hr,reflect_density hz,by
      intro b hb hb' hF
      have h2 : b < 2 := hb'.trans (by unfold radius; exact sub_lt_self _ (by positivity))
      obtain ⟨h₁,h₂⟩ := hf b hb hb' hF
      exact ⟨zeta_cutoff hc hF hb h2 hz h₁,h₂⟩⟩

#print axioms theorem12

end Maass.Density
