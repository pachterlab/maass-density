import Maass.BesselEquation

/-!
# Propagating the equation at frequency one

For a joint eigenspace of the smoothing family the same differential
equation at frequency one gives every positive frequency by applying
a Hecke operator. Reflection supplies the negative frequencies.
-/
noncomputable section
set_option autoImplicit false
open Real Set Filter MeasureTheory Topology
open scoped ComplexConjugate
namespace Maass.Kuz
namespace Gap

lemma mode_hecke (W : Wave) {n : ℕ} (hn : 0 < n) :
    mode W n = fun u => mode (W.hecke n) 1 (u + log n) := by
  funext u
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he := (W.hecke n).circle_coeff (exp_pos (u+log n)) 1
  rw [Nat.cast_one,Wave.hecke_coeff,hecke_first W hn (exp_pos _)] at he
  rw [mode,mode,he,W.circle_coeff,map_mul,Complex.conj_ofReal,Real.exp_add,
    Real.exp_log hp,mul_div_cancel_right₀ _ hp.ne',Real.sqrt_mul (Real.exp_pos _).le,
    Complex.ofReal_mul]
  have hs : (√n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

lemma mode_negative (W : Wave) (n : ℕ) : mode W (-(n:ℤ)) = mode (Tri.reflected W) n := by
  funext u
  unfold mode
  congr 1
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,fourierCoeff_eq_intervalIntegral _ _ 0,
    one_div,inv_one,one_smul,one_smul,zero_add,neg_neg]
  have ht := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1)
    (fun x : ℝ => fourier (n:ℤ) (x : AddCircle (1:ℝ)) • W.circle (exp_pos u) x) 1
  rw [sub_self,sub_zero] at ht
  rw [← ht]
  apply intervalIntegral.integral_congr
  intro x _
  have he : W (exp u,1-x) = Tri.reflected W (exp u,x) := by
    rw [sub_eq_neg_add]
    exact W.periodic (exp_pos u) (-x)
  simp only [Wave.circle_coe,he,smul_eq_mul]
  congr 1
  rw [fourier_coe_apply,fourier_coe_apply]
  push_cast
  rw [show 2*(π:ℂ)*Complex.I*↑n*(1-↑x)/1 =
    2*π*Complex.I*(-↑n)*↑x/1+↑(n:ℤ)*(2*π*Complex.I) by push_cast; ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

lemma Decaying.translate {F : ℝ → ℂ} {a q : ℝ} (h : Decaying F a q) {b : ℝ} (hb : 0 < b) :
    Decaying (fun t => F (t+log b)) (a*b) q := by
  have he (t : ℝ) : HasDerivAt (fun u => F (u+log b)) (deriv F (t+log b)) t := by
    simpa using (h.first (t+log b)).scomp t ((hasDerivAt_id' t).add_const (log b))
  have hd : deriv (fun t => F (t+log b)) = fun t => deriv F (t+log b) :=
    funext fun t => (he t).deriv
  refine ⟨h.zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id),
    fun t => by rw [hd]; exact he _,fun t => ?_⟩
  rw [hd]
  have hm : a*b*exp t = a*exp (t+log b) := by rw [exp_add,exp_log hb]; ring
  rw [hm]
  simpa using (h.second (t+log b)).scomp t ((hasDerivAt_id' t).add_const (log b))

#print axioms mode_hecke
#print axioms mode_negative
end Gap


namespace Joint.Smoothing
variable {ι : Type} (s : Smoothing ι)

/-- The parameter is shared by an eigenspace. Its sign is unrestricted. -/
def FirstEquation : Prop :=
  ∀ χ : ι → ℂ, ∃ q : ℝ, ∀ (v : levelCusp), (∀ i, s.op i v = χ i • v) →
    ∀ W : Wave, ⇑v.val =ᵐ[quotientArea] W.f → Gap.Decaying (Gap.mode W 1) (2*π) q

theorem equations (h : s.FirstEquation) (χ : ι → ℂ) :
    ∃ q : ℝ, ∀ (v : levelCusp), (∀ i, s.op i v = χ i • v) →
      ∀ W : Wave, ⇑v.val =ᵐ[quotientArea] W.f → Gap.ModeEquation W q := by
  obtain ⟨q,hq⟩ := h χ
  have pos (v : levelCusp) (hv : ∀ i, s.op i v = χ i • v) (W : Wave)
      (hw : ⇑v.val =ᵐ[quotientArea] W.f) (n : ℕ) (hn : 0 < n) :
      Gap.Decaying (Gap.mode W n) (2*π*n) q := by
    have ht (i) : s.op i (Tri.cuspHecke n v) = χ i • Tri.cuspHecke n v := by
      rw [s.hecke i n hn,hv,map_smul]
    rw [Gap.mode_hecke W hn]
    exact (hq _ ht _ (Tri.cuspHecke_ae n v W hw)).translate (by exact_mod_cast hn)
  refine ⟨q,fun v hv W hw k hk => ?_⟩
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,Int.natAbs_natCast]
    rw [Int.ofNat_eq_natCast] at hk
    exact pos v hv W hw n (by omega)
  | negSucc n =>
    have hr (i) : s.op i (cuspReflection v) = χ i • cuspReflection v := by
      rw [s.reflect,hv,map_smul]
    change Gap.Decaying (Gap.mode W (-↑(n+1:ℕ))) (2*π*↑(n+1:ℕ)) q
    rw [Gap.mode_negative]
    exact pos _ hr _ (Tri.reflected_ae v W hw) (n+1) (Nat.succ_pos n)

theorem of_first (h : s.FirstEquation) : Nonempty ModeBasis := by
  apply s.of_equations
  intro v χ _ he W hw
  obtain ⟨q,hq⟩ := s.equations h χ
  exact ⟨q,hq v he W hw⟩

#print axioms equations
#print axioms of_first
end Joint.Smoothing
end Maass.Kuz
