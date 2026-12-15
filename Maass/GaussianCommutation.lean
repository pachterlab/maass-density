import Maass.RadialCompose
import Maass.GaussianOperators

/-!
# Commutation across Gaussian scales

At frequency one the composite transforms differ by a translation in
log height. Hecke covariance and reflection give all other nonzero
frequencies and cuspidality takes care of zero.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Set Filter Topology
namespace Maass.Kuz
namespace Joint.RadialFamily
open Covariance

lemma circle_unique (f g : C(AddCircle (1:ℝ),ℂ))
    (h : ∀ n, _root_.fourierCoeff f n = _root_.fourierCoeff g n) : f = g := by
  have hz : _root_.fourierCoeff ⇑(f-g) = 0 := by
    funext n
    have hi (a : C(AddCircle (1:ℝ),ℂ)) :
        Integrable (fun t => fourier (-n) t • a t) AddCircle.haarAddCircle :=
      ((fourier (-n)).continuous.smul a.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [_root_.fourierCoeff,ContinuousMap.sub_apply,smul_sub,Pi.zero_apply]
    rw [integral_sub (hi f) (hi g)]
    exact sub_eq_zero.mpr (h n)
  have hs : Summable (_root_.fourierCoeff ⇑(f-g)) := by rw [hz]; exact summable_zero
  apply sub_eq_zero.mp
  ext x
  have he := (has_pointwise_sum_fourier_series_of_summable hs x).tsum_eq
  simpa only [hz,Pi.zero_apply,zero_smul,tsum_zero,ContinuousMap.zero_apply] using he.symm

variable {W V Z : Wave} {x y : levelCusp} {u v : ℝ}

lemma eq_of_modes (hx : ⇑x.val =ᵐ[quotientArea] W.f) (hy : ⇑y.val =ᵐ[quotientArea] V.f)
    (h : ∀ k : ℤ, k ≠ 0 → Gap.mode W k = Gap.mode V k) : x = y := by
  apply wave_eq _ hx hy
  intro b hb
  have he : W.circle hb = V.circle hb := by
    apply circle_unique
    intro k
    by_cases hk : k = 0
    · have ha := W.circle_coeff hb 0
      have ha' := V.circle_coeff hb 0
      rw [(levelCusp_iff_zero hx).mp x.property _ hb,Nat.cast_zero] at ha
      rw [(levelCusp_iff_zero hy).mp y.property _ hb,Nat.cast_zero] at ha'
      exact hk.symm ▸ ha.trans ha'.symm
    have hf := congrFun (h k hk) (log b)
    simp only [Gap.mode,exp_log hb] at hf
    exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (by positivity : √b ≠ 0))).mp hf
  exact ae_of_all _ fun r => by rw [← W.circle_coe hb,← V.circle_coe hb,he]



variable (g : RadialFamily)

lemma first (hw : ⇑x.val =ᵐ[quotientArea] W.f)
    (hv : ⇑(g.op u x).val =ᵐ[quotientArea] V.f) :
    Gap.mode V 1 = Radial.transform (Gap.mode W 1) u := by
  obtain ⟨Y,hY,h⟩ := g.action u x W hw
  have he : ∀ z : Plane, 0 < z.1 → Y z = V z :=
    quotient_ext Y.cont_xy V.cont_xy Y.automorphic V.automorphic (hY.symm.trans hv)
  funext t
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (show √(exp t) ≠ 0 by positivity))
  rw [← Radial.mode_period, mul_comm (Radial.transform _ _ _), ← Radial.transform_convolution hw]
  apply integral_congr_ae
  filter_upwards [h t] with b hb
  rw [hb,he (exp t,b) (exp_pos _)]

lemma closed (u : ℝ) (hx : Tri.HasWave x) : Tri.HasWave (g.op u x) := by
  obtain ⟨W,hW⟩ := hx
  obtain ⟨V,hV,_⟩ := g.action u _ W hW
  exact ⟨V,hV⟩

lemma first_pair (hx : Tri.HasWave x)
    (hv : ⇑(g.op u (g.op v x)).val =ᵐ[quotientArea] V.f)
    (hz : ⇑(g.op v (g.op u x)).val =ᵐ[quotientArea] Z.f) :
    Gap.mode V 1 = Gap.mode Z 1 := by
  obtain ⟨Y,hY⟩ := g.closed u hx
  obtain ⟨X,hX⟩ := g.closed v hx
  obtain ⟨W,hW⟩ := hx
  rw [g.first hX hv,g.first hY hz,g.first hW hX,g.first hW hY]
  exact funext fun t => Radial.Compose.commute hW t u v

lemma positive_pair (hx : Tri.HasWave x)
    (hv : ⇑(g.op u (g.op v x)).val =ᵐ[quotientArea] V.f)
    (hz : ⇑(g.op v (g.op u x)).val =ᵐ[quotientArea] Z.f) {n : ℕ} (hn : 0 < n) :
    Gap.mode V n = Gap.mode Z n := by
  have h₁ := Tri.cuspHecke_ae n _ _ hv
  have h₂ := Tri.cuspHecke_ae n _ _ hz
  rw [← g.hecke,← g.hecke] at h₁ h₂
  rw [Gap.mode_hecke V hn,Gap.mode_hecke Z hn,g.first_pair (hx.hecke n) h₁ h₂]



theorem commute_wave (u v : ℝ) (x : levelCusp) (hx : Tri.HasWave x) :
    g.op u (g.op v x) = g.op v (g.op u x) := by
  obtain ⟨V,hV⟩ := g.closed u (g.closed v hx)
  obtain ⟨Z,hZ⟩ := g.closed v (g.closed u hx)
  apply eq_of_modes hV hZ
  rintro (n|n) hn
  · exact g.positive_pair hx hV hZ (n:=n) (Nat.pos_of_ne_zero (by rintro rfl; exact hn rfl))
  · have hv := Tri.reflected_ae _ _ hV
    have hz := Tri.reflected_ae _ _ hZ
    rw [← g.reflection,← g.reflection] at hv hz
    obtain ⟨W,hW⟩ := hx
    have hr : Tri.HasWave (cuspReflection x) := ⟨_,Tri.reflected_ae x W hW⟩
    change Gap.mode V (-↑(n+1:ℕ)) = Gap.mode Z (-↑(n+1:ℕ))
    rw [Gap.mode_negative,Gap.mode_negative]
    exact g.positive_pair hr hv hz (by omega)

theorem commute (u v : ℝ) :
    Commute (g.op u).toLinearMap (g.op v).toLinearMap :=
  LinearMap.ext (g.extend (g.symmetric _) (g.symmetric _) (g.commute_wave u v))

include g in
theorem basis : Nonempty ModeBasis :=
  (g.gaussian g.commute).basis

#print axioms commute
#print axioms basis

end Joint.RadialFamily

end Maass.Kuz
