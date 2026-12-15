import Maass.GaussianCompact

/-!
# Affine covariance of Gaussian convolution

The real scaling factor can have either sign. A sign reversal gives
reflection and positive affine maps cover all triangular Hecke sheets.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set Filter Topology
namespace Maass.Kuz
namespace Covariance
open HorizontalL2

def row (W : Wave) (u t x : ℝ) (p : Plane) :=
  (Radial.density u t p.1 p.2:ℂ) * W (exp p.1,x+p.2)

lemma row_cont (W : Wave) (u t x : ℝ) : Continuous (row W u t x) :=
  (Complex.continuous_ofReal.comp (Radial.density_cont u t)).mul
    (W.cont.comp_continuous (by fun_prop) (fun _ => ⟨exp_pos _,mem_univ _⟩))

def Matches (u : ℝ) (W V : Wave) :=
  ∀ t, ∀ᵐ x ∂μ, Radial.convolution u W.f t x = V (exp t,x)

lemma ae_affine {P : ℝ → Prop} (h : ∀ᵐ x, P x) {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    ∀ᵐ x, P (c*x+b) := by
  have hm : Measure.QuasiMeasurePreserving (fun x => c*x) volume volume := by
    refine ⟨by fun_prop,?_⟩
    rw [Real.map_volume_mul_left hc]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  exact hm.ae ((measurePreserving_add_right volume b).quasiMeasurePreserving.ae h)

lemma ae_period {P : ℝ → Prop} (h : ∀ᵐ x ∂μ, P x) (hp : Function.Periodic P 1) :
    ∀ᵐ x, P x := by
  have hh := (ae_restrict_iff' measurableSet_Ioc).mp h
  have ht : ∀ᵐ (x : ℝ), ∀ k : ℤ, x + k ∈ Ioc (0:ℝ) 1 → P (x+k) :=
    ae_all_iff.mpr fun k => (measurePreserving_add_right volume (k:ℝ)).quasiMeasurePreserving.ae hh
  filter_upwards [ht] with x hx
  have he := hp.zsmul (1-⌈x⌉) x
  rw [zsmul_eq_mul,mul_one] at he
  rw [← he]
  exact hx _ (by push_cast; constructor <;> linarith [Int.le_ceil x,Int.ceil_lt_add_one x])

variable {W V : Wave} {v : Surface} {u : ℝ}

theorem Matches.full (h : Matches u W V) (hw : ⇑v =ᵐ[quotientArea] W.f) (t : ℝ) :
    ∀ᵐ x, Integrable (row W u t x) ∧
      (∫ p, row W u t x p) = V (exp t,x) := by
  apply ae_period
  · filter_upwards [h t,(Radial.abs_integrable hw u t).prod_left_ae] with x hx hi
    refine ⟨hi.congr' (row_cont W u t x).aestronglyMeasurable (ae_of_all _ fun p => ?_),hx⟩
    change ‖e (-x) * row W u t x p‖ = _
    rw [norm_mul,show ‖e (-x)‖ = 1 by simp [e,Complex.norm_exp],one_mul]
  intro x
  have hs : row W u t (x+1) = row W u t x := by
    funext p
    have hp : W (exp p.1,x+p.2+1) = W (exp p.1,x+p.2) := W.periodic (exp_pos _) _
    rw [row,row,add_right_comm x 1 p.2,hp]
  have hp : V (exp t,x+1) = V (exp t,x) := V.periodic (exp_pos _) _
  dsimp only
  rw [hs,hp]



def scale (c b : ℝ) (z : Plane) : Plane := (|c| * z.1,c*z.2+b)

def change (c : ℝ) : Plane → Plane :=
  Prod.map (fun w => w + log |c|) (fun d => c*d)

lemma change_meas (c : ℝ) : Measurable (change c) :=
  Measurable.prodMap (by fun_prop) (by fun_prop)

lemma change_measure {c : ℝ} (hc : c ≠ 0) :
    Measure.map (change c) volume = ENNReal.ofReal |c⁻¹| • volume := by
  rw [Measure.volume_eq_prod,change,← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    (measurePreserving_add_right volume _).map_eq,Real.map_volume_mul_left hc,
    Measure.prod_smul_right]

lemma change_density {c : ℝ} (hc : c ≠ 0) (u t w d : ℝ) :
    |c| * Radial.density u (t+log |c|) (w+log |c|) (c*d) = Radial.density u t w d := by
  have hp := abs_pos.mpr hc
  unfold Radial.density Radial.gaussian
  rw [exp_add t,exp_add w,exp_log hp]
  have he : exp t * |c| / (exp w * |c|) + exp w * |c| / (exp t * |c|) +
      (c*d)^2 / (exp t * |c| * (exp w * |c|)) =
      exp t/exp w+exp w/exp t+d^2/(exp t*exp w) := by
    rw [mul_pow,← sq_abs c]
    field_simp
  rw [he]
  field_simp

def moved (W : Wave) (u t x c b : ℝ) (p : Plane) :=
  (Radial.density u t p.1 p.2:ℂ) * W (scale c b (exp p.1,x+p.2))

lemma moved_eq (W : Wave) {c : ℝ} (hc : c ≠ 0) (u t x b : ℝ) :
    moved W u t x c b = fun p =>
      (|c|:ℝ) • row W u (t+log |c|) (c*x+b) (change c p) := by
  funext p
  simp only [moved,scale,row,change,Prod.map,Complex.real_smul,← mul_assoc,
    ← Complex.ofReal_mul,change_density hc]
  rw [exp_add p.1,exp_log (abs_pos.mpr hc),mul_comm (exp p.1),
    show c*(x+p.2)+b = c*x+b+c*p.2 by ring]



lemma transport {f : Plane → ℂ} (hf : Continuous f) (hi : Integrable f)
    {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun p => |c| • f (change c p)) ∧
      (∫ p, |c| • f (change c p)) = ∫ p, f p := by
  have hm := change_meas c
  have he : Integrable (f ∘ change c) := by
    rw [← integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable,change_measure hc]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  refine ⟨he.smul |c|,?_⟩
  erw [integral_smul,← integral_map hm.aemeasurable hf.aestronglyMeasurable,change_measure hc,
    integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),abs_inv,smul_smul,
    mul_inv_cancel₀ (abs_ne_zero.mpr hc),one_smul]

theorem Matches.moved_ae (h : Matches u W V) (hw : ⇑v =ᵐ[quotientArea] W.f)
    (t : ℝ) {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    ∀ᵐ x, Integrable (moved W u t x c b) ∧
      (∫ p, moved W u t x c b p) = V (scale c b (exp t,x)) := by
  filter_upwards [ae_affine (h.full hw (t+log |c|)) hc b] with x hx
  rw [moved_eq W hc]
  obtain ⟨hi,he⟩ := transport (row_cont _ _ _ _) hx.1 hc
  refine ⟨hi,he.trans ?_⟩
  simpa only [scale,exp_add,exp_log (abs_pos.mpr hc),mul_comm (exp t)] using hx.2

#print axioms Matches.moved_ae



lemma scale_mirror (z : Plane) : scale (-1) 0 z = mirror z := by
  change scale (-1) 0 z = (z.1,-z.2)
  simp [scale]

theorem Matches.reflect (h : Matches u W V) (hw : ⇑v =ᵐ[quotientArea] W.f) :
    Matches u (Tri.reflected W) (Tri.reflected V) := by
  intro t
  apply ae_restrict_of_ae
  filter_upwards [h.moved_ae hw t (show (-1:ℝ) ≠ 0 by norm_num) 0] with x hx
  simpa only [moved,scale_mirror,Radial.convolution,Tri.reflected,Function.comp_apply] using hx.2

variable {n : ℕ}

def slope (q : Tri.Rep n) := (Tri.a q:ℝ)/Tri.d q
def offset (q : Tri.Rep n) := (Tri.b q:ℝ)/Tri.d q

lemma slope_pos (q : Tri.Rep n) : 0 < slope q :=
  div_pos (by exact_mod_cast Tri.a_pos q) (by exact_mod_cast Tri.d_pos q)

lemma scale_tri (q : Tri.Rep n) (z : Plane) :
    scale (slope q) (offset q) z = Tri.act q z := by
  rw [scale,abs_of_pos (slope_pos q),Tri.act,slope,offset]
  congr 1 <;> ring

lemma row_hecke (W : Wave) (n : ℕ) (u t x : ℝ) (p : Plane) :
    row (W.hecke n) u t x p = (↑(√n):ℂ)⁻¹ *
      ∑ q : Tri.Rep n, moved W u t x (slope q) (offset q) p := by
  simp only [row,Wave.hecke,heckeValue_sum,moved,scale_tri]
  rw [mul_left_comm,Finset.mul_sum]

theorem Matches.hecke (h : Matches u W V) (hw : ⇑v =ᵐ[quotientArea] W.f) (n : ℕ) :
    Matches u (W.hecke n) (V.hecke n) := by
  intro t
  apply ae_restrict_of_ae
  filter_upwards [ae_all_iff.mpr (fun q : Tri.Rep n =>
    h.moved_ae hw t (slope_pos q).ne' (offset q))] with x hx
  change (∫ p, row (W.hecke n) u t x p) = heckeValue V n (exp t,x).1 (exp t,x).2
  rw [heckeValue_sum V n (exp t,x)]
  simp_rw [row_hecke]
  erw [integral_const_mul,integral_finset_sum _ (fun q _ => (hx q).1)]
  simp_rw [fun q => (hx q).2,scale_tri]

#print axioms Matches.hecke
#print axioms Matches.reflect

end Covariance

end Maass.Kuz
