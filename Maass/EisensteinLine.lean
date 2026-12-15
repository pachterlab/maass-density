import Maass.HeightInversion

/-!
# Fourier coefficients on an absolutely convergent Mellin line

The test function is smooth in log height and compactly supported there.
We sum the inverted geometric terms using absolute convergence of the
Ramanujan Dirichlet series. No continuation enters this result.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace Maass.Kuz

lemma ram_real (n c : ℕ) : conj (ram n c) = ram n c := by
  rcases c.eq_zero_or_pos with rfl|hc
  · simp
  rw [ram_moebius n hc,map_sum]
  exact Finset.sum_congr rfl fun d _ => by
    by_cases h : d ∣ n <;> simp [Maass.Dirichlet.mu,multipleWeight,h]

variable (n : ℕ) {σ : ℝ}

/-- Positive modes need only Re s > 1/2, since their arithmetic
coefficients are bounded independently of the modulus. -/
def modeRegion (n : ℕ) (σ : ℝ) : Prop := 1/2 < σ ∧ (n = 0 → 1 < σ)

def lineTermRam (n : ℕ) (σ : ℝ) (m : ℕ) (t : ℝ) :=
  LSeries.term (ram n) (2*lineArg σ t) (m+1)

lemma lineTermRam_meas (σ : ℝ) (m : ℕ) : Measurable (lineTermRam n σ m) := by
  unfold lineTermRam
  simp only [LSeries.term_of_ne_zero (Nat.succ_ne_zero _),lineArg]
  fun_prop

lemma lineTermRam_norm (σ : ℝ) (m : ℕ) (t : ℝ) :
    ‖lineTermRam n σ m t‖ = ‖lineTermRam n σ m 0‖ := by
  rw [lineTermRam,lineTermRam,LSeries.norm_term_eq,LSeries.norm_term_eq]
  simp

lemma lineTermRam_sum (hσ : modeRegion n σ) (t : ℝ) :
    HasSum (fun m => lineTermRam n σ m t) (ramFactor n (2*lineArg σ t)) := by
  have hL : LSeriesSummable (ram n) (2*lineArg σ t) ∧
      LSeries (ram n) (2*lineArg σ t) = ramFactor n (2*lineArg σ t) := by
    by_cases hn : n = 0
    · exact ramFactor_eq n (by simp; linarith [hσ.2 hn])
    have hh : 1 < (2*lineArg σ t).re := by simp; linarith [hσ.1]
    rw [ramFactor,if_neg hn]
    exact ⟨ram_summable n (Nat.pos_of_ne_zero hn) hh,ram_series n (Nat.pos_of_ne_zero hn) hh⟩
  obtain ⟨hi,he⟩ := hL
  have h : Summable (LSeries.term (ram n) (2*lineArg σ t)) := hi
  rw [← he,LSeries,h.tsum_eq_zero_add,LSeries.term_zero,zero_add]
  exact (h.comp_injective Nat.succ_injective).hasSum

lemma lineTermRam_int (hσ : modeRegion n σ) {g : ℝ → ℂ} (hg : Integrable g) :
    Integrable (fun t => g t * ramFactor n (2*lineArg σ t)) ∧
    (∫ t, g t * ramFactor n (2*lineArg σ t)) =
      ∑' m, ∫ t, g t * lineTermRam n σ m t := by
  let f (m : ℕ) (t : ℝ) := g t * lineTermRam n σ m t
  let v (m : ℕ) := ‖lineTermRam n σ m 0‖
  have hv : Summable v := (lineTermRam_sum n hσ 0).summable.norm
  have hn (m : ℕ) (t : ℝ) : ‖f m t‖ = ‖g t‖ * v m := by
    dsimp only [f,v]
    rw [norm_mul,lineTermRam_norm n σ m t]
  have hi (m : ℕ) : Integrable (f m) :=
    (hg.norm.mul_const (v m)).mono' (hg.1.mul (lineTermRam_meas n σ m).aestronglyMeasurable)
      (ae_of_all _ fun t => le_of_eq (hn m t))
  have ha (t : ℝ) : HasSum (fun m => f m t) (g t * ramFactor n (2*lineArg σ t)) :=
    (lineTermRam_sum n hσ t).mul_left (g t)
  constructor
  · apply (hg.norm.mul_const (∑' m, v m)).mono'
    · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℕ))
        (f := fun S t => ∑ m ∈ S, f m t) _ (ae_of_all _ ha)
      intro S
      exact (integrable_finset_sum S fun i _ => hi i).1
    · filter_upwards with t
      rw [← (ha t).tsum_eq]
      apply (norm_tsum_le_tsum_norm (ha t).summable.norm).trans_eq
      simp_rw [hn,tsum_mul_left]
  · have hj : Summable (fun m => ∫ t, ‖f m t‖) := by
      simp_rw [hn]
      have he (m : ℕ) : (∫ t, ‖g t‖ * v m) = (∫ t, ‖g t‖) * v m := integral_mul_const _ _
      simp_rw [he]
      exact hv.mul_left _
    rw [integral_tsum_of_summable_integral_norm hi hj]
    exact integral_congr_ae (ae_of_all _ fun t => (ha t).tsum_eq.symm)



def lineMode (G : SmoothHeight) (n : ℕ) (σ y t : ℝ) :=
  G.mellinLine σ t * eisMode n (lineArg σ t) y

theorem lineMode_int (G : SmoothHeight) (hσ : modeRegion n σ) {y : ℝ} (hy : 0 < y) :
    Integrable (lineMode G n σ y) := by
  have hi := line_arch_int G hσ.1 n hy
  apply (lineTermRam_int n hσ hi).1.congr
  filter_upwards with t
  unfold lineMode eisMode
  ring

theorem lineMode_sum (G : SmoothHeight) (hσ : modeRegion n σ) {y : ℝ} (hy : 0 < y) :
    (∫ t, lineMode G n σ y t) =
      ∑' m : ℕ, conj (ramSum n (m+1) * ∫ x, arcMode G.val n (m+1) y x) := by
  have hs : 1/2 < σ := hσ.1
  have hi := line_arch_int G hs n hy
  refine Eq.trans ?_ ((lineTermRam_int n hσ hi).2.trans ?_)
  · apply integral_congr_ae
    filter_upwards with t
    unfold lineMode eisMode
    ring
  · apply tsum_congr
    intro m
    rw [map_mul,← ram_pos,ram_real,arcMode_line G hs n (Nat.succ_pos _) hy]
    erw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [lineTermRam,LSeries.term_of_ne_zero (Nat.succ_ne_zero _)]
    ring

/-- The conjugate convention in Wave.coeff is kept throughout. -/
theorem incomplete_mellin (G : SmoothHeight) (hσ : modeRegion n σ) {y : ℝ} (hy : 0 < y) :
    (incompleteWave G.val).coeff n y =
      (if n = 0 then conj (G.val y) else 0) + conj (∫ t, lineMode G n σ y t) := by
  obtain ⟨N,hv,he⟩ := incomplete_fourier G.val n hy
  rw [he y le_rfl,lineMode_sum n G hσ hy,Complex.conj_tsum]
  congr 1
  simp only [starRingEnd_self_apply]
  symm
  refine tsum_eq_sum fun m hm => ?_
  simp [hv m (by simpa using hm) y le_rfl]

#print axioms lineMode_int
#print axioms incomplete_mellin

end Maass.Kuz
