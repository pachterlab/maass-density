import Maass.StrongLimit
import Maass.MellinCompletion

/-!
# Kuznetsov at the prime powers

The approximation problem here involves only real-variable test
functions. It has no spectral enumeration, modular quotient, primes,
Kloosterman sums or trace identity in its hypotheses.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter Topology Finset
open scoped ComplexConjugate InnerProductSpace
namespace Maass.Kuz
open Maass.Density

/-- Mixed products make convergence of the vectors provable from the
geometric side. The exponent on r is 15/16 in the variable √r. -/
structure PairLimit (G F : ℕ → Test) (D : ℂ) (K : ℝ → ℂ) : Prop where
  diagonal : Tendsto (fun ij : ℕ × ℕ => direct (G ij.1) (F ij.2)) atTop (𝓝 D)
  orbit : ∀ r : ℝ, 0 < r →
    Tendsto (fun ij : ℕ × ℕ => orbitalPair (G ij.1) (F ij.2) r) atTop (𝓝 (K r))
  bound : ∃ B : ℝ, 0 < B ∧ ∀ i j : ℕ, ∀ r : ℝ, 0 < r →
    ‖orbitalPair (G i) (F j) r‖ ≤ B * r ^ (15/32:ℝ)

def series (n : ℕ) (K : ℝ → ℂ) :=
  ∑' m, kl n (m+1) * K (radiusSq n (m+1))

variable {G F : ℕ → Test} {D : ℂ} {K : ℝ → ℂ}

lemma PairLimit.geo (h : PairLimit G F D K) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun ij : ℕ × ℕ => strip (G ij.1) (F ij.2) n) atTop
      (𝓝 ((if n = 1 then D else 0) + series n K)) := by
  have hp (m : ℕ) : 0 < radiusSq n (m+1) := by unfold radiusSq; positivity
  obtain ⟨A,ha,hk⟩ := kl_bound
  obtain ⟨B,hb,hb'⟩ := h.bound
  let R := A*B*(n:ℝ)^(15/32:ℝ)
  have hm (ij : ℕ × ℕ) (m : ℕ) :
      ‖geomTerm (G ij.1) (F ij.2) n m‖ ≤ R * modulusMajorant m := by
    rw [geomTerm,norm_mul]
    apply (mul_le_mul (hk n (m+1) hn (by omega))
      (hb' ij.1 ij.2 _ (hp m)) (norm_nonneg _) (by positivity)).trans
    let c := ((m+1:ℕ):ℝ)
    have hc : 0 < c := by unfold c; positivity
    have he : c^(-(17/16:ℝ)) = c^(-(1/8:ℝ)) / (c^2)^(15/32:ℝ) := by
      rw [← Real.rpow_natCast_mul hc.le,← Real.rpow_sub hc]
      norm_num
    change A * c^(-(1/8:ℝ)) * (B * ((n:ℝ)/c^2)^(15/32:ℝ)) ≤ R*c^(-(17/16:ℝ))
    rw [he,Real.div_rpow (by positivity) (by positivity)]
    exact le_of_eq (by unfold R; ring)
  have hlim : Tendsto (fun ij : ℕ × ℕ => ∑' m, geomTerm (G ij.1) (F ij.2) n m) atTop
      (𝓝 (series n K)) :=
    tendsto_tsum_of_dominated_convergence (moduli_sum.mul_left R)
      (fun m => (h.orbit _ (hp m)).const_mul (kl n (m+1))) (Eventually.of_forall hm)
  simp_rw [fun ij : ℕ × ℕ => (geometric (G ij.1) (F ij.2) n).2]
  split_ifs
  · exact h.diagonal.add hlim
  exact tendsto_const_nhds.add hlim


structure LocalTest where
  seq : ℕ → Test
  value : ℝ → ℂ
  transform_limit : ∀ t, Tendsto (fun i => hat (seq i) t) atTop (𝓝 (value t))
  self_limit : ∃ a L, PairLimit seq seq a L

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {s : Spectrum} {b : HilbertBasis ℕ ℂ H}

omit [CompleteSpace H] in
lemma LocalTest.cauchy (U : LocalTest) (d : Resolution s b) :
    CauchySeq (fun i => d.P (U.seq i) 1) := by
  obtain ⟨a,L,h⟩ := U.self_limit
  apply cauchy_of_inner (L := (if (1:ℕ) = 1 then a else 0) + series 1 L)
  simp_rw [d.unfold_one _ _ _ Nat.one_pos]
  exact h.geo Nat.one_pos

theorem limit_identity (d : Resolution s b) (hd : Discrete s)
    (U V : LocalTest) (h : PairLimit U.seq V.seq D K) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (∑' u, discTerm s (p^j) U.value V.value u) +
      (∫ t, lineTerm p j U.value V.value t) =
    (if p^j = 1 then D else 0) + series (p^j) K := by
  obtain ⟨x,hx,cx⟩ := d.strong hd hp 0 U.transform_limit (U.cauchy d)
  obtain ⟨y,hy,cy⟩ := d.strong hd hp j V.transform_limit (V.cauchy d)
  rw [← (spectral cx cy).2]
  have ht := (hx.comp project1).inner (𝕜 := ℂ) (hy.comp project2)
  simp only [Function.comp_def,pow_zero,d.unfold_one _ _ _ (pow_pos hp.pos j)] at ht
  exact tendsto_nhds_unique ht (h.geo (pow_pos hp.pos j))

def localKernel (w : ℝ → ℝ) (T r : ℝ) :=
  osc (transform w) T (4*π*√r)

/-- The two local transforms to realize, with the archimedean normalization.
All equalities and limits in this condition involve just the tests. -/
structure LocalFormula (w : ℝ → ℝ) (T : ℝ) where
  G : LocalTest
  F : LocalTest
  product : ∀ t, conj (G.value t) * F.value t = ↑(w (t/T) / cosh (π*t))
  pairing : PairLimit G.seq F.seq ((T:ℂ)^2 * diagonal w T) (localKernel w T)

variable {w : ℝ → ℝ} {T : ℝ}

lemma series_eq (w : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    series n (localKernel w T) = offDiag kl (osc (transform w)) T n := by
  apply tsum_congr
  intro m
  unfold localKernel radiusSq klTerm
  rw [sqrt_div (by positivity),sqrt_sq (by positivity),sqrt_eq_rpow,mul_div_assoc']

lemma LocalFormula.disc (l : LocalFormula w T) (hu : ∀ u, s.normSq u = 1) (n : ℕ) :
    (∑' u, discTerm s n l.G.value l.F.value u) = trace s w T n := by
  apply tsum_congr
  intro u
  rw [discTerm,l.product,Density.harmonic,hu,mul_one,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_div,Complex.ofReal_pow]
  unfold eig
  ring

lemma LocalFormula.eis (l : LocalFormula w T) (p j : ℕ) :
    (∫ t, lineTerm p j l.G.value l.F.value t) = contPower w T p j := by
  apply integral_congr_ae
  filter_upwards with t
  rw [lineTerm,l.product,density,zetaWeight,← Complex.ofReal_mul]
  congr 2
  have hp := (Real.cosh_pos (π*t)).ne'
  rw [div_mul_div_comm,mul_comm, mul_div_mul_right _ _ hp]

/-- The prime-power formula in the conventions of the density proof. -/
theorem kuznetsov_at (d : Resolution s b) (hd : Discrete s) (l : LocalFormula w T)
    {p : ℕ} (hp : p.Prime) (j : ℕ) :
    trace s w T (p^j) = (if j = 0 then (T:ℂ)^2 * diagonal w T else 0) +
      offDiag kl (osc (transform w)) T (p^j) - contPower w T p j := by
  have h := limit_identity d hd l.G l.F l.pairing hp j
  rw [l.disc d.unit,l.eis,series_eq] at h
  simp only [show p^j = 1 ↔ j = 0 by simp [hp.ne_one]] at h
  exact eq_sub_of_add_eq h

theorem kuznetsov (d : Resolution s b) (hd : Discrete s)
    (hl : ∀ᶠ T in atTop, Nonempty (LocalFormula w T)) :
    PrimePowerKuznetsov s w := by
  filter_upwards [hl] with T h
  obtain ⟨l⟩ := h
  exact fun _ hp j => kuznetsov_at d hd l hp j

#print axioms PairLimit.geo
#print axioms limit_identity
#print axioms kuznetsov

end Maass.Kuz
