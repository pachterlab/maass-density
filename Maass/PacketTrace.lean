import Maass.WeakMellin

import Maass.OrbitalWindow

/-!
# A route to Kuznetsov through incomplete Eisenstein series

The inputs for the continuous part are two Mellin identities for
pairings in the fundamental region. Neither presupposes a global
analysis map, a norm formula for general functions or L² control of
the proposed transform. The cusp subspace is the orthogonal complement
of the incomplete series.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace Maass.Kuz
open Maass.Density

/-- The zero Fourier mode of an incomplete Eisenstein series paired with
arbitrary compact height data. -/
def IncompleteGram : Prop :=
  ∀ F G : Test, ⟪incomplete F,incomplete G⟫_ℂ =
    ⟪critical F,critical G + scattering (critical G)⟫_ℂ + ⟪pole F,pole G⟫_ℂ

/-- A scalar identity against smooth compact height data. -/
def MixedPair (v : Surface) (q : ℝ → ℂ) : Prop :=
  ∀ G : SmoothHeight, Integrable (fun t => conj (G.transform t)*q t) ∧
    ⟪incomplete G.val,v⟫_ℂ = ↑(√2) * ∫ t, conj (G.transform t)*q t

def packetImage := Gram.image incomplete packet

lemma IncompleteGram.matchesPacket (h : IncompleteGram) : Gram.Matches incomplete packet :=
  fun F G => (h F G).trans (packet_inner F G).symm

lemma packetImage_fixed (v : Surface) : scattering (packetImage v).ofLp.1 = (packetImage v).ofLp.1 :=
  (packet_span _ (packetImage v).ofLp.2).mp
    (Gram.right_mem (Gram.lift_mem incomplete packet v))

lemma smooth_product (G : SmoothHeight) (w : Line) :
    Integrable (fun t => conj (G.transform t)*w t) ∧
      ⟪critical G.val,w⟫_ℂ = ∫ t, conj (G.transform t)*w t := by
  have he : (fun t => ⟪critical G.val t,w t⟫_ℂ) =ᵐ[volume] fun t => conj (G.transform t)*w t := by
    filter_upwards [G.critical_ae] with t ht
    rw [RCLike.inner_apply,ht,mul_comm]
  exact ⟨(L2.integrable_inner _ _).congr he,(L2.inner_def _ _).trans (integral_congr_ae he)⟩

lemma IncompleteGram.probe_image (h : IncompleteGram) (v : Surface) (G : SmoothHeight) :
    ⟪incomplete G.val,v⟫_ℂ =
      ↑(√2) * (∫ t, conj (G.transform t) * (packetImage v).ofLp.1 t) +
      ⟪pole G.val,(packetImage v).ofLp.2⟫_ℂ := by
  have he : ⟪packet G.val,packetImage v⟫_ℂ = ⟪incomplete G.val,v⟫_ℂ := by
    rw [← inner_conj_symm,packetImage,h.matchesPacket.image_inner,inner_conj_symm]
  rw [← he,WithLp.prod_inner_apply]
  change ⟪symLine (critical G.val),(packetImage v).ofLp.1⟫_ℂ + _ = _
  rw [symLine_symm,symLine_eq (packetImage_fixed v),inner_smul_right,(smooth_product _ _).2]
  rfl

theorem IncompleteGram.recover (h : IncompleteGram) {v : Surface} {q : ℝ → ℂ}
    (hq : MixedPair v q) : (⇑(packetImage v).ofLp.1 =ᵐ[volume] q) ∧ (packetImage v).ofLp.2 = 0 := by
  let w := (packetImage v).ofLp.1
  let r := (packetImage v).ofLp.2
  let f := fun t => (↑(√2):ℂ) * (q t - w t)
  have hl (G : SmoothHeight) :
      Integrable (fun t => conj (G.transform t) * f t) ∧
      (∫ t, conj (G.transform t)*f t) = ⟪pole G.val,r⟫_ℂ := by
    have hg := (hq G).1
    have hi := (smooth_product G w).1
    have he : (fun t => conj (G.transform t)*f t) =
        fun t => (↑(√2):ℂ) * (conj (G.transform t)*q t - conj (G.transform t)*w t) := by
      funext t
      unfold f
      ring
    rw [he]
    refine ⟨(hg.sub hi).const_mul _,?_⟩
    erw [integral_const_mul,integral_sub hg hi,mul_sub,← (hq G).2,h.probe_image]
    exact add_sub_cancel_left _ _
  obtain ⟨hz,hr⟩ := weak_unique (fun G => (hl G).1) fun G => (hl G).2
  refine ⟨?_,hr⟩
  filter_upwards [hz] with t ht
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left
    (Complex.ofReal_ne_zero.mpr (show √2 ≠ 0 by positivity)))).symm

/-- Square integrability is a conclusion of the pairing argument. -/
theorem IncompleteGram.square (h : IncompleteGram) {v : Surface} {q : ℝ → ℂ}
    (hq : MixedPair v q) : MemLp q 2 volume :=
  (Lp.memLp (packetImage v).ofLp.1).ae_eq (h.recover hq).1

#print axioms IncompleteGram.recover
#print axioms IncompleteGram.square


/-- The nonzero-mode pairing required at prime powers. -/
def PrimePairings : Prop :=
  ∀ (F : Test) (p : ℕ) (hp : p.Prime) (j : ℕ),
    MixedPair (vector F (pow_pos hp.pos j)) (fun t =>
      eisAmp t * divisorWave p j t * modeIntegral F (p^j) t)

def packetVector (F : Test) (n : ℕ) : Space levelCusp :=
  if hn : 0 < n then Gram.pair (levelCusp.orthogonalProjection (vector F hn))
    (packetImage (vector F hn)).ofLp.1 else 0

lemma packetVector_pos (F : Test) {n : ℕ} (hn : 0 < n) :
    packetVector F n = Gram.pair (levelCusp.orthogonalProjection (vector F hn))
      (packetImage (vector F hn)).ofLp.1 := dif_pos hn

theorem packet_unfold (h : IncompleteGram) (hp : PrimePairings) (G F : Test)
    {n : ℕ} (hn : 0 < n) :
    ⟪packetVector G 1,packetVector F n⟫_ℂ = strip G F n := by
  have hz : (packetImage (vector G Nat.one_pos)).ofLp.2 = 0 := by
    simpa only [pow_zero] using (h.recover (hp G 2 Nat.prime_two 0)).2
  have he := h.matchesPacket.decompose (vector G Nat.one_pos) (vector F hn)
  rw [WithLp.prod_inner_apply,vector_pair F G hn] at he
  change ⟪levelCusp.orthogonalProjection (vector G Nat.one_pos),
      levelCusp.orthogonalProjection (vector F hn)⟫_ℂ +
    (⟪(packetImage (vector G Nat.one_pos)).ofLp.1,(packetImage (vector F hn)).ofLp.1⟫_ℂ +
     ⟪(packetImage (vector G Nat.one_pos)).ofLp.2,(packetImage (vector F hn)).ofLp.2⟫_ℂ) = _ at he
  rw [hz,inner_zero_left,add_zero] at he
  rw [packetVector_pos _ Nat.one_pos,packetVector_pos _ hn,WithLp.prod_inner_apply]
  exact he

/-- The remaining assumption on cuspidal vectors is their Fourier expansion
as continuous automorphic waves on this specific quotient. -/
def CuspModes (s : Spectrum) (b : HilbertBasis ℕ ℂ levelCusp) : Prop :=
  ∀ u, ∃ W : Wave, ⇑(b u).val =ᵐ[quotientArea] W.f ∧ W.CuspExpansion s u

variable {s : Spectrum} {b : HilbertBasis ℕ ℂ levelCusp}

lemma CuspModes.probe_eq (hc : CuspModes s b) (F : Test) {n : ℕ} (hn : 0 < n) (u : ℕ) :
    ⟪b u,(packetVector F n).ofLp.1⟫_ℂ =
      conj (s.first u) * Maass.Kuz.eig s u n * modeIntegral F n (s.t u) := by
  obtain ⟨W,hw,he⟩ := hc u
  rw [packetVector_pos F hn]
  change ⟪b u,levelCusp.orthogonalProjection (vector F hn)⟫_ℂ = _
  rw [← Submodule.adjoint_subtypeL,ContinuousLinearMap.adjoint_inner_right,
    L2.inner_def,← Maass.Kuz.probe_eq F W hn _ _ (fun _ hy => he.coeff hn hy)]
  apply integral_congr_ae
  filter_upwards [hw] with z hz
  change ⟪(b u).val z,vector F hn z⟫_ℂ = _
  rw [RCLike.inner_apply,hz]

def packetResolution (h : IncompleteGram) (hp : PrimePairings)
    (hc : CuspModes s b) (hu : ∀ u, s.normSq u = 1) : Resolution s b where
  P := packetVector
  amp := eisAmp
  amp_sq := ae_of_all _ eisAmp_sq
  unit := hu
  unfold_one G F _ hn := packet_unfold h hp G F hn
  cuspidal F _ hn u := hc.probe_eq F hn u
  continuous_part F p hpr j := by
    rw [packetVector_pos F (pow_pos hpr.pos j)]
    exact (h.recover (hp F p hpr j)).1

theorem packet_kuznetsov (h : IncompleteGram) (hp : PrimePairings)
    (hc : CuspModes s b) (hu : ∀ u, s.normSq u = 1) (hd : Discrete s)
    {g : ℂ → ℂ} {M : ℕ} (hw : PaleyWiener g M) (hm : 1 ≤ M) :
    PrimePowerKuznetsov s (window g) := by
  apply Maass.Kuz.kuznetsov (packetResolution h hp hc hu) hd
  filter_upwards [window_transforms hw hm] with Y hY
  exact hY.map Transforms.localFormula

#print axioms packet_unfold
#print axioms packet_kuznetsov


open Maass.Density.Cuspidal
open scoped Function

/-- The density limit on the concrete cusp space from two incomplete-series
pairings and the cuspidal operator, Fourier and L-function inputs. -/
theorem packet_density (K : SurfaceKernel) (T : ℕ → levelCusp →L[ℂ] levelCusp)
    (hp : (cuspOperator K).IsPositive) (hi : Function.Injective (cuspOperator K))
    (hg : ‖cuspOperator K‖ ≤ 4/5)
    (hs : ∀ i, (T i).IsSymmetric)
    (ht : Pairwise (Commute on (fun i => (T i).toLinearMap)))
    (hc : ∀ i, Commute (cuspOperator K).toLinearMap (T i).toLinearMap)
    (first : levelCusp → ℂ) (zeros : levelCusp → ℕ → ℂ)
    {F : ℝ → ℂ} {h : ℂ → ℂ} {M : ℕ} (hm : 4 ≤ M)
    (hw : PaleyWiener h M) (hcont : ContDiff ℝ ∞ F) (he : Function.Even F)
    (hsupp : tsupport F ⊆ Set.Ioo (-(radius M)) (radius M))
    (hgram : IncompleteGram) (hpairs : PrimePairings)
    (hcusp : ∀ b t a, Realizes (cuspOperator K) T b t a →
      CuspModes (spectrum b t a first zeros) b)
    (hl : ∀ b t a, Realizes (cuspOperator K) T b t a →
      Nonempty (Explicit.MellinData (spectrum b t a first zeros))) :
    ∃ (b : HilbertBasis ℕ ℂ levelCusp) (t : ℕ → ℝ) (a : ℕ → ℕ → ℂ),
      Realizes (cuspOperator K) T b t a ∧
      let spec := spectrum b t a first zeros
      Discrete spec ∧ (∀ᶠ Y : ℝ in atTop, trace spec (window h) Y 1 ≠ 0) ∧
      Tendsto (average spec (window h) F) atTop (𝓝 (F 0 + test F 0 / 2)) ∧
      Tendsto (fun n : ℕ => average spec (window h) F ((2*n+1:ℕ):ℝ))
        atTop (𝓝 (F 0 + test F 0 / 2)) := by
  let m := cuspModel K T hp hi hg hs ht hc
  apply m.from_mellin first zeros hm hw hcont he hsupp _ hl
  intro B t a hr
  apply packet_kuznetsov hgram hpairs (hcusp B t a hr) _ (hr.discrete m.compact first zeros)
    hw (by omega)
  intro u
  change ‖B u‖ ^ 2 = (1 : ℝ)
  rw [B.orthonormal.1 u, one_pow]

#print axioms packet_density

end Maass.Kuz
