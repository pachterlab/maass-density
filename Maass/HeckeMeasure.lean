import Maass.HeckeDual

/-!
# Hyperbolic measure on the Hecke correspondence

For a fixed triangular representative the first marginal counts every
interior point twice, once for each sign of a reducing matrix. The
adjugate bijection exchanges the two projections of the full measure.
-/
noncomputable section
set_option autoImplicit false
open UpperHalfPlane ModularGroup MeasureTheory Set Filter
open scoped UpperHalfPlane ENNReal
namespace Maass.Kuz
namespace Tri
variable {n : ℕ}

lemma distinct_sign (k : Gamma) : k ≠ -k := by
  intro h
  have he : (1:Gamma) = -1 := by
    simpa using congrArg (fun g => k⁻¹ * g) h
  have ht := congrArg (fun g : Gamma => g 0 0) he
  norm_num at ht

lemma two_signs (z : ℍ) (k : Gamma) (hk : k • z ∈ fdo) :
    ∑' g : Gamma, fdo.indicator (fun _ => (1:ℝ≥0∞)) (g • z) = 2 := by
  classical
  rw [tsum_eq_sum (s := {k,-k})]
  · rw [Finset.sum_pair (distinct_sign k),SL_neg_smul,indicator_of_mem hk]
    norm_num
  intro g hg
  apply indicator_of_notMem
  intro hz
  have h : (g * k⁻¹) • (k • z) ∈ fdo := by
    rwa [SemigroupAction.mul_smul,inv_smul_smul]
  rcases eq_one_or_neg_one_of_mem_fdo_mem_fdo hk h with h|h
  · exact hg (by simp [mul_inv_eq_one.mp h])
  have he : g = -k := by simpa using congrArg (fun x => x * k) h
  exact hg (by simp [he])

lemma two_ae (p : Rep n) :
    ∀ᵐ z : ℍ, ∑' g : Gamma, fdo.indicator (fun _ => (1:ℝ≥0∞)) (move (p,g) z) = 2 := by
  filter_upwards [(atH_preserving p).quasiMeasurePreserving.ae tiles_ae] with z hz
  obtain ⟨q,hq⟩ := hz
  exact two_signs (atH p z) (deck q)⁻¹ hq

def patch (e : Edge n) : Set ℍ := move e ⁻¹' fdo ∩ fdo

lemma patch_meas (e : Edge n) : MeasurableSet (patch e) :=
  (isOpen_fdo.measurableSet.preimage (move_preserving e).measurable).inter isOpen_fdo.measurableSet

def graph (e : Edge n) (z : ℍ) := (xy z, xy (move e z))

lemma graph_meas (e : Edge n) : Measurable (graph e) :=
  xy_meas.prodMk (xy_meas.comp (move_preserving e).measurable)

def piece (e : Edge n) : Measure (Plane × Plane) :=
  (volume.restrict (patch e)).map (graph e)

lemma piece_swap (e : Edge n) : (piece e).map Prod.swap = piece (flip e) := by
  have h : move e ⁻¹' patch (flip e) = patch e := by
    ext z
    simp [patch,and_comm]
  have hm := (move_preserving e).restrict_preimage (patch_meas (flip e))
  rw [h] at hm
  rw [piece,piece,← hm.map_eq,Measure.map_map (graph_meas (flip e)) hm.measurable,
    Measure.map_map measurable_swap (graph_meas e)]
  congr 1
  ext z <;> simp [Function.comp,graph]



instance countableGamma : Countable Gamma :=
  Function.Injective.countable (f := fun g : Gamma => fun i j : Fin 2 => g i j)
    (by intro g k h; apply Matrix.SpecialLinearGroup.ext; intro i j; exact congrFun (congrFun h i) j)

def sheet (p : Rep n) := Measure.sum (fun g : Gamma => piece (p,g))
def total (n : ℕ) := Measure.sum (sheet (n:=n))

lemma total_eq (n : ℕ) : total n = Measure.sum (piece (n:=n)) := by
  ext s hs
  simp only [total,sheet,Measure.sum_apply _ hs]
  exact ENNReal.tsum_prod (f := fun p g => piece (p,g) s) |>.symm

lemma total_swap (n : ℕ) : (total n).map Prod.swap = total n := by
  rw [total_eq,Measure.map_sum measurable_swap.aemeasurable]
  simp_rw [piece_swap]
  exact Measure.sum_comp_equiv (reverse n) piece

lemma sheet_fst (p : Rep n) : (sheet p).map Prod.fst = (2:ℝ≥0∞) • quotientArea := by
  ext s hs
  have ht : MeasurableSet (xy ⁻¹' s) := hs.preimage xy_meas
  let A := xy ⁻¹' s ∩ fdo
  let f := fun (g : Gamma) (z : ℍ) => fdo.indicator (fun _ => (1:ℝ≥0∞)) (move (p,g) z)
  have hf (g : Gamma) : Measurable (f g) :=
    (measurable_const.indicator isOpen_fdo.measurableSet).comp (move_preserving (p,g)).measurable
  have hi (g : Gamma) : piece (p,g) (Prod.fst ⁻¹' s) = ∫⁻ z in A, f g z := by
    rw [piece,Measure.map_apply (graph_meas _) (hs.preimage measurable_fst),
      Measure.restrict_apply ((hs.preimage measurable_fst).preimage (graph_meas _))]
    have he : f g = (move (p,g) ⁻¹' fdo).indicator (fun _ => (1:ℝ≥0∞)) := by
      ext z
      by_cases h : move (p,g) z ∈ fdo
      · rw [indicator_of_mem (show z ∈ move (p,g) ⁻¹' fdo from h)]; exact indicator_of_mem h _
      · rw [indicator_of_notMem (show z ∉ move (p,g) ⁻¹' fdo from h)]; exact indicator_of_notMem h _
    rw [he,setLIntegral_indicator (isOpen_fdo.measurableSet.preimage
      (move_preserving (p,g)).measurable),setLIntegral_one]
    congr 1
    ext z
    simp [A,graph,patch,and_left_comm]
  rw [Measure.map_apply measurable_fst hs,sheet,Measure.sum_apply _ (hs.preimage measurable_fst),
    Measure.smul_apply,quotientArea,Measure.map_apply xy_meas hs,Measure.restrict_apply ht]
  simp_rw [hi]
  rw [← lintegral_tsum (fun g => (hf g).aemeasurable)]
  have he : (fun z => ∑' g, f g z) =ᵐ[volume.restrict A] fun _ => 2 :=
    ae_restrict_of_ae (two_ae p)
  rw [lintegral_congr_ae he,setLIntegral_const]
  rfl

#print axioms total_swap
#print axioms sheet_fst



def mult (n : ℕ) : ℝ≥0∞ := Fintype.card (Rep n) * (2:ℝ≥0∞)
def law (n : ℕ) := (mult n)⁻¹ • total n

lemma mult_ne_zero (hn : 0 < n) : mult n ≠ 0 := by
  let p : Rep n := ⟨⟨(1,n),Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hn.ne'⟩⟩,⟨0,hn⟩⟩
  have h : 0 < Fintype.card (Rep n) := Fintype.card_pos_iff.mpr ⟨p⟩
  unfold mult
  positivity

lemma mult_ne_top (n : ℕ) : mult n ≠ ⊤ := by unfold mult; finiteness

lemma total_fst (n : ℕ) : (total n).map Prod.fst = mult n • quotientArea := by
  rw [total,Measure.map_sum measurable_fst.aemeasurable,Measure.sum_fintype]
  simp_rw [sheet_fst]
  ext s hs
  simp [mult,mul_assoc]

lemma fst_preserving (hn : 0 < n) :
    MeasurePreserving Prod.fst (law n) quotientArea := by
  refine ⟨measurable_fst,?_⟩
  rw [law,Measure.map_smul,total_fst,smul_smul,ENNReal.inv_mul_cancel
    (mult_ne_zero hn) (mult_ne_top n),one_smul]

lemma swap_preserving (n : ℕ) : MeasurePreserving Prod.swap (law n) (law n) := by
  refine ⟨measurable_swap,?_⟩
  rw [law,Measure.map_smul,total_swap]

lemma snd_preserving (hn : 0 < n) :
    MeasurePreserving Prod.snd (law n) quotientArea :=
  (fst_preserving hn).comp (swap_preserving n)

lemma total_eq_law (hn : 0 < n) : total n = mult n • law n := by
  rw [law,smul_smul,ENNReal.mul_inv_cancel (mult_ne_zero hn) (mult_ne_top n),one_smul]

lemma sheet_le (p : Rep n) : sheet p ≤ mult n • law n := by
  rw [← total_eq_law (n_pos p),total]
  exact Measure.le_sum _ p

#print axioms fst_preserving
#print axioms snd_preserving

end Tri

end Maass.Kuz
