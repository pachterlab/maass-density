import Maass.GaussianConcentration

/-!
# Separation and construction of the spectral basis

Bounded continuous functions on the coordinate plane suffice as tests.
Their lifts are continuous on the open fundamental region, a set of
full measure for the quotient. Symmetry moves the normalized approximate
identity to these tests. Density in L² then gives separation.
-/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Set Filter Topology ModularGroup UpperHalfPlane
open scoped UpperHalfPlane ENNReal ComplexConjugate InnerProductSpace
namespace Maass.Kuz
namespace Hyperbolic
open Automorphic

abbrev asVector := BoundedContinuousFunction.toLp 2 quotientArea ℂ
  (E:=ℂ)

lemma testing_ae (f : BoundedContinuousFunction Plane ℂ) : up (asVector f) =ᵐ[volume] f ∘ proj :=
  by
    have h : ⇑(asVector f) =ᵐ[quotientArea] ⇑f :=
      BoundedContinuousFunction.coeFn_toLp 2 quotientArea ℂ f
    filter_upwards [proj_quasi.ae h] with z hz
    exact hz

lemma proj_cont {z : ℍ} (hz : z ∈ fdo) : ContinuousAt proj z := by
  have he : proj =ᶠ[𝓝 z] xy := by
    filter_upwards [isOpen_fdo.mem_nhds hz] with w hw
    rw [proj,rep_mem hw]
  have hc : Continuous xy := continuous_im.prodMk continuous_re
  exact hc.continuousAt.congr he.symm

lemma test_limit (f : BoundedContinuousFunction Plane ℂ) :
    ∀ᵐ z ∂domain, Tendsto (fun n => normalized (probeScale n) (asVector f) z)
      atTop (𝓝 (up (asVector f) z)) := by
  filter_upwards [ae_restrict_mem isOpen_fdo.measurableSet,ae_restrict_of_ae (testing_ae f)]
    with z hz he
  rw [he]
  exact approximate (testing_ae f) (f.continuous.continuousAt.comp (proj_cont hz))
    (fun w => f.norm_coe_le_norm (proj w))

lemma test_bound (u : ℝ) (f : BoundedContinuousFunction Plane ℂ) (z : ℍ) :
    ‖normalized u (asVector f) z‖ ≤ ‖f‖ := by
  apply normalized_le
  filter_upwards [testing_ae f] with w hw
  rw [hw]
  exact f.norm_coe_le_norm (proj w)

theorem weak_test (v : Surface) (f : BoundedContinuousFunction Plane ℂ) :
    Tendsto (fun n => ⟪v,operator (probeScale n) (asVector f)⟫_ℂ / (mass (probeScale n):ℂ))
      atTop (𝓝 ⟪v,asVector f⟫_ℂ) := by
  let G := fun n z => normalized (probeScale n) (asVector f) z * conj (up v z)
  have he (n : ℕ) : ⟪v,operator (probeScale n) (asVector f)⟫_ℂ / (mass (probeScale n):ℂ) =
      ∫ z, G n z ∂domain := by
    erw [pairing,← integral_div]
    apply integral_congr_ae
    filter_upwards with z
    unfold G normalized
    rw [div_mul_eq_mul_div]
  rw [test (asVector f) v]
  simp_rw [he]
  apply tendsto_integral_of_dominated_convergence _ _ ((up_int v).norm.const_mul ‖f‖)
  · intro n
    filter_upwards with z
    unfold G
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (test_bound _ _ _) (norm_nonneg _)
  · filter_upwards [test_limit f] with z hz
    exact hz.mul tendsto_const_nhds
  intro n
  exact (((smooth_cont _ _).measurable.div_const _).mul
    (Complex.continuous_conj.measurable.comp (up_meas v))).aestronglyMeasurable




theorem separates (v : Surface) (hv : ∀ n, operator (probeScale n) v = 0) : v = 0 := by
  have htest (f : BoundedContinuousFunction Plane ℂ) : ⟪v,asVector f⟫_ℂ = 0 := by
    apply tendsto_nhds_unique (weak_test v f)
    refine tendsto_const_nhds.congr fun n => ?_
    have hsym : ⟪operator (probeScale n) v,asVector f⟫_ℂ =
        ⟪v,operator (probeScale n) (asVector f)⟫_ℂ := symmetric _ _ _
    rw [← hsym,hv,inner_zero_left,zero_div]
  have hd : DenseRange asVector :=
    BoundedContinuousFunction.toLp_denseRange ℂ quotientArea ℂ (by norm_num)
  have h : ⟪v,v⟫_ℂ = 0 :=
    hd.induction_on (p:=fun w => ⟪v,w⟫_ℂ = 0) v
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) htest
  exact inner_self_eq_zero.mp h

theorem cuspSeparates (v : levelCusp) (h : ∀ n, cuspOp (probeScale n) v = 0) :
    v = 0 := by
  apply Subtype.ext
  exact separates v.val fun n => congrArg Subtype.val (h n)

def family : Joint.RadialFamily where
  op := cuspOp
  symmetric := cuspSymmetric
  probe := probeScale
  separates := cuspSeparates
  regular n := cuspRegular (probeScale n)
  action := cuspAction

/-- Existence on the concrete modular surface. No spectral data are inputs. -/
theorem basis : Nonempty ModeBasis := family.basis

#print axioms weak_test
#print axioms separates
#print axioms basis

end Hyperbolic

end Maass.Kuz
