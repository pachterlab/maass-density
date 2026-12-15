import Maass.MellinPackets

/-!
# Scattering on the critical line

For the conjugated Fourier convention used in the pairings the phase
is Λ(1+2it) / Λ(1−2it). Reflection followed by multiplication by this
phase is a unitary involution. The value at the pole is immaterial in L².
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace Maass.Kuz

lemma positive_cpow_conj {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x:ℂ) ^ conj s = conj ((x:ℂ)^s) := by
  rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hx.le]; exact pi_pos.ne),
    Complex.conj_ofReal]

lemma zeta_conj_open {z : ℂ} (hz : 1 < z.re) :
    riemannZeta (conj z) = conj (riemannZeta z) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hz),
    zeta_eq_tsum_one_div_nat_add_one_cpow hz,Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  have h := positive_cpow_conj (show (0:ℝ) < n+1 by positivity) z
  push_cast at h
  rw [map_div₀,map_one,h]

lemma eisArg_ne_one {t : ℝ} (ht : t ≠ 0) : eisArg t ≠ 1 := by
  intro he
  have hi := congrArg Complex.im he
  simp [eisArg,ht] at hi

lemma eisArg_ne_zero (t : ℝ) : eisArg t ≠ 0 := by
  intro he
  have hi := congrArg Complex.re he
  simp [eisArg] at hi

lemma eisArg_neg (t : ℝ) : eisArg (-t) = conj (eisArg t) := by
  simp [eisArg,map_ofNat]

lemma zeta_conj_one {t : ℝ} (ht : t ≠ 0) :
    riemannZeta (eisArg (-t)) = conj (riemannZeta (eisArg t)) := by
  let f := fun x : ℝ => eisArg t + x
  have hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (eisArg t)) := by
    have hh := (show Continuous f by unfold f; fun_prop).tendsto 0
    rw [show f 0 = eisArg t by simp [f]] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hn := Complex.continuous_conj.continuousAt.tendsto.comp hf
  rw [← eisArg_neg] at hn
  have h₁ := (differentiableAt_riemannZeta (eisArg_ne_one (neg_ne_zero.mpr ht))).continuousAt.tendsto.comp hn
  have h₂ := Complex.continuous_conj.continuousAt.tendsto.comp
    ((differentiableAt_riemannZeta (eisArg_ne_one ht)).continuousAt.tendsto.comp hf)
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (zeta_conj_open (z := f x) (by simpa [f,eisArg] using (show 0 < x from hx))).symm

lemma gammaR_conj (z : ℂ) : Complex.Gammaℝ (conj z) = conj (Complex.Gammaℝ z) := by
  rw [Complex.Gammaℝ_def,Complex.Gammaℝ_def,map_mul,← Complex.Gamma_conj,
    ← positive_cpow_conj pi_pos]
  simp [map_ofNat]

lemma completed_conj_one {t : ℝ} (ht : t ≠ 0) :
    completedRiemannZeta (eisArg (-t)) = conj (completedRiemannZeta (eisArg t)) := by
  have h := zeta_conj_one ht
  rw [riemannZeta_def_of_ne_zero (eisArg_ne_zero _),
    riemannZeta_def_of_ne_zero (eisArg_ne_zero _),map_div₀,← gammaR_conj,← eisArg_neg] at h
  have hn : Complex.Gammaℝ (eisArg (-t)) ≠ 0 := by
    intro he
    have hq := gammaR_eis (-t)
    rw [he,norm_zero,zero_pow (by decide)] at hq
    exact (ne_of_gt (show 0 < 1 / cosh (π*(-t)) from one_div_pos.mpr (cosh_pos _))) hq.symm
  exact (div_left_inj' hn).mp h

lemma eisAmp_ne (t : ℝ) : eisAmp t ≠ 0 := by
  have hz := riemannZeta_ne_zero_of_one_le_re (s := eisArg t) (by simp [eisArg])
  have hp : 0 < density t := by
    change 0 < cosh (π*t) / (π*‖riemannZeta (eisArg t)‖^2)
    exact div_pos (cosh_pos _) (mul_pos pi_pos (pow_pos (norm_pos_iff.mpr hz) _))
  intro he
  rw [← eisAmp_sq,he,norm_zero] at hp
  norm_num at hp

def phaseE (t : ℝ) := eisAmp t / eisAmp (-t)

theorem phaseE_eq {t : ℝ} (ht : t ≠ 0) :
    phaseE t = completedRiemannZeta (eisArg t) / completedRiemannZeta (eisArg (-t)) := by
  rw [phaseE,eisAmp,eisAmp,completed_conj_one ht,map_inv₀,map_mul,Complex.conj_ofReal,
    map_inv₀,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,inv_div_inv]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pi_pos).ne')

theorem norm_phaseE (t : ℝ) : ‖phaseE t‖ = 1 := by
  by_cases ht : t = 0
  · simp [ht,phaseE,eisAmp_ne]
  have he : eisAmp (-t) = conj (eisAmp t) := by
    simp [eisAmp,completed_conj_one ht]
  rw [phaseE,norm_div,he,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr (eisAmp_ne _))]

lemma phaseE_inv (t : ℝ) : phaseE t * phaseE (-t) = 1 := by
  rw [phaseE,phaseE,neg_neg,div_mul_div_cancel₀ (eisAmp_ne _),div_self (eisAmp_ne _)]

lemma eisAmp_meas : Measurable eisAmp := by
  apply measurable_of_continuousOn_compl_singleton (0:ℝ)
  intro t ht
  have hc : ContinuousAt (fun u => completedRiemannZeta (eisArg u)) t :=
    (differentiableAt_completedZeta (eisArg_ne_zero _) (eisArg_ne_one ht)).continuousAt.comp
      (show Continuous eisArg by unfold eisArg; fun_prop).continuousAt
  have hn : (↑(√π)*completedRiemannZeta (eisArg t):ℂ) ≠ 0 := by
    intro h
    exact eisAmp_ne t (by simp [eisAmp,h])
  exact ((continuousAt_const.mul hc).inv₀ hn).star.continuousWithinAt


lemma phaseE_meas : Measurable phaseE :=
  eisAmp_meas.div (eisAmp_meas.comp measurable_neg)

def scatterFn (u : Line) (t : ℝ) := phaseE t * u (-t)

lemma scatter_mem (u : Line) : MemLp (scatterFn u) 2 volume := by
  have hm := (Lp.memLp u).comp_measurePreserving (Measure.measurePreserving_neg volume)
  apply hm.mono (phaseE_meas.aestronglyMeasurable.mul hm.1)
  exact ae_of_all _ (fun t => by simp [norm_phaseE])

def scatterLine (u : Line) : Line := (scatter_mem u).toLp _

lemma scatterLine_ae (u : Line) : ⇑(scatterLine u) =ᵐ[volume] scatterFn u :=
  (scatter_mem u).coeFn_toLp

def scattering : Line →ₗᵢ[ℂ] Line where
  toFun := scatterLine
  map_add' u v := by
    apply Lp.ext
    filter_upwards [scatterLine_ae (u+v),Lp.coeFn_add (scatterLine u) (scatterLine v),
      scatterLine_ae u,scatterLine_ae v,
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (Lp.coeFn_add u v)]
      with t ha hb hu hv he
    rw [ha,hb,Pi.add_apply,hu,hv,scatterFn,he,Pi.add_apply,mul_add]
    rfl
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [scatterLine_ae (c • u),Lp.coeFn_smul c (scatterLine u),scatterLine_ae u,
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (Lp.coeFn_smul c u)]
      with t ha hb hu he
    rw [ha,RingHom.id_apply,hb,Pi.smul_apply,hu,scatterFn,he,Pi.smul_apply,smul_eq_mul,
      smul_eq_mul,scatterFn,mul_left_comm]
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [l2_square,l2_square,← integral_neg_eq_self (fun t => ‖u t‖^2)]
    apply integral_congr_ae
    filter_upwards [scatterLine_ae u] with t he
    change ‖scatterLine u t‖^2 = _
    rw [he,scatterFn,norm_mul,norm_phaseE,one_mul]

theorem scattering_ae (u : Line) :
    ∀ᵐ t : ℝ, scattering u t = phaseE t * u (-t) := scatterLine_ae u

theorem scattering_sq (u : Line) : scattering (scattering u) = u := by
  apply Lp.ext
  filter_upwards [scattering_ae (scattering u),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (scattering_ae u)]
    with t h h'
  rw [h,h',neg_neg,← mul_assoc,phaseE_inv,one_mul]

theorem scattering_symm (u v : Line) :
    ⟪scattering u,v⟫_ℂ = ⟪u,scattering v⟫_ℂ := by
  conv_lhs => rhs; rw [← scattering_sq v]
  rw [scattering.inner_map_map]

def symLine (u : Line) : Line := ((↑(√2):ℂ)⁻¹) • (u + scattering u)

theorem symLine_fixed (u : Line) : scattering (symLine u) = symLine u := by
  rw [symLine,map_smul,map_add,scattering_sq,add_comm]

theorem symLine_symm (u v : Line) : ⟪symLine u,v⟫_ℂ = ⟪u,symLine v⟫_ℂ := by
  rw [symLine,symLine,inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
    scattering_symm,map_inv₀,Complex.conj_ofReal]

lemma symLine_eq {u : Line} (h : scattering u = u) : symLine u = (↑(√2):ℂ) • u := by
  have ha : (↑(√2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hb : (↑(√2):ℂ)^2 = 2 := by norm_cast; exact sq_sqrt (by norm_num)
  have he : (↑(√2):ℂ)⁻¹ * 2 = ↑(√2) := by field_simp; exact hb.symm
  rw [symLine,h,← two_smul ℂ u,smul_smul,he]

lemma symLine_pair (u v : Line) :
    ⟪symLine u,symLine v⟫_ℂ = ⟪u,v + scattering v⟫_ℂ := by
  have ha : (↑(√2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [symLine_symm,symLine_eq (symLine_fixed _),symLine,smul_smul,mul_inv_cancel₀ ha,one_smul]

def packet (F : Test) : Packet := Gram.pair (symLine (critical F)) (pole F)

theorem packet_inner (F G : Test) :
    ⟪packet F,packet G⟫_ℂ =
      ⟪critical F,critical G + scattering (critical G)⟫_ℂ + ⟪pole F,pole G⟫_ℂ := by
  change ⟪Gram.pair _ _,Gram.pair _ _⟫_ℂ = _
  rw [WithLp.prod_inner_apply]
  exact congrArg (· + ⟪pole F,pole G⟫_ℂ) (symLine_pair _ _)

#print axioms phaseE_eq
#print axioms scattering_sq
#print axioms packet_inner


lemma packet_orthogonal_iff {x : Line} {r : ℂ} :
    Gram.pair x r ∈ Gram.nullSpace packet ↔ symLine x = 0 ∧ r = 0 := by
  have he (F : Test) : ⟪Gram.pair x r,packet F⟫_ℂ =
      ⟪Gram.pair (symLine x) r,rawPacket F⟫_ℂ := by
    rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
    exact congrArg (· + ⟪r,pole F⟫_ℂ) (symLine_symm x (critical F)).symm
  rw [Gram.null_iff]
  simp_rw [he]
  constructor
  · intro h
    have hh := rawPacket_total (w := Gram.pair (symLine x) r) (Gram.null_iff.mpr h)
    exact ⟨congrArg (fun u : Packet => u.ofLp.1) hh,congrArg (fun u : Packet => u.ofLp.2) hh⟩
  rintro ⟨hx,hr⟩ F
  rw [hx,hr,show Gram.pair (0:Line) (0:ℂ) = 0 from rfl,inner_zero_left]

theorem packet_span (x : Line) (r : ℂ) :
    Gram.pair x r ∈ (Gram.nullSpace packet)ᗮ ↔ scattering x = x := by
  constructor
  · intro h
    have hz : Gram.pair (x-scattering x) (0:ℂ) ∈ Gram.nullSpace packet :=
      packet_orthogonal_iff.mpr ⟨by rw [symLine,map_sub,scattering_sq,sub_add_sub_cancel,
        sub_self,smul_zero],rfl⟩
    have he := (Submodule.mem_orthogonal _ _).mp h _ hz
    rw [WithLp.prod_inner_apply] at he
    change ⟪x-scattering x,x⟫_ℂ + ⟪(0:ℂ),r⟫_ℂ = 0 at he
    rw [inner_zero_left,add_zero,inner_sub_left] at he
    have hh : ⟪scattering x - x,scattering x - x⟫_ℂ = 0 := by
      rw [inner_sub_right,inner_sub_left,inner_sub_left,scattering.inner_map_map,
        ← scattering_symm,he,sub_eq_zero.mp he,sub_self,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)
  · intro hx w hw
    obtain ⟨hu,hr⟩ := packet_orthogonal_iff (x := w.ofLp.1) (r := w.ofLp.2) |>.mp hw
    have hh : ⟪w.ofLp.1,x⟫_ℂ = 0 := by
      have hi := symLine_symm w.ofLp.1 x
      rw [hu,inner_zero_left,symLine_eq hx,inner_smul_right] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))
    rw [WithLp.prod_inner_apply,hr,inner_zero_left,add_zero]
    exact hh

#print axioms packet_span

end Maass.Kuz
