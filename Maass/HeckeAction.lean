import Maass.HeckeCosets

/-!
# Automorphy of the normalized Hecke action

Compose fractional linear maps before reducing the triangular
representatives. This identifies the pointwise transform of a wave
with another continuous automorphic wave, at every positive height.
-/
noncomputable section
set_option autoImplicit false
open Matrix UpperHalfPlane Real Set
open scoped UpperHalfPlane ComplexConjugate
namespace Maass.Kuz
namespace Tri
variable {n : ℕ}

def Rel (M : Mat) (z w : ℍ) : Prop :=
  M 0 0 * (z:ℂ) + M 0 1 = (w:ℂ) * (M 1 0 * (z:ℂ) + M 1 1)

lemma Rel.comp {M N : Mat} {z u w : ℍ} (hm : Rel M u w) (hn : Rel N z u) :
    Rel (M * N) z w := by
  unfold Rel at *
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  push_cast
  linear_combination ((M 0 0:ℂ) - (w:ℂ) * M 1 0) * hn +
    ((N 1 0:ℂ) * (z:ℂ) + N 1 1) * hm

lemma gamma_rel (g : Gamma) (z : ℍ) : Rel g.val z (g • z) := by
  have he := frac_eq g z
  unfold frac at he
  have h : (g 1 0:ℂ) * (z:ℂ) + g 1 1 ≠ 0 := by
    intro h
    rw [h,div_zero] at he
    exact (g • z).im_pos.ne (by simpa using congrArg Complex.im he)
  exact (div_eq_iff h).mp he

def act (p : Rep n) (u : Plane) : Plane := (a p*u.1/d p,(a p*u.2+b p)/d p)
lemma act_pos (p : Rep n) {u : Plane} (h : 0 < u.1) : 0 < (act p u).1 :=
  div_pos (mul_pos (by exact_mod_cast a_pos p) h) (by exact_mod_cast d_pos p)

def atH (p : Rep n) (z : ℍ) : ℍ :=
  ⟨point (act p (xy z)).2 (act p (xy z)).1,by simpa using act_pos p (u := xy z) z.im_pos⟩

@[simp] lemma xy_atH (p : Rep n) (z : ℍ) : xy (atH p z) = act p (xy z) := by
  simp [xy,atH]

lemma upper_rel (p : Rep n) (z w : ℍ) : Rel (upper p) z w ↔ atH p z = w := by
  have hd : (d p:ℂ) ≠ 0 := by exact_mod_cast (d_pos p).ne'
  have he : (atH p z:ℂ) = ((a p:ℂ)*z+b p)/d p := by
    rw [atH,coe_mk,act,point]
    dsimp
    push_cast
    conv_rhs => rw [← point_xy z,point]
    ring
  rw [UpperHalfPlane.ext_iff,he,div_eq_iff hd]
  simp [Rel,upper]

theorem perm_act (g : Gamma) (p : Rep n) (z : ℍ) :
    ∃ k : Gamma, k • atH p (g • z) = atH (perm g p) z := by
  obtain ⟨k,h⟩ := index_spec g p
  have he := (gamma_rel k (atH p (g • z))).comp
    (((upper_rel p (g • z) _).mpr rfl).comp (gamma_rel g z))
  rw [h,upper_rel] at he
  exact ⟨k,he.symm⟩

end Tri


theorem heckeValue_sum (W : Wave) (n : ℕ) (z : Plane) :
    heckeValue W n z.1 z.2 =
      (↑(√n):ℂ)⁻¹ * ∑ p : Tri.Rep n, W (Tri.act p z) := by
  rw [heckeValue,Fintype.sum_sigma,← Finset.sum_attach _ (triangle W z.1 · z.2)]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨⟨a,d⟩,h⟩ _
  simp only [triangle,heckeRow,Tri.act,Tri.a,Tri.b,Tri.d]
  rw [← Fin.sum_univ_eq_sum_range (fun b => W (a*z.1/d,(a*z.2+b)/d)) d]

theorem heckeValue_auto (W : Wave) (n : ℕ) (g : Gamma) (z : ℍ) :
    heckeValue W n (xy (g • z)).1 (xy (g • z)).2 =
    heckeValue W n (xy z).1 (xy z).2 := by
  rw [heckeValue_sum,heckeValue_sum,← Equiv.sum_comp (Tri.perm g)
    (fun p : Tri.Rep n => W (Tri.act p (xy z)))]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  obtain ⟨k,hk⟩ := Tri.perm_act g p z
  rw [← Tri.xy_atH,← Tri.xy_atH,← hk,W.automorphic]

def Wave.hecke (W : Wave) (n : ℕ) : Wave where
  f z := heckeValue W n z.1 z.2
  cont := by
    simp_rw [heckeValue_sum]
    apply continuousOn_const.mul
    apply continuousOn_finset_sum
    intro p _
    exact W.cont.comp (by unfold Tri.act; fun_prop)
      (fun _ h => ⟨Tri.act_pos p h.1,mem_univ _⟩)
  invariant i z hz := by
    let w : ℍ := ⟨point z.2 z.1,by simpa using hz⟩
    have he : xy w = z := by simp [xy,w]
    rw [← he,chart_xy,heckeValue_auto]

#print axioms heckeValue_auto
#print axioms Wave.hecke


open MeasureTheory Filter

lemma Wave.hecke_coeff (W : Wave) (n m : ℕ) (y : ℝ) :
    (W.hecke n).coeff m y = Maass.Kuz.fourierCoeff (heckeValue W n y) m := by
  rw [Maass.Kuz.fourierCoeff,intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem Wave.hecke_zero (W : Wave) (h : ∀ v : ℝ, 0 < v → W.coeff 0 v = 0)
    (n : ℕ) {y : ℝ} (hy : 0 < y) : (W.hecke n).coeff 0 y = 0 := by
  rw [W.hecke_coeff]
  exact Maass.Kuz.hecke_zero W h n hy

theorem Wave.hecke_one (W : Wave) : HeckeEigen W 1 1 := by
  intro y _ x
  norm_num [heckeValue,triangle,heckeRow]

lemma Wave.eigen_ae {W : Wave} {n : ℕ} {c : ℂ}
    (h : (W.hecke n).f =ᵐ[quotientArea] fun z => c * W z) : HeckeEigen W n c := by
  intro y hy x
  refine quotient_ext (g := fun z => c * W z) (W.hecke n).cont_xy (continuous_const.mul W.cont_xy)
    (W.hecke n).automorphic ?_ h (y,x) hy
  intro g z
  simp only [W.automorphic]

theorem Wave.joint_ae {W : Wave} {a : ℕ → ℂ}
    (h : ∀ n, 1 < n → (W.hecke n).f =ᵐ[quotientArea] fun z => conj (a n) * W z) :
    JointHecke W (normalized a) := by
  intro n hn
  by_cases hm : n = 1
  · simpa [hm,normalized] using W.hecke_one
  · rw [normalized,if_neg hm]
    exact eigen_ae (h n (by omega))

#print axioms Wave.joint_ae


/-- Once the family acts by reflection and by the finite Hecke sums on
representatives, only the first Bessel mode needs to be read off from
the common eigenvector. -/
theorem Joint.with_hecke {ι : Type} (f : Family ι levelCusp) (j : ι)
    (hj : f.op j = cuspReflection) (k : ℕ → ι)
    (hk : ∀ n, 1 < n → ∀ (v : levelCusp) (W : Wave), ⇑v.val =ᵐ[quotientArea] W.f →
      ⇑(f.op (k n) v).val =ᵐ[quotientArea] (W.hecke n).f)
    (hm : ∀ (v : levelCusp) (χ : ι → ℂ), v ≠ 0 → (∀ i, f.op i v = χ i • v) →
      ∃ (W : Wave) (t : ℝ) (A : ℂ), ⇑v.val =ᵐ[quotientArea] W.f ∧
        0 ≤ t ∧ ∀ y : ℝ, 0 < y → W.coeff 1 y = conj A * (√y:ℂ) * waveK t y) :
    Nonempty ModeBasis := by
  apply with_reflection f j hj
  intro v χ hv he
  obtain ⟨W,t,A,hw,ht,hA⟩ := hm v χ hv he
  refine ⟨W,t,fun n => conj (χ (k n)),A,hw,ht,Wave.joint_ae ?_,hA⟩
  intro n hn
  have h := hk n hn v W hw
  rw [he] at h
  simp only [starRingEnd_self_apply]
  refine h.symm.trans ?_
  exact (Lp.coeFn_smul (χ (k n)) v.val).trans (hw.mono fun _ hx => congrArg (χ (k n) * ·) hx)

#print axioms Joint.with_hecke

end Maass.Kuz
