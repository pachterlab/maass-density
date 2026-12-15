import Maass.HeckeComposition

/-!
# The Hecke algebra on cusp vectors with continuous representatives

The prime recurrence implies commutation with all indices by strong
induction. We work on the space of continuous representatives and
later use separating operators to transfer the identities.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped UpperHalfPlane
namespace Maass.Kuz
namespace Tri

def HasWave (v : levelCusp) := ∃ W : Wave, ⇑v.val =ᵐ[quotientArea] W.f

variable {v : levelCusp} {p n m : ℕ}

lemma HasWave.hecke (h : HasWave v) (n : ℕ) : HasWave (cuspHecke n v) := by
  obtain ⟨W,hw⟩ := h
  exact ⟨_,cuspHecke_ae n v W hw⟩

lemma HasWave.one (h : HasWave v) : cuspHecke 1 v = v := by
  obtain ⟨W,hw⟩ := h
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [cuspHecke_ae 1 v W hw,hw,fundamental.upper] with z hz hh hp
  rw [hz,hh]
  exact (W.hecke_one z.1 hp z.2).trans (one_mul _)

theorem HasWave.recurrence (h : HasWave v) (hp : p.Prime) (hn : 0 < n) :
    cuspHecke p (cuspHecke n v) =
    cuspHecke (p*n) v + if p ∣ n then cuspHecke (n/p) v else 0 := by
  obtain ⟨W,hw⟩ := h
  have he := cuspHecke_ae p _ _ (cuspHecke_ae n v W hw)
  by_cases hd : p ∣ n
  · rw [if_pos hd]
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [he,cuspHecke_ae (p*n) v W hw,cuspHecke_ae (n/p) v W hw,
      Lp.coeFn_add (cuspHecke (p*n) v).val (cuspHecke (n/p) v).val,
      fundamental.upper] with z hz h1 h2 ha hpos
    exact hz.trans ((Products.compose W hp hn hpos).trans (by
      rw [if_pos hd,← h1,← h2]; exact ha.symm))
  rw [if_neg hd,add_zero]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [he,cuspHecke_ae (p*n) v W hw,fundamental.upper] with z hz h1 hpos
  exact hz.trans ((Products.compose W hp hn hpos).trans (by
    rw [if_neg hd,add_zero]; exact h1.symm))

lemma HasWave.primes (h : HasWave v) (hp : p.Prime) (hq : n.Prime) :
    cuspHecke p (cuspHecke n v) = cuspHecke n (cuspHecke p v) := by
  by_cases he : n = p
  · rw [he]
  rw [h.recurrence hp hq.pos,h.recurrence hq hp.pos,mul_comm p n,
    if_neg (mt (hq.dvd_iff_eq hp.ne_one).mp he),if_neg (mt (hp.dvd_iff_eq hq.ne_one).mp (Ne.symm he))]

theorem commute_of_primes (A : levelCusp →L[ℂ] levelCusp)
    (ha : ∀ v, HasWave v → HasWave (A v))
    (hp : ∀ (p : ℕ), p.Prime → ∀ v, HasWave v →
      A (cuspHecke p v) = cuspHecke p (A v))
    (n : ℕ) (hn : 0 < n) : ∀ v, HasWave v → A (cuspHecke n v) = cuspHecke n (A v) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv
    by_cases h1 : n = 1
    · rw [h1,hv.one,(ha _ hv).one]
    obtain ⟨p,hp',m,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hm := Nat.pos_of_mul_pos_left hn
    have hl : m < p*m := lt_mul_of_one_lt_left hm hp'.one_lt
    have hx := congrArg A (hv.recurrence hp' hm)
    rw [hp _ hp' _ (hv.hecke m),ih m hl hm v hv,(ha v hv).recurrence hp' hm,map_add] at hx
    by_cases hd : p ∣ m
    · rw [if_pos hd,if_pos hd,ih (m/p) ((Nat.div_le_self _ _).trans_lt hl)
        (Nat.div_pos (Nat.le_of_dvd hm hd) hp'.pos) v hv] at hx
      exact (add_right_cancel hx).symm
    · simpa [hd] using hx.symm

theorem HasWave.commute (h : HasWave v) (hm : 0 < m) (hn : 0 < n) :
    cuspHecke m (cuspHecke n v) = cuspHecke n (cuspHecke m v) := by
  have hp (p : ℕ) (hp : p.Prime) (u : levelCusp) (hu : HasWave u) :
      cuspHecke p (cuspHecke m u) = cuspHecke m (cuspHecke p u) :=
    commute_of_primes (cuspHecke p) (fun _ hx => hx.hecke p)
      (fun _ hq _ hx => hx.primes hp hq) m hm u hu
  exact commute_of_primes (cuspHecke m) (fun _ hx => hx.hecke m)
    (fun p hq u hu => (hp p hq u hu).symm) n hn v h

#print axioms HasWave.recurrence
#print axioms HasWave.commute


open Finset

lemma row_neg {f : ℝ → ℂ} (hf : Function.Periodic f 1) {d : ℕ} (hd : 0 < d) (x : ℝ) :
    heckeRow (fun z => f (-z)) d x = heckeRow f d (-x) := by
  let F := fun i : ℕ => f ((-x+i)/d)
  have hm : F d = F 0 := by
    simpa [F,show (-x+d)/(d:ℝ) = -x/d+1 by field_simp] using hf (-x/d)
  have hs : (∑ i ∈ range d, F (i+1)) = ∑ i ∈ range d, F i := by
    apply add_right_cancel (b:=F 0)
    rw [← sum_range_succ',sum_range_succ,hm]
  change _ = ∑ i ∈ range d, F i
  rw [← hs,← sum_range_reflect (fun i => F (i+1))]
  apply sum_congr rfl
  intro i hi
  have he : d - 1 - i + 1 = d-i := by have := mem_range.mp hi; omega
  dsimp only [F]
  rw [he,Nat.cast_sub (Nat.le_of_lt (mem_range.mp hi)),
    show (-x + ((d:ℝ)-i))/d = -((x+i)/d)+1 by field_simp; ring,hf]

def reflected (W : Wave) : Wave where
  f := W.f ∘ mirror
  cont := W.cont.comp (by change ContinuousOn (fun z : Plane => (z.1,-z.2)) _; fun_prop)
    (fun _ h => ⟨h.1,Set.mem_univ _⟩)
  invariant i z hz := by
    let w : ℍ := ⟨point z.2 z.1,by simpa using hz⟩
    have he : xy w = z := by simp [xy,w]
    rw [← he,chart_xy,Function.comp_apply,Function.comp_apply,W.mirror_automorphic]

lemma reflected_ae (v : levelCusp) (W : Wave) (hw : ⇑v.val =ᵐ[quotientArea] W.f) :
    ⇑(cuspReflection v).val =ᵐ[quotientArea] (reflected W).f := by
  filter_upwards [reflection_ae v.val,mirror_preserving.quasiMeasurePreserving.ae hw] with z hz hh
  exact hz.trans hh

lemma reflected_hecke (W : Wave) (n : ℕ) {z : Plane} (hz : 0 < z.1) :
    (reflected W).hecke n z = reflected (W.hecke n) z := by
  rcases z with ⟨y,x⟩
  change 0 < y at hz
  change heckeValue (reflected W) n y x = heckeValue W n y (-x)
  rw [heckeValue,heckeValue]
  congr 1
  apply sum_congr rfl
  rintro ⟨a,d⟩ h
  obtain ⟨ha,hd⟩ := triangle_pos h
  change 0 < a at ha
  change 0 < d at hd
  change heckeRow (fun t => W (a*y/d,-t)) d (a*x) =
    heckeRow (fun t => W (a*y/d,t)) d (a*(-x))
  rw [mul_neg]
  exact row_neg (W.periodic (by positivity)) hd (a*x)

theorem HasWave.reflect_commute (h : HasWave v) (n : ℕ) :
    cuspHecke n (cuspReflection v) = cuspReflection (cuspHecke n v) := by
  obtain ⟨W,hw⟩ := h
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [cuspHecke_ae n _ _ (reflected_ae v W hw),
    reflected_ae _ _ (cuspHecke_ae n v W hw),fundamental.upper] with z h1 h2 hz
  exact h1.trans ((reflected_hecke W n hz).trans h2.symm)

#print axioms HasWave.reflect_commute

end Tri

end Maass.Kuz
