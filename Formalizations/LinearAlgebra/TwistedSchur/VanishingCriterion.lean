/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.LinearAlgebra.TwistedSchur.ReciprocalPairs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.Order.Filter.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A vanishing criterion for reduced determinants of reciprocal pairs, in every characteristic

Take the 2r pairs of consecutive elements of the residue classes modulo t of a finite set of
integers, and the determinant of the 2r binomials x^H - x^L evaluated at r points and at their
inverses. Over any infinite field, characteristic two included, this determinant is zero at all
points if and only if the set of the ends of the pairs is symmetric about a centre C/2 and some pair
has sum C. In particular the vanishing does not depend on the field. The step from the specialized
Schur polynomial to the reduced determinant is not formalized here.

## Main results

* `TwistedSchur.exists_isotropic`: if the 2r functionals attached to any r points are dependent, they are proportional in pairs on a subspace of dimension more than r
* `TwistedSchur.exists_reflection`: a subspace of dimension more than r on which the quotient of f(1/x) by f(x) is the same for every element f forces the reflection symmetry
* `TwistedSchur.det_reduced_eq_zero_of_reflects`: sufficiency of the criterion over any field
* `TwistedSchur.det_reduced_identically_zero_iff`: the vanishing criterion over any infinite field
* `TwistedSchur.identically_zero_field_independent`: the vanishing does not depend on the infinite field

## References

* C. Marín, *Schur polynomials twisted by roots of unity and reciprocal pairs: exactly three
  factors, and where they vanish*, arXiv:2608.09619 (2026), `prop:redcrit`.
-/

@[expose] public section

open Finset

namespace TwistedSchur

section Lines

variable {K E X : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- The functionals `a (z j)`, `b (z j)` of a family of points. -/
def evals (a b : X → Module.Dual K E) {ι : Type*} (z : ι → X) : ι ⊕ ι → Module.Dual K E :=
  Sum.elim (fun j => a (z j)) (fun j => b (z j))

omit [FiniteDimensional K E] in
/-- Independent functionals take arbitrary prescribed values. -/
theorem exists_forall_apply_eq {ι : Type*} [Finite ι] {v : ι → Module.Dual K E} (hv : LinearIndependent K v)
    (w : ι → K) : ∃ c, ∀ j, v j c = w j := by
  classical
  have := Fintype.ofFinite ι
  have hs : Function.Surjective (LinearMap.pi v) := by
    rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
    intro φ hφ
    have h0 : ∑ j, φ (Pi.single j 1) • v j = 0 := by
      ext c
      have := LinearMap.congr_fun hφ c
      simp only [LinearMap.dualMap_apply, LinearMap.zero_apply] at this
      rw [LinearMap.pi_apply_eq_sum_univ] at this
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.pi_apply, smul_eq_mul, mul_comm]
      congr 2
      ext k
      simp [Pi.single_apply, eq_comm]
    have := Fintype.linearIndependent_iff.1 hv _ h0
    ext j
    simp [this j]
  obtain ⟨c, hc⟩ := hs w
  exact ⟨c, fun j => by rw [← hc]; rfl⟩

omit [FiniteDimensional K E] in
theorem evals_comp (a b : X → Module.Dual K E) {ι κ : Type*} {z : ι → X} (hz : LinearIndependent K (evals a b z))
    {e : κ → ι} (he : Function.Injective e) : LinearIndependent K (evals a b (z ∘ e)) := by
  have h : evals a b (z ∘ e) = evals a b z ∘ Sum.map e e := by
    ext s c; rcases s with s | s <;> rfl
  rw [h]
  exact hz.comp _ (Sum.map_injective.2 ⟨he, he⟩)

/-- **Proportional evaluations.** Let `a x`, `b x` be two functionals for each point `x` of a set, on a space of
dimension `2 r`. If the `2 r` functionals of any `r` points are dependent, there is a subspace of dimension more than `r`
on which `a x` and `b x` are proportional for almost all `x`. -/
theorem exists_isotropic {r : ℕ} (l : Filter X) [l.NeBot] (a b : X → Module.Dual K E)
    (hE : Module.finrank K E = 2 * r) (h1 : ∀ c, c ≠ 0 → ∀ᶠ x in l, a x c ≠ 0)
    (h2 : ∀ c d y, a y c * b y d - b y c * a y d ≠ 0 → ∀ᶠ x in l, a x c * b x d - b x c * a x d ≠ 0)
    (h3 : ∀ z : Fin r → X, ¬ LinearIndependent K (evals a b z)) :
    ∃ W : Submodule K E, r + 1 ≤ Module.finrank K W ∧
      ∀ c ∈ W, ∀ d ∈ W, ∀ᶠ x in l, a x c * b x d = b x c * a x d := by
  classical
  -- a maximal independent family of points `y`
  obtain ⟨m, hmr, y, hy, hmax⟩ : ∃ m, m < r ∧ ∃ y : Fin m → X, LinearIndependent K (evals a b y) ∧
      ∀ z : Fin (m + 1) → X, ¬ LinearIndependent K (evals a b z) := by
    have hex : ∃ n, ∀ z : Fin n → X, ¬ LinearIndependent K (evals a b z) := ⟨r, h3⟩
    have hle := Nat.find_min' hex h3
    have hs := Nat.find_spec hex
    have hmin := fun k => @Nat.find_min _ _ hex k
    generalize Nat.find hex = n at hle hs hmin
    rcases n with _ | m
    · exact absurd linearIndependent_empty_type (hs Fin.elim0)
    · have := hmin m (Nat.lt_succ_self m)
      push Not at this
      obtain ⟨y, hy⟩ := this
      exact ⟨m, hle, y, hy, hs⟩
  have hopt : ∀ z : Option (Fin m) → X, ¬ LinearIndependent K (evals a b z) := fun z hz =>
    hmax _ (evals_comp a b hz (finSuccEquiv m).injective)
  -- for each point, one relation with the points of `y`
  have rel : ∀ x, ∃ α β : K, ∃ p q : Fin m → K, (α ≠ 0 ∨ β ≠ 0) ∧
      α • a x + β • b x = ∑ j, (p j • a (y j) + q j • b (y j)) := by
    intro x
    obtain ⟨g, hg, s, hs⟩ := Fintype.not_linearIndependent_iff.1 (hopt fun o => o.elim x y)
    simp only [Fintype.sum_sum_type, Fintype.sum_option, evals, Sum.elim_inl, Sum.elim_inr, Option.elim] at hg
    refine ⟨g (.inl none), g (.inr none), fun j => -g (.inl (some j)), fun j => -g (.inr (some j)), ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      rw [hcon.1, hcon.2] at hg
      have := Fintype.linearIndependent_iff.1 hy (Sum.elim (fun j => g (.inl (some j))) fun j => g (.inr (some j)))
        (by simpa [Fintype.sum_sum_type, evals] using hg)
      rcases s with (_ | j) | (_ | j)
      · exact hs hcon.1
      · exact hs (this (.inl j))
      · exact hs hcon.2
      · exact hs (this (.inr j))
    · ext e
      have h := LinearMap.congr_fun hg e
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
        neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h ⊢
      linear_combination h
  choose α β p q hne hrel using rel
  let D : Submodule K (Module.Dual K E) := Submodule.span K (Set.range (evals a b y))
  let Dx : X → Submodule K (Module.Dual K E) := fun x => D ⊔ Submodule.span K {a x, b x}
  have ha : ∀ x, a x ∈ Dx x := fun x => Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have hb : ∀ x, b x ∈ Dx x := fun x => Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have hDle : ∀ x, D ≤ Dx x := fun x => le_sup_left
  have hDrank : Module.finrank K D = 2 * m := by
    rw [finrank_span_eq_card hy]; simp; ring
  have hfin : ∀ z : Option (Fin m) → X, Module.finrank K (Submodule.span K (Set.range (evals a b z))) ≤ 2 * m + 1 := by
    intro z
    have hz := hopt z
    rw [linearIndependent_iff_card_eq_finrank_span] at hz
    have := finrank_range_le_card (R := K) (evals a b z)
    have hc : Fintype.card (Option (Fin m) ⊕ Option (Fin m)) = 2 * m + 2 := by simp; ring
    simp only [Set.finrank] at hz this
    omega
  -- not proportional components force the same span
  have key : ∀ i x x', a x ∉ D ∨ b x ∉ D → a x' ∉ D ∨ b x' ∉ D → p x i * q x' i - q x i * p x' i ≠ 0 →
      Dx x = Dx x' ∧ Module.finrank K (Dx x) ≤ 2 * m + 1 := by
    intro i x x' hx hx' hdet
    let z : Option (Fin m) → X := fun o => o.elim x' (Function.update y i x)
    let Z := Submodule.span K (Set.range (evals a b z))
    have hza : ∀ o, a (z o) ∈ Z := fun o => Submodule.subset_span ⟨.inl o, rfl⟩
    have hzb : ∀ o, b (z o) ∈ Z := fun o => Submodule.subset_span ⟨.inr o, rfl⟩
    have hzx : z (some i) = x := by simp [z]
    have hzj : ∀ j, j ≠ i → z (some j) = y j := fun j hj => by simp [z, hj]
    have hax : a x ∈ Z := hzx ▸ hza (some i)
    have hbx : b x ∈ Z := hzx ▸ hzb (some i)
    have hax' : a x' ∈ Z := hza none
    have hbx' : b x' ∈ Z := hzb none
    have hcomp : ∀ w, a w ∈ Z → b w ∈ Z → p w i • a (y i) + q w i • b (y i) ∈ Z := by
      intro w hwa hwb
      have h := hrel w
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sub_eq_iff_eq_add] at h
      rw [← h]
      refine Z.sub_mem (Z.add_mem (Z.smul_mem _ hwa) (Z.smul_mem _ hwb)) (Z.sum_mem fun j hj => ?_)
      have hj := Finset.ne_of_mem_erase hj
      exact Z.add_mem (Z.smul_mem _ (hzj j hj ▸ hza (some j))) (Z.smul_mem _ (hzj j hj ▸ hzb (some j)))
    have e1 := hcomp x hax hbx
    have e2 := hcomp x' hax' hbx'
    have hai : a (y i) ∈ Z := by
      have : (p x i * q x' i - q x i * p x' i) • a (y i) ∈ Z := by
        have := Z.sub_mem (Z.smul_mem (q x' i) e1) (Z.smul_mem (q x i) e2)
        convert this using 1
        module
      exact (Z.smul_mem_iff hdet).1 this
    have hbi : b (y i) ∈ Z := by
      have : (p x i * q x' i - q x i * p x' i) • b (y i) ∈ Z := by
        have := Z.sub_mem (Z.smul_mem (p x i) e2) (Z.smul_mem (p x' i) e1)
        convert this using 1
        module
      exact (Z.smul_mem_iff hdet).1 this
    have hDZ : D ≤ Z := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j | j, rfl⟩
      · by_cases hj : j = i
        · subst hj; exact hai
        · change a (y j) ∈ Z
          rw [← hzj j hj]; exact hza _
      · by_cases hj : j = i
        · subst hj; exact hbi
        · change b (y j) ∈ Z
          rw [← hzj j hj]; exact hzb _
    have hZ : Module.finrank K Z ≤ 2 * m + 1 := hfin z
    have heq : ∀ w, a w ∈ Z → b w ∈ Z → (a w ∉ D ∨ b w ∉ D) → Dx w = Z := by
      intro w hwa hwb hw
      have hle : Dx w ≤ Z := sup_le hDZ (Submodule.span_le.2 (by
        rintro _ (rfl | rfl)
        · exact hwa
        · exact hwb))
      have hlt : D < Dx w := lt_of_le_of_ne (hDle w) fun h => by
        rcases hw with hw | hw
        · exact hw (h ▸ ha w)
        · exact hw (h ▸ hb w)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      exact Submodule.eq_of_le_of_finrank_le hle (by omega)
    have h5 := heq x hax hbx hx
    exact ⟨h5.trans (heq x' hax' hbx' hx').symm, h5 ▸ hZ⟩
  have hann : ∀ S : Submodule K (Module.Dual K E), Module.finrank K S ≤ 2 * m + 1 →
      ∃ c, c ≠ 0 ∧ ∀ φ ∈ S, φ c = 0 := by
    intro S hS
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq S
    have hne : S.dualCoannihilator ≠ ⊥ := by
      intro h0
      rw [h0, finrank_bot] at h
      omega
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨c, hc0, (Submodule.mem_dualCoannihilator c).1 hc⟩
  -- the component at `y i` is not zero for almost all points
  have hnz : ∀ i, ∀ᶠ x in l, p x i ≠ 0 ∨ q x i ≠ 0 := by
    intro i
    obtain ⟨c, hc⟩ := exists_forall_apply_eq hy (Pi.single (.inl i) 1)
    obtain ⟨d, hd⟩ := exists_forall_apply_eq hy (Pi.single (.inr i) 1)
    have hca : ∀ j, a (y j) c = if j = i then 1 else 0 := fun j => by
      have := hc (.inl j); simpa [evals, Pi.single_apply] using this
    have hcb : ∀ j, b (y j) c = 0 := fun j => by
      have := hc (.inr j); simpa [evals, Pi.single_apply] using this
    have hda : ∀ j, a (y j) d = 0 := fun j => by
      have := hd (.inl j); simpa [evals, Pi.single_apply] using this
    have hdb : ∀ j, b (y j) d = if j = i then 1 else 0 := fun j => by
      have := hd (.inr j); simpa [evals, Pi.single_apply] using this
    refine (h2 c d (y i) (by simp [hca, hcb, hda, hdb])).mono fun x hx => ?_
    by_contra hcon
    push Not at hcon
    have ec := LinearMap.congr_fun (hrel x) c
    have ed := LinearMap.congr_fun (hrel x) d
    simp [LinearMap.sum_apply, hca, hcb, hcon.1] at ec
    simp [LinearMap.sum_apply, hda, hdb, hcon.2] at ed
    rcases hne x with h | h
    · apply hx
      apply mul_left_cancel₀ h
      linear_combination b x d * ec - b x c * ed
    · apply hx
      apply mul_left_cancel₀ h
      linear_combination a x c * ed - a x d * ec
  -- the direction of the component does not depend on the point
  have hpar : ∀ i x x', a x ∉ D ∨ b x ∉ D → a x' ∉ D ∨ b x' ∉ D → p x i * q x' i - q x i * p x' i = 0 := by
    intro i x x' hx hx'
    by_contra hdet
    obtain ⟨hDD, hrk⟩ := key i x x' hx hx' hdet
    obtain ⟨c, hc0, hc⟩ := hann _ hrk
    obtain ⟨w, hw1, hw2⟩ := ((h1 c hc0).and (hnz i)).exists
    have hwD : a w ∉ Dx x := fun h => hw1 (hc _ h)
    have hw : a w ∉ D ∨ b w ∉ D := .inl fun h => hwD (hDle x h)
    have f1 : p x i * q w i - q x i * p w i = 0 := by
      by_contra h
      exact hwD ((key i x w hx hw h).1 ▸ ha w)
    have f2 : p x' i * q w i - q x' i * p w i = 0 := by
      by_contra h
      exact hwD (hDD ▸ (key i x' w hx' hw h).1 ▸ ha w)
    rcases hw2 with h | h
    · apply hdet
      apply mul_left_cancel₀ h
      linear_combination p x' i * f1 - p x i * f2
    · apply hdet
      apply mul_left_cancel₀ h
      linear_combination q x' i * f1 - q x i * f2
  -- the subspace
  have hdir : ∀ i, ∃ P Q : K, ∀ x, a x ∉ D ∨ b x ∉ D → ∃ s, p x i = s * P ∧ q x i = s * Q := by
    intro i
    by_cases hex : ∃ x, (a x ∉ D ∨ b x ∉ D) ∧ (p x i ≠ 0 ∨ q x i ≠ 0)
    · obtain ⟨x0, hx0, h0⟩ := hex
      refine ⟨p x0 i, q x0 i, fun x hx => ?_⟩
      have h := hpar i x x0 hx hx0
      rcases h0 with h0 | h0
      · refine ⟨p x i / p x0 i, by field_simp, ?_⟩
        field_simp
        linear_combination -h
      · refine ⟨q x i / q x0 i, ?_, by field_simp⟩
        field_simp
        linear_combination h
    · push Not at hex
      exact ⟨0, 0, fun x hx => ⟨0, by simp [hex x hx], by simp [hex x hx]⟩⟩
  choose P Q hPQ using hdir
  let N : Submodule K (Module.Dual K E) := Submodule.span K (Set.range fun i => P i • a (y i) + Q i • b (y i))
  have hN : Module.finrank K N ≤ m := by
    simpa [Set.finrank] using finrank_range_le_card (R := K) fun i => P i • a (y i) + Q i • b (y i)
  refine ⟨N.dualCoannihilator, ?_, fun c hc d hd => ?_⟩
  · have := Subspace.finrank_add_finrank_dualCoannihilator_eq N
    omega
  · obtain ⟨u, hu0, hu⟩ := hann D (by omega)
    refine (h1 u hu0).mono fun x hx => ?_
    have hxD : a x ∉ D ∨ b x ∉ D := .inl fun h => hx (hu _ h)
    have hzero : ∀ e ∈ N.dualCoannihilator, α x * a x e + β x * b x e = 0 := by
      intro e he
      have h := LinearMap.congr_fun (hrel x) e
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul] at h
      rw [h]
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨s, hs1, hs2⟩ := hPQ i x hxD
      have h4 := (Submodule.mem_dualCoannihilator e).1 he _ (Submodule.subset_span ⟨i, rfl⟩)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h4
      rw [hs1, hs2]
      linear_combination s * h4
    have ec := hzero c hc
    have ed := hzero d hd
    rcases hne x with h | h
    · apply mul_left_cancel₀ h
      linear_combination b x d * ec - b x c * ed
    · apply mul_left_cancel₀ h
      linear_combination a x c * ed - a x d * ec

end Lines

section Laurent

open LaurentPolynomial

variable {K : Type*} [Field K]

/-- `f` and `g` have the same quotient `f* / f`, where `f*(x) = f(x⁻¹)`. -/
def Rel (f g : K[T;T⁻¹]) : Prop := f * invert g = invert f * g

theorem Rel.symm {f g : K[T;T⁻¹]} (h : Rel f g) : Rel g f := by
  unfold Rel at *
  rw [mul_comm g, mul_comm (invert g), h]

theorem Rel.trans {f g h : K[T;T⁻¹]} (hg : g ≠ 0) (h1 : Rel f g) (h2 : Rel g h) : Rel f h := by
  unfold Rel at *
  have hg' : invert g ≠ 0 := by simpa using hg
  apply mul_left_cancel₀ hg'
  linear_combination invert h * h1 + invert f * h2

theorem Rel.smul {f g : K[T;T⁻¹]} {s : K} (hs : s ≠ 0) (h : Rel (s • f) g) : Rel f g := by
  unfold Rel at *
  rw [map_smul, smul_mul_assoc, smul_mul_assoc] at h
  have := congrArg (s⁻¹ • ·) h
  simpa [smul_smul, inv_mul_cancel₀ hs] using this

/-- If one nonzero element is antisymmetric, all the elements related to it are. -/
theorem Rel.anti {w f : K[T;T⁻¹]} (hw : w ≠ 0) (ha : invert w = -w) (h : Rel w f) : invert f = -f := by
  unfold Rel at h
  apply mul_left_cancel₀ hw
  rw [h, ha]; ring

/-- The leading coefficient of a product. -/
theorem coeff_mul_top {f g : K[T;T⁻¹]} {a b n : ℤ} (hf : ∀ k, f.coeff k ≠ 0 → k ≤ a)
    (hg : ∀ k, g.coeff k ≠ 0 → k ≤ b) (hn : a + b ≤ n) :
    (f * g).coeff n = if n = a + b then f.coeff a * g.coeff b else 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  split_ifs with h
  · rw [Finset.sum_eq_single a, Finsupp.sum, Finset.sum_eq_single b]
    · simp [h]
    · intro k hk hkb
      have := hg k (Finsupp.mem_support_iff.1 hk)
      rw [ite_eq_right]; omega
    · intro hb; simp [Finsupp.notMem_support_iff.1 hb]
    · intro k hk hka
      have := hf k (Finsupp.mem_support_iff.1 hk)
      refine Finset.sum_eq_zero fun j hj => ?_
      have := hg j (Finsupp.mem_support_iff.1 hj)
      exact ite_eq_right (by omega)
    · intro ha; simp [Finsupp.notMem_support_iff.1 ha, Finsupp.sum]
  · refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j hj => ?_
    have := hf k (Finsupp.mem_support_iff.1 hk)
    have := hg j (Finsupp.mem_support_iff.1 hj)
    exact ite_eq_right (by omega)

/-- Two related elements have the same sum of extreme exponents, and the same quotient of extreme coefficients. -/
theorem Rel.ends {f g : K[T;T⁻¹]} (h : Rel f g) {a b a' b' : ℤ} (ha : ∀ k, f.coeff k ≠ 0 → k ≤ a ∧ b ≤ k)
    (ha' : ∀ k, g.coeff k ≠ 0 → k ≤ a' ∧ b' ≤ k) (h1 : f.coeff a ≠ 0) (h2 : f.coeff b ≠ 0) (h3 : g.coeff a' ≠ 0)
    (h4 : g.coeff b' ≠ 0) : a + b = a' + b' ∧ f.coeff a * g.coeff b' = f.coeff b * g.coeff a' := by
  have L := fun n (hn : a + -b' ≤ n) => coeff_mul_top (f := f) (g := invert g) (fun k hk => (ha k hk).1)
    (fun k hk => by rw [invert_apply] at hk; have := (ha' _ hk).2; omega) hn
  have R := fun n (hn : -b + a' ≤ n) => coeff_mul_top (f := invert f) (g := g)
    (fun k hk => by rw [invert_apply] at hk; have := (ha _ hk).2; omega) (fun k hk => (ha' k hk).1) hn
  simp only [invert_apply, neg_neg] at L R
  unfold Rel at h
  rcases lt_trichotomy (a + -b') (-b + a') with hlt | heq | hgt
  · have e1 := L _ hlt.le
    have e2 := R _ le_rfl
    rw [ite_eq_right hlt.ne', h, e2, ite_eq_left rfl] at e1
    exact absurd e1 (mul_ne_zero h2 h3)
  · refine ⟨by omega, ?_⟩
    have e1 := L _ le_rfl
    have e2 := R _ heq.ge
    rw [h, e2, ite_eq_left heq, ite_eq_left rfl] at e1
    exact e1.symm
  · have e1 := L _ le_rfl
    have e2 := R _ hgt.le
    rw [h, e2, ite_eq_right hgt.ne', ite_eq_left rfl] at e1
    exact absurd e1.symm (mul_ne_zero h1 h4)

/-- The projection onto the exponents congruent to `j` modulo `m`. -/
noncomputable def proj (m j : ℤ) : K[T;T⁻¹] →ₗ[K] K[T;T⁻¹] where
  toFun f := .ofCoeff (f.coeff.filter fun n => m ∣ n - j)
  map_add' f g := by
    ext n; simp [AddMonoidAlgebra.coeff_add, Finsupp.filter_add]
  map_smul' s f := by
    ext n; simp [Finsupp.filter_smul]

theorem coeff_proj (m j n : ℤ) (f : K[T;T⁻¹]) :
    (proj m j f).coeff n = if m ∣ n - j then f.coeff n else 0 := by
  classical
  exact Finsupp.filter_apply _ _ _

theorem proj_T (m j n : ℤ) : proj m j (T n : K[T;T⁻¹]) = if m ∣ n - j then T n else 0 := by
  ext k
  rw [coeff_proj]
  by_cases hk : n = k
  · subst hk; split_ifs <;> simp
  · split_ifs <;> simp [hk]

theorem proj_congr {m j j' : ℤ} (h : m ∣ j - j') (f : K[T;T⁻¹]) : proj m j f = proj m j' f := by
  ext k
  rw [coeff_proj, coeff_proj]
  have : m ∣ k - j ↔ m ∣ k - j' := by
    have e : k - j' = (k - j) + (j - j') := by ring
    rw [e, dvd_add_left h]
  simp [this]

theorem proj_invert (m j : ℤ) (f : K[T;T⁻¹]) : proj m j (invert f) = invert (proj m (-j) f) := by
  ext k
  rw [coeff_proj, invert_apply, invert_apply, coeff_proj]
  have : m ∣ k - j ↔ m ∣ -k - -j := by
    have e : -k - -j = -(k - j) := by ring
    rw [e, dvd_neg]
  simp [this]

theorem proj_one (j : ℤ) (f : K[T;T⁻¹]) : proj 1 j f = f := by
  ext k; rw [coeff_proj, ite_eq_left (one_dvd _)]

/-- Being supported on one residue class. -/
def Cls (m c : ℤ) (f : K[T;T⁻¹]) : Prop := proj m c f = f

theorem Cls.proj_mul {m c : ℤ} {w : K[T;T⁻¹]} (hw : Cls m c w) (i : ℤ) (h : K[T;T⁻¹]) :
    proj m (i + c) (h * w) = proj m i h * w := by
  have key : ∀ h w : K[T;T⁻¹], proj m (i + c) (h * proj m c w) = proj m i h * proj m c w := by
    intro h w
    induction h using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]
    | C_mul_T n a =>
      induction w using LaurentPolynomial.induction_on' with
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]
      | C_mul_T k b =>
        simp only [← smul_eq_C_mul, map_smul, proj_T, smul_mul_assoc]
        by_cases hk : m ∣ k - c
        · have : m ∣ n + k - (i + c) ↔ m ∣ n - i := by
            have e : n + k - (i + c) = (n - i) + (k - c) := by ring
            rw [e, dvd_add_left hk]
          by_cases hi : m ∣ n - i
          · simp only [hk, hi, ite_true, mul_smul_comm, map_smul, ← T_add, proj_T, this]
          · simp only [hk, hi, ite_true, ite_false, mul_smul_comm, map_smul, ← T_add, proj_T, this, zero_mul, smul_zero]
        · simp [hk]
  have := key h w
  rwa [show proj m c w = w from hw] at this

theorem Cls.proj_eq {m c : ℤ} {f : K[T;T⁻¹]} (hf : Cls m c f) (d : ℤ) :
    proj m d f = if m ∣ c - d then f else 0 := by
  ext k
  have h := congrArg (fun g : K[T;T⁻¹] => g.coeff k) hf
  simp only [coeff_proj] at h
  rw [coeff_proj]
  by_cases hk : f.coeff k = 0
  · split_ifs <;> simp [hk]
  · have hk' : m ∣ k - c := by
      by_contra hn; rw [ite_eq_right hn] at h; exact hk h.symm
    have : m ∣ k - d ↔ m ∣ c - d := by
      have e : k - d = (k - c) + (c - d) := by ring
      rw [e, dvd_add_right hk']
    simp only [this]
    split_ifs <;> simp

theorem Cls.mul {m c d : ℤ} {f g : K[T;T⁻¹]} (hf : Cls m c f) (hg : Cls m d g) : Cls m (c + d) (f * g) := by
  unfold Cls
  rw [hg.proj_mul, show proj m c f = f from hf]

theorem Cls.invert {m c : ℤ} {f : K[T;T⁻¹]} (hf : Cls m c f) : Cls m (-c) (invert f) := by
  unfold Cls
  rw [proj_invert, neg_neg, show proj m c f = f from hf]

/-- If a nonzero `w` related to `h` lives on one self-opposite class, every self-opposite projection of `h` is still
related to `w`. -/
theorem Rel.proj {m i j : ℤ} {h w : K[T;T⁻¹]} (hr : Rel h w) (hw : Cls m j w) (hj : m ∣ 2 * j) (hi : m ∣ 2 * i) :
    Rel (proj m i h) w := by
  unfold Rel at *
  have hw' : Cls m j (LaurentPolynomial.invert w) := by
    have := hw.invert
    unfold Cls at *
    rwa [proj_congr (j' := -j) (by rwa [sub_neg_eq_add, ← two_mul])]
  have h1 := hw'.proj_mul i h
  have h2 := hw.proj_mul i (LaurentPolynomial.invert h)
  rw [proj_invert, proj_congr (j := -i) (j' := i) (by
    rw [show -i - i = -(2 * i) by ring, dvd_neg]; exact hi)] at h2
  rw [← h1, ← h2, hr]

/-- The binomial `x^a - x^(a-p)`. -/
noncomputable def bin (a p : ℤ) : K[T;T⁻¹] := T a - T (a - p)

theorem bin_cls {m a p : ℤ} (hp : m ∣ p) : Cls m a (bin a p : K[T;T⁻¹]) := by
  unfold Cls bin
  have : m ∣ a - p - a := by rw [show a - p - a = -p by ring, dvd_neg]; exact hp
  rw [map_sub, proj_T, proj_T, ite_eq_left (by simp), ite_eq_left this]

theorem invert_bin (a p : ℤ) : invert (bin a p : K[T;T⁻¹]) = -bin (p - a) p := by
  unfold bin
  rw [map_sub, invert_T, invert_T, show -(a - p) = p - a by ring, show p - a - p = -a by ring]; ring

theorem bin_coeff (a p k : ℤ) :
    (bin a p : K[T;T⁻¹]).coeff k = (if a = k then 1 else 0) - (if a - p = k then 1 else 0) := by
  simp [bin, AddMonoidAlgebra.coeff_sub]

theorem bin_ne_zero {a p : ℤ} (hp : 0 < p) : (bin a p : K[T;T⁻¹]) ≠ 0 := by
  intro h
  have : (bin a p : K[T;T⁻¹]).coeff a = (0 : K[T;T⁻¹]).coeff a := by rw [h]
  rw [bin_coeff, ite_eq_left rfl, ite_eq_right (by omega)] at this
  simp at this

theorem bin_mul_top {a p b q a' p' b' q' : ℤ} (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p') (hq' : 0 < q')
    (h : (bin a p * bin b q : K[T;T⁻¹]) = bin a' p' * bin b' q') : a + b = a' + b' := by
  have top : ∀ a p : ℤ, 0 < p → ∀ k, (bin a p : K[T;T⁻¹]).coeff k ≠ 0 → k ≤ a := by
    intro a p hp k hk
    by_contra hn
    rw [bin_coeff, ite_eq_right (by omega), ite_eq_right (by omega)] at hk
    simp at hk
  have one : ∀ a p : ℤ, 0 < p → (bin a p : K[T;T⁻¹]).coeff a = 1 := by
    intro a p hp
    rw [bin_coeff, ite_eq_left rfl, ite_eq_right (by omega)]; simp
  have L := fun n (hn : a + b ≤ n) => coeff_mul_top (top a p hp) (top b q hq) hn
  have R := fun n (hn : a' + b' ≤ n) => coeff_mul_top (top a' p' hp') (top b' q' hq') hn
  rw [one a p hp, one b q hq] at L
  rw [one a' p' hp', one b' q' hq'] at R
  rcases lt_trichotomy (a + b) (a' + b') with hlt | heq | hgt
  · have e1 := L _ hlt.le
    have e2 := R _ le_rfl
    rw [ite_eq_right hlt.ne', h, e2, ite_eq_left rfl] at e1
    simp at e1
  · exact heq
  · have e1 := L _ le_rfl
    have e2 := R _ hgt.le
    rw [h, e2, ite_eq_right hgt.ne', ite_eq_left rfl] at e1
    simp at e1

/-- The two norms `P P*` and `Q Q*` are equal only if the two pairs have the same length. -/
theorem norm_eq {A B p l : ℤ} (hp : 0 < p) (hl : 0 < l)
    (h : (bin A p * bin (p - A) p : K[T;T⁻¹]) = bin (l - B) l * bin B l) : p = l := by
  have := bin_mul_top hp hp hl hl h
  omega

/-- **The final computation.** Two elements made of two pairs each, not centred, over classes `±A` and `±B`, related to
each other: the two pairs of the first one have the same length. -/
theorem final_computation {t A B p l m n : ℤ} (hpt : t ∣ p) (hlt : t ∣ l) (hmt : t ∣ m) (hnt : t ∣ n)
    (hp : 0 < p) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) (hpA : p < 2 * A) (hnB : n < 2 * B)
    (h2A : ¬ t ∣ 2 * A) (h2B : ¬ t ∣ 2 * B) (h4A : ¬ t ∣ 4 * A) (hAB : A ≠ B)
    (h : Rel (bin A p + bin (l - A) l : K[T;T⁻¹]) (bin B m + bin (n - B) n)) : p = l := by
  by_contra hne
  unfold Rel at h
  simp only [map_add, invert_bin, sub_sub_cancel] at h
  -- names: P = bin A p, P' = bin (p-A) p = -P*, Q = bin (l-A) l, Q' = bin A l = -Q*
  have cP : Cls t A (bin A p : K[T;T⁻¹]) := bin_cls hpt
  have cQ' : Cls t A (bin A l : K[T;T⁻¹]) := bin_cls hlt
  have cU : Cls t B (bin B m : K[T;T⁻¹]) := bin_cls hmt
  have cV' : Cls t B (bin B n : K[T;T⁻¹]) := bin_cls hnt
  have cneg : ∀ a p : ℤ, t ∣ p → Cls t (-a) (bin (p - a) p : K[T;T⁻¹]) := by
    intro a p hp
    have := bin_cls (K := K) (a := p - a) hp
    unfold Cls at *
    rwa [proj_congr (j' := p - a) (by rw [show -a - (p - a) = -p by ring, dvd_neg]; exact hp)]
  have cP' := cneg A p hpt
  have cQ := cneg A l hlt
  have cU' := cneg B m hmt
  have cV := cneg B n hnt
  have nQ : (bin (l - A) l : K[T;T⁻¹]) ≠ 0 := bin_ne_zero hl
  have nP : (bin A p : K[T;T⁻¹]) ≠ 0 := bin_ne_zero hp
  have nP' : (bin (p - A) p : K[T;T⁻¹]) ≠ 0 := bin_ne_zero hp
  have nV' : (bin B n : K[T;T⁻¹]) ≠ 0 := bin_ne_zero hn
  have hnorm : (bin A p * bin (p - A) p : K[T;T⁻¹]) - bin (l - A) l * bin A l ≠ 0 :=
    fun h0 => hne (norm_eq hp hl (sub_eq_zero.1 h0))
  have H : ∀ d, (if t ∣ (A + -B) - d then (bin A p * bin (m - B) m : K[T;T⁻¹]) else 0) +
      (if t ∣ (A + B) - d then bin A p * bin B n else 0) +
      (if t ∣ (-A + -B) - d then bin (l - A) l * bin (m - B) m else 0) +
      (if t ∣ (-A + B) - d then bin (l - A) l * bin B n else 0) =
      (if t ∣ (-A + B) - d then bin (p - A) p * bin B m else 0) +
      (if t ∣ (-A + -B) - d then bin (p - A) p * bin (n - B) n else 0) +
      (if t ∣ (A + B) - d then bin A l * bin B m else 0) +
      (if t ∣ (A + -B) - d then bin A l * bin (n - B) n else 0) := by
    intro d
    rw [← (cP.mul cU').proj_eq d, ← (cP.mul cV').proj_eq d, ← (cQ.mul cU').proj_eq d, ← (cQ.mul cV').proj_eq d,
      ← (cP'.mul cU).proj_eq d, ← (cP'.mul cV).proj_eq d, ← (cQ'.mul cU).proj_eq d, ← (cQ'.mul cV).proj_eq d,
      ← map_add, ← map_add, ← map_add, ← map_add, ← map_add, ← map_add]
    congr 1
    linear_combination -h
  have n2B : ¬ t ∣ -(2 * B) := by rwa [dvd_neg]
  have n2A : ¬ t ∣ -(2 * A) := by rwa [dvd_neg]
  -- the four residues, with their differences
  have H1 := H (A + B)
  have H2 := H (-A + B)
  have H3 := H (-A + -B)
  have H4 := H (A + -B)
  rw [show A + -B - (A + B) = -(2 * B) by ring, show A + B - (A + B) = 0 by ring,
    show -A + -B - (A + B) = -(2 * (A + B)) by ring, show -A + B - (A + B) = -(2 * A) by ring] at H1
  rw [show A + -B - (-A + B) = -(2 * (B - A)) by ring, show A + B - (-A + B) = 2 * A by ring,
    show -A + -B - (-A + B) = -(2 * B) by ring, show -A + B - (-A + B) = 0 by ring] at H2
  rw [show A + -B - (-A + -B) = 2 * A by ring, show A + B - (-A + -B) = 2 * (A + B) by ring,
    show -A + -B - (-A + -B) = 0 by ring, show -A + B - (-A + -B) = 2 * B by ring] at H3
  rw [show A + -B - (A + -B) = 0 by ring, show A + B - (A + -B) = 2 * B by ring,
    show -A + -B - (A + -B) = -(2 * A) by ring, show -A + B - (A + -B) = 2 * (B - A) by ring] at H4
  simp only [dvd_neg, h2A, h2B, dvd_zero, ite_true, ite_false, add_zero, zero_add] at H1 H2 H3 H4
  by_cases c1 : t ∣ 2 * (B - A)
  · have c2 : ¬ t ∣ 2 * (A + B) := fun c2 => h4A (by
      have := dvd_sub c2 c1
      rwa [show 2 * (A + B) - 2 * (B - A) = 4 * A by ring] at this)
    simp only [c1, c2, ite_true, ite_false, add_zero, zero_add] at H1 H2 H3 H4
    -- H1 : P V' = Q' U,  H3 : Q U' = P' V,  H4 : P U' + Q V' = P' U + Q' V
    have e : (bin A p * bin (m - B) m : K[T;T⁻¹]) - bin (p - A) p * bin B m = 0 := by
      apply mul_left_cancel₀ hnorm
      linear_combination (bin A p * bin (p - A) p) * H4 - (bin (l - A) l * bin (p - A) p) * H1
        - (bin A l * bin A p) * H3
    have t1 := bin_mul_top hp hm hp hm (sub_eq_zero.1 e)
    have e2 : (bin (l - A) l * bin B n : K[T;T⁻¹]) = bin A l * bin (n - B) n := by
      linear_combination H4 - e
    have t2 := bin_mul_top hl hn hl hn e2
    have hm' : m = 2 * (B - A) + p := by omega
    have hn' : n = 2 * (B - A) + l := by omega
    -- (T (-2σ) - 1) (T (-l) - T (-p)) = 0
    have e3 : (T A * T B : K[T;T⁻¹]) * ((T (-(2 * (B - A))) - 1) * (T (-l) - T (-p))) = 0 := by
      have q1 : (T (A - p) : K[T;T⁻¹]) = T A * T (-p) := T_sub _ _
      have q2 : (T (A - l) : K[T;T⁻¹]) = T A * T (-l) := T_sub _ _
      have q3 : (T (B - n) : K[T;T⁻¹]) = T B * (T (-(2 * (B - A))) * T (-l)) := by
        rw [← T_add, ← T_add]; congr 1; omega
      have q4 : (T (B - m) : K[T;T⁻¹]) = T B * (T (-(2 * (B - A))) * T (-p)) := by
        rw [← T_add, ← T_add]; congr 1; omega
      unfold bin at H1
      rw [q1, q2, q3, q4] at H1
      linear_combination -H1
    have hTne : ∀ i j : ℤ, i ≠ j → (T i - T j : K[T;T⁻¹]) ≠ 0 := by
      intro i j hij h0
      have := congrArg (fun g : K[T;T⁻¹] => g.coeff i) h0
      simp [AddMonoidAlgebra.coeff_sub, hij.symm] at this
    refine mul_ne_zero (mul_ne_zero (isUnit_T A).ne_zero (isUnit_T B).ne_zero) (mul_ne_zero ?_ ?_) e3
    · rw [← T_zero]; exact hTne _ _ (by omega)
    · exact hTne _ _ (by omega)
  · by_cases c2 : t ∣ 2 * (A + B)
    · simp only [c1, c2, ite_true, ite_false, add_zero, zero_add] at H1 H2 H3 H4
      -- H2 : Q V' = P' U,  H4 : P U' = Q' V,  H1 : P V' + Q U' = P' V + Q' U
      have e : (bin A p * bin B n : K[T;T⁻¹]) - bin (p - A) p * bin (n - B) n = 0 := by
        apply mul_left_cancel₀ hnorm
        linear_combination (bin A p * bin (p - A) p) * H1 - (bin (l - A) l * bin (p - A) p) * H4
          - (bin A l * bin A p) * H2
      have t1 := bin_mul_top hp hn hp hn (sub_eq_zero.1 e)
      omega
    · simp only [c1, c2, ite_false, add_zero, zero_add] at H1 H2 H3 H4
      -- H1 : P V' = Q' U,  H2 : Q V' = P' U
      refine mul_ne_zero hnorm nV' ?_
      linear_combination bin (p - A) p * H1 - bin A l * H2

end Laurent

section Pairs

open LaurentPolynomial

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {H L : ι → ℤ} {t : ℤ}

/-- The combination `∑ c i (x^(H i) - x^(L i))`. -/
noncomputable def poly (H L : ι → ℤ) : (ι → K) →ₗ[K] K[T;T⁻¹] :=
  Fintype.linearCombination K fun i => bin (H i) (H i - L i)

omit [DecidableEq ι] in
theorem poly_apply (c : ι → K) : poly H L c = ∑ i, c i • bin (H i) (H i - L i) :=
  Fintype.linearCombination_apply ..

omit [DecidableEq ι] in
theorem coeff_poly (c : ι → K) (n : ℤ) :
    (poly H L c).coeff n = (∑ i, if H i = n then c i else 0) - ∑ i, if L i = n then c i else 0 := by
  rw [poly_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, bin_coeff, sub_sub_cancel, smul_eq_mul]
  split_ifs <;> simp

theorem sum_single {G : ι → ℤ} (hG : Function.Injective G) (c : ι → K) (i : ι) :
    (∑ j, if G j = G i then c j else 0) = c i := by
  simp [hG.eq_iff]

omit [DecidableEq ι] in
theorem sum_none {G : ι → ℤ} {c : ι → K} {n : ℤ} (h : ∀ j, G j = n → c j = 0) :
    (∑ j, if G j = n then c j else 0) = 0 :=
  Finset.sum_eq_zero fun j _ => by split_ifs with hj; exacts [h j hj, rfl]

/-- Adjacent pairs in chains of step `t`: what the proof uses about them. -/
structure Chain (t : ℤ) (H L : ι → ℤ) : Prop where
  lt : ∀ i, L i < H i
  dvd : ∀ i, t ∣ H i - L i
  injH : Function.Injective H
  injL : Function.Injective L
  gapH : ∀ i j, t ∣ H j - H i → ¬ (L i < H j ∧ H j < H i)
  gapL : ∀ i j, t ∣ H j - H i → ¬ (L i < L j ∧ L j < H i)

/-- `i` has the largest `H` and `k` the least `L` among the pairs used by `c`. -/
def Ends (H L : ι → ℤ) (c : ι → K) (i k : ι) : Prop :=
  c i ≠ 0 ∧ c k ≠ 0 ∧ ∀ l, c l ≠ 0 → H l ≤ H i ∧ L k ≤ L l

omit [DecidableEq ι] in
theorem exists_ends (H L : ι → ℤ) {c : ι → K} (hc : c ≠ 0) : ∃ i k, Ends H L c i k := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  have hne : (univ.filter fun l => c l ≠ 0).Nonempty := ⟨j, by simpa using hj⟩
  obtain ⟨i, hi, hi'⟩ := Finset.exists_max_image _ H hne
  obtain ⟨k, hk, hk'⟩ := Finset.exists_min_image _ L hne
  simp only [mem_filter, mem_univ, true_and] at hi hi' hk hk'
  exact ⟨i, k, hi, hk, fun l hl => ⟨hi' l hl, hk' l hl⟩⟩

theorem Ends.coeff_top (hC : Chain t H L) {c : ι → K} {i k : ι} (h : Ends H L c i k) :
    (poly H L c).coeff (H i) = c i := by
  rw [coeff_poly, sum_single hC.injH, sum_none, sub_zero]
  intro j hj
  by_contra hne
  have := (h.2.2 j hne).1
  have := hC.lt j
  omega

theorem Ends.coeff_bot (hC : Chain t H L) {c : ι → K} {i k : ι} (h : Ends H L c i k) :
    (poly H L c).coeff (L k) = -c k := by
  rw [coeff_poly, sum_single hC.injL, sum_none, zero_sub]
  intro j hj
  by_contra hne
  have := (h.2.2 j hne).2
  have := hC.lt j
  omega

omit [DecidableEq ι] in
theorem Ends.supp (hC : Chain t H L) {c : ι → K} {i k : ι} (h : Ends H L c i k) (n : ℤ)
    (hn : (poly H L c).coeff n ≠ 0) : n ≤ H i ∧ L k ≤ n := by
  by_contra hcon
  apply hn
  rw [coeff_poly, sum_none, sum_none, sub_zero]
  all_goals
    intro j hj
    by_contra hne
    have := h.2.2 j hne
    have := hC.lt j
    omega

theorem poly_ne_zero (hC : Chain t H L) {c : ι → K} (hc : c ≠ 0) : poly H L c ≠ 0 := by
  obtain ⟨i, k, h⟩ := exists_ends H L hc
  intro h0
  have := h.coeff_top hC
  rw [h0] at this
  exact h.1 (by simpa using this.symm)

theorem ends_rel (hC : Chain t H L) {c d : ι → K} (hr : Rel (poly H L c) (poly H L d)) {i k i' k' : ι}
    (h : Ends H L c i k) (h' : Ends H L d i' k') : H i + L k = H i' + L k' ∧ c i * d k' = c k * d i' := by
  have e := hr.ends (h.supp hC) (h'.supp hC) (by rw [h.coeff_top hC]; exact h.1)
    (by rw [h.coeff_bot hC]; exact neg_ne_zero.2 h.2.1) (by rw [h'.coeff_top hC]; exact h'.1)
    (by rw [h'.coeff_bot hC]; exact neg_ne_zero.2 h'.2.1)
  rw [h.coeff_top hC, h.coeff_bot hC, h'.coeff_top hC, h'.coeff_bot hC] at e
  exact ⟨e.1, by linear_combination -e.2⟩

omit [DecidableEq ι] in
/-- The leading positions of the elements of a subspace are at least as many as its dimension. -/
theorem finrank_le_card_lead (φ : ι → ℤ) (W : Submodule K (ι → K))
    [DecidablePred fun i => ∃ c ∈ W, c i ≠ 0 ∧ ∀ j, c j ≠ 0 → φ j ≤ φ i] :
    Module.finrank K W ≤ (univ.filter fun i => ∃ c ∈ W, c i ≠ 0 ∧ ∀ j, c j ≠ 0 → φ j ≤ φ i).card := by
  classical
  set S := univ.filter fun i => ∃ c ∈ W, c i ≠ 0 ∧ ∀ j, c j ≠ 0 → φ j ≤ φ i with hS
  let F : W →ₗ[K] (S → K) := (LinearMap.funLeft K K (Subtype.val : S → ι)).comp W.subtype
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, hc⟩ h0
    by_contra hne
    have hne' : c ≠ 0 := fun h => hne (Subtype.ext h)
    obtain ⟨i, _, h⟩ := exists_ends φ φ hne'
    have hi : i ∈ S := by
      rw [hS, mem_filter]
      exact ⟨mem_univ _, c, hc, h.1, fun j hj => (h.2.2 j hj).1⟩
    exact h.1 (congrFun h0 ⟨i, hi⟩)
  simpa using LinearMap.finrank_le_finrank_of_injective hF

omit [Fintype ι] [DecidableEq ι] in
theorem Chain.eq_of_sum (hC : Chain t H L) {i j : ι} (h : t ∣ H j - H i) (hs : H i + L i = H j + L j) : i = j := by
  have h' : t ∣ H i - H j := by rw [← neg_sub, dvd_neg]; exact h
  have h1 := hC.gapH i j h
  have h2 := hC.gapH j i h'
  have := hC.lt i
  have := hC.lt j
  apply hC.injH
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- Two pairs with the same sum whose lengths are `t u`, `t v` with `u ≡ v` modulo `2` are the same pair. -/
theorem Chain.eq_of_parity (hC : Chain t H L) {i j : ι} (hs : H i + L i = H j + L j) {u v : ℤ}
    (hu : H i - L i = t * u) (hv : H j - L j = t * v) (h : (2 : ℤ) ∣ v - u) : i = j := by
  obtain ⟨w, hw⟩ := h
  refine hC.eq_of_sum ⟨w, ?_⟩ hs
  have : 2 * (H j - H i) = 2 * (t * w) := by linear_combination hv - hu + t * hw - hs
  omega

omit [DecidableEq ι] in
/-- At most two pairs have a given sum. -/
theorem Chain.card_sum_le (hC : Chain t H L) (C : ℤ) :
    (univ.filter fun i => H i + L i = C).card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.1 hlt
  simp only [mem_filter, mem_univ, true_and] at hi hj hk
  obtain ⟨u, hu⟩ := hC.dvd i
  obtain ⟨v, hv⟩ := hC.dvd j
  obtain ⟨w, hw⟩ := hC.dvd k
  have a1 : ¬ (2 : ℤ) ∣ v - u := fun h => hij (hC.eq_of_parity (hi.trans hj.symm) hu hv h)
  have a2 : ¬ (2 : ℤ) ∣ w - u := fun h => hik (hC.eq_of_parity (hi.trans hk.symm) hu hw h)
  have a3 : ¬ (2 : ℤ) ∣ w - v := fun h => hjk (hC.eq_of_parity (hj.trans hk.symm) hv hw h)
  omega

/-- **Counting the ends.** -/
theorem exists_centre (hC : Chain t H L) {r : ℕ} (hr : Fintype.card ι = 2 * r) (W : Submodule K (ι → K))
    (hW : r + 1 ≤ Module.finrank K W) (hrel : ∀ c ∈ W, ∀ d ∈ W, Rel (poly H L c) (poly H L d)) :
    ∃ C, (∀ c ∈ W, ∀ i k, Ends H L c i k → H i + L k = C) ∧
      (∀ k, ∃ c ∈ W, c k ≠ 0 ∧ ∀ l, c l ≠ 0 → max (H l) (C - L l) ≤ max (H k) (C - L k)) ∧
      ∃ i j, i ≠ j ∧ H i + L i = C ∧ H j + L j = C := by
  classical
  obtain ⟨c0, hc0, hc0'⟩ : ∃ c ∈ W, c ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
    rw [h, finrank_bot] at hW; omega
  obtain ⟨i0, k0, h0⟩ := exists_ends H L hc0'
  have hcen : ∀ c ∈ W, ∀ i k, Ends H L c i k → H i + L k = H i0 + L k0 := fun c hc i k h =>
    (ends_rel hC (hrel c hc c0 hc0) h h0).1
  generalize H i0 + L k0 = C at hcen
  let Tp := univ.filter fun i => ∃ c ∈ W, c i ≠ 0 ∧ ∀ j, c j ≠ 0 → H j ≤ H i
  let Bt := univ.filter fun i => ∃ c ∈ W, c i ≠ 0 ∧ ∀ j, c j ≠ 0 → -L j ≤ -L i
  have hT : r + 1 ≤ Tp.card := hW.trans (finrank_le_card_lead H W)
  have hB : r + 1 ≤ Bt.card := hW.trans (finrank_le_card_lead (fun i => -L i) W)
  -- what membership gives
  have hTp : ∀ i ∈ Tp, C ≤ H i + L i ∧ ∃ c ∈ W, c i ≠ 0 ∧ ∀ l, c l ≠ 0 → H l ≤ H i ∧ C - H i ≤ L l := by
    intro i hi
    obtain ⟨-, c, hc, hci, hmax⟩ := mem_filter.1 hi
    obtain ⟨i', k', h⟩ := exists_ends H L (c := c) (fun h => hci (by rw [h]; rfl))
    have e := hcen c hc i' k' h
    have := hmax i' h.1
    have := h.2.2 i hci
    refine ⟨by omega, c, hc, hci, fun l hl => ⟨hmax l hl, ?_⟩⟩
    have := h.2.2 l hl
    omega
  have hBt : ∀ i ∈ Bt, H i + L i ≤ C ∧ ∃ c ∈ W, c i ≠ 0 ∧ ∀ l, c l ≠ 0 → H l ≤ C - L i ∧ L i ≤ L l := by
    intro i hi
    obtain ⟨-, c, hc, hci, hmax⟩ := mem_filter.1 hi
    obtain ⟨i', k', h⟩ := exists_ends H L (c := c) (fun h => hci (by rw [h]; rfl))
    have e := hcen c hc i' k' h
    have := hmax k' h.2.1
    have := h.2.2 i hci
    refine ⟨by omega, c, hc, hci, fun l hl => ⟨?_, ?_⟩⟩
    · have := h.2.2 l hl
      omega
    · have := hmax l hl; omega
  have hinter : Tp ∩ Bt ⊆ univ.filter fun i => H i + L i = C := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_inter.1 hi
    have := (hTp i h1).1
    have := (hBt i h2).1
    exact mem_filter.2 ⟨mem_univ _, by omega⟩
  have hle := (Finset.card_le_card hinter).trans (hC.card_sum_le C)
  have hui := Finset.card_union_add_card_inter Tp Bt
  have hun : Tp ∪ Bt = univ := by
    apply Finset.eq_univ_of_card
    have := Finset.card_le_univ (Tp ∪ Bt)
    omega
  refine ⟨C, hcen, fun k => ?_, ?_⟩
  · rcases mem_union.1 (hun ▸ mem_univ k) with hk | hk
    · obtain ⟨-, c, hc, hck, h⟩ := hTp k hk
      exact ⟨c, hc, hck, fun l hl => by have := h l hl; omega⟩
    · obtain ⟨-, c, hc, hck, h⟩ := hBt k hk
      exact ⟨c, hc, hck, fun l hl => by have := h l hl; omega⟩
  · have h2 : 1 < (Tp ∩ Bt).card := by
      have := Finset.card_le_univ (Tp ∪ Bt)
      omega
    obtain ⟨i, j, hi, hj, hij⟩ := Finset.one_lt_card_iff.1 h2
    exact ⟨i, j, hij, (mem_filter.1 (hinter hi)).2, (mem_filter.1 (hinter hj)).2⟩

/-- The situation after moving the centre to `0`. -/
structure Centred (t : ℤ) (H L : ι → ℤ) (W : Submodule K (ι → K)) : Prop where
  chain : Chain t H L
  pos : 0 < t
  even : 2 ∣ t
  rel : ∀ c ∈ W, ∀ d ∈ W, Rel (poly H L c) (poly H L d)
  ends0 : ∀ c ∈ W, ∀ i k, Ends H L c i k → H i + L k = 0
  reach : ∀ k, ∃ c ∈ W, c k ≠ 0 ∧ ∀ l, c l ≠ 0 → max (H l) (-L l) ≤ max (H k) (-L k)
  mid : ∀ n, t ∣ 2 * n → ∃ i, H i + L i = 0 ∧ t ∣ H i - n

variable {W : Submodule K (ι → K)}

/-- The two extreme coefficients are equal. -/
theorem Centred.coeff_eq (hZ : Centred t H L W) {c : ι → K} (hc : c ∈ W) {i k : ι} (h : Ends H L c i k) :
    c i = c k := by
  obtain ⟨i0, hi0, -⟩ := hZ.mid 0 (by simp)
  obtain ⟨d, hd, hd0, hmax⟩ := hZ.reach i0
  have hlt := hZ.chain.lt i0
  have h0 : Ends H L d i0 i0 := ⟨hd0, hd0, fun l hl => by have := hmax l hl; omega⟩
  have := (ends_rel hZ.chain (hZ.rel c hc d hd) h h0).2
  exact mul_right_cancel₀ hd0 this

/-- All the projections on self-opposite classes modulo `m` keep the quotient `f* / f`. -/
def Closed (H L : ι → ℤ) (W : Submodule K (ι → K)) (m : ℤ) : Prop :=
  ∀ j, m ∣ 2 * j → ∀ c ∈ W, ∀ d ∈ W, Rel (proj m j (poly H L c)) (poly H L d)

/-- There is a nonzero antisymmetric element related to `W`. -/
def HasAnti (H L : ι → ℤ) (W : Submodule K (ι → K)) : Prop :=
  ∃ w : K[T;T⁻¹], w ≠ 0 ∧ invert w = -w ∧ ∀ d ∈ W, Rel w (poly H L d)

omit [DecidableEq ι] in
theorem closed_of_cls {m j : ℤ} {w : K[T;T⁻¹]} (hw0 : w ≠ 0) (hw : Cls m j w) (hj : m ∣ 2 * j)
    (hwr : ∀ d ∈ W, Rel w (poly H L d)) : Closed H L W m := fun _ hi c hc d hd =>
  ((hwr c hc).symm.proj hw hj hi).trans hw0 (hwr d hd)

/-- The least radius of a self-opposite class modulo `m`: the projection of its vector has only its own pairs. -/
theorem Centred.least (hZ : Centred t H L W) {m j : ℤ} (hm : m ∣ t) (hj : m ∣ 2 * j) (hcl : Closed H L W m)
    (hex : ∃ l, m ∣ H l - j) :
    ∃ i k, H i + L k = 0 ∧ m ∣ H i - j ∧ (∀ l, m ∣ H l - j → H i ≤ max (H l) (-L l)) ∧ L k ≤ L i ∧ H k ≤ H i ∧
      ((i = k ∧ ∀ d ∈ W, Rel (bin (H i) (H i - L i)) (poly H L d)) ∨
        (i ≠ k ∧ ∀ d ∈ W, Rel (bin (H i) (H i - L i) + bin (H k) (H k - L k)) (poly H L d))) := by
  have hC := hZ.chain
  obtain ⟨l0, hl0⟩ := hex
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image (univ.filter fun l => m ∣ H l - j) (fun l => max (H l) (-L l))
    ⟨l0, by simpa using hl0⟩
  simp only [mem_filter, mem_univ, true_and] at hq hmin
  obtain ⟨c, hc, hcq, hmax⟩ := hZ.reach q
  obtain ⟨i, k, h⟩ := exists_ends H L (c := c) (fun h => hcq (by rw [h]; rfl))
  have h0 := hZ.ends0 c hc i k h
  have hq1 := h.2.2 q hcq
  have hi1 := hmax i h.1
  have hk1 := hmax k h.2.1
  have hki := h.2.2 k h.2.1
  have hik := h.2.2 i h.1
  have hrad : max (H q) (-L q) = H i := by omega
  have hdvd : ∀ l, m ∣ H l - L l := fun l => hm.trans (hC.dvd l)
  -- the classes of `i` and `k`
  have hi : m ∣ H i - j := by
    by_cases hqi : H q = H i
    · rwa [← hqi]
    · have hqk : L q = L k := by omega
      have e : H i - j = -(H q - j) + (H q - L q) - 2 * j := by rw [hqk]; linear_combination h0
      rw [e]
      exact dvd_sub (dvd_add ((dvd_neg).2 hq) (hdvd q)) hj
  have hk : m ∣ H k - j := by
    have e : H k - j = (H k - L k) - (H i - j) - 2 * j := by linear_combination h0
    rw [e]
    exact dvd_sub (dvd_sub (hdvd k) hi) hj
  have hproj : proj m j (poly H L c) = ∑ l, if l = i ∨ l = k then c l • bin (H l) (H l - L l) else 0 := by
    rw [poly_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, (bin_cls (hdvd l)).proj_eq j]
    by_cases hl : l = i ∨ l = k
    · rw [ite_eq_left hl, ite_eq_left]
      rcases hl with rfl | rfl <;> assumption
    · rw [ite_eq_right hl]
      by_cases hcl : c l = 0
      · rw [hcl, zero_smul]
      · rw [ite_eq_right, smul_zero]
        intro hd
        apply hl
        have a1 := hmin l hd
        have a2 := h.2.2 l hcl
        by_cases hli : H l = H i
        · exact .inl (hC.injH hli)
        · exact .inr (hC.injL (by omega))
  have hce := hZ.coeff_eq hc h
  refine ⟨i, k, h0, hi, fun l hl => hrad ▸ hmin l hl, hik.2, hki.1, ?_⟩
  by_cases hik' : i = k
  · refine .inl ⟨hik', fun d hd => ?_⟩
    have := hcl j hj c hc d hd
    subst hik'
    simp only [or_self] at hproj
    rw [hproj, Finset.sum_ite_eq' univ i, ite_eq_left (mem_univ _)] at this
    exact this.smul h.1
  · refine .inr ⟨hik', fun d hd => ?_⟩
    have := hcl j hj c hc d hd
    have e : (∑ l, if l = i ∨ l = k then c l • bin (H l) (H l - L l) else 0 : K[T;T⁻¹]) =
        c i • (bin (H i) (H i - L i) + bin (H k) (H k - L k)) := by
      rw [← Finset.sum_filter, show (univ.filter fun l => l = i ∨ l = k) = {i, k} by ext l; simp,
        Finset.sum_pair hik', ← hce, smul_add]
    rw [hproj, e] at this
    exact this.smul h.1

omit [DecidableEq ι] in
/-- A centred least radius gives an antisymmetric element. -/
theorem hasAnti_of_centred (hC : Chain t H L) {i : ι} (h0 : H i + L i = 0)
    (h : ∀ d ∈ W, Rel (bin (H i) (H i - L i)) (poly H L d)) : HasAnti H L W := by
  have := hC.lt i
  refine ⟨_, bin_ne_zero (by omega), ?_, h⟩
  rw [invert_bin]
  congr 2
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem pair_ne_zero (hC : Chain t H L) {i k : ι} (hik : i ≠ k) (h0 : H i + L k = 0) (hki : H k ≤ H i) :
    (bin (H i) (H i - L i) + bin (H k) (H k - L k) : K[T;T⁻¹]) ≠ 0 := by
  have h1 := hC.lt i
  have h2 := hC.lt k
  have h3 : H k ≠ H i := fun h => hik (hC.injH h).symm
  intro h
  have : (bin (H i) (H i - L i) + bin (H k) (H k - L k) : K[T;T⁻¹]).coeff (H i) = (0 : K[T;T⁻¹]).coeff (H i) := by rw [h]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, bin_coeff, bin_coeff, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at this
  simp at this

/-- One can double the modulus while it divides `t`, unless there is an antisymmetric element. -/
theorem Centred.double (hZ : Centred t H L W) {m : ℤ} (hm : 2 * m ∣ t) (hcl : Closed H L W m) :
    HasAnti H L W ∨ Closed H L W (2 * m) := by
  have hC := hZ.chain
  have hmt : m ∣ t := (dvd_mul_left m 2).trans hm
  obtain ⟨l, -, hl⟩ := hZ.mid 0 (by simp)
  obtain ⟨i, k, h0, hi, -, hLk, hHk, h⟩ := hZ.least hmt (by simp) hcl ⟨l, hmt.trans hl⟩
  rcases h with ⟨rfl, h⟩ | ⟨hik, h⟩
  · exact .inl (hasAnti_of_centred hC h0 h)
  · right
    have h2 : 2 * m ∣ 2 * H i := mul_dvd_mul_left 2 (by simpa using hi)
    refine closed_of_cls (j := H i) (pair_ne_zero hC hik h0 hHk) ?_ h2 h
    have c1 : Cls (2 * m) (H i) (bin (H i) (H i - L i) : K[T;T⁻¹]) := bin_cls (hm.trans (hC.dvd i))
    have c2 : Cls (2 * m) (H k) (bin (H k) (H k - L k) : K[T;T⁻¹]) := bin_cls (hm.trans (hC.dvd k))
    unfold Cls at *
    rw [map_add, c1, proj_congr (j' := H k), c2]
    have e : H i - H k = 2 * H i - (H k - L k) := by linear_combination -h0
    rw [e]
    exact dvd_sub h2 (hm.trans (hC.dvd k))

omit [DecidableEq ι] in
/-- In a self-opposite class modulo `t` the least radius is centred. -/
theorem Centred.not_dvd (hZ : Centred t H L W) {m j : ℤ} (hm : m ∣ t) {i k : ι} (hik : i ≠ k) (h0 : H i + L k = 0)
    (hi : m ∣ H i - j) (hmin : ∀ l, m ∣ H l - j → H i ≤ max (H l) (-L l)) (hHk : H k ≤ H i) : ¬ t ∣ 2 * H i := by
  intro hd
  have hC := hZ.chain
  obtain ⟨a, ha, ha'⟩ := hZ.mid (H i) hd
  have h1 := hmin a (by
    have e : H a - j = (H a - H i) + (H i - j) := by ring
    rw [e]; exact dvd_add (hm.trans ha') hi)
  have h2 := hC.gapH a i (by rw [← neg_sub, dvd_neg]; exact ha')
  have h3 := hC.lt a
  have h4 := hC.lt k
  have hai : a = i := hC.injH (by omega)
  subst hai
  exact hik (hC.injL (by omega))

/-- **Antisymmetry**, first form. -/
theorem Centred.hasAnti (hZ : Centred t H L W) : HasAnti H L W := by
  have hC := hZ.chain
  by_contra hno
  -- the 2-part of t
  obtain ⟨s, T', hT', hts⟩ : ∃ (s : ℕ) (T' : ℤ), ¬ 2 ∣ T' ∧ t = 2 ^ s * T' := by
    have hfin : FiniteMultiplicity (2 : ℤ) t := Int.finiteMultiplicity_iff.2 ⟨by norm_num, hZ.pos.ne'⟩
    obtain ⟨c, hc, hc'⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    exact ⟨_, c, hc', hc⟩
  have hcl : ∀ a : ℕ, a ≤ s → Closed H L W (2 ^ a) := by
    intro a
    induction a with
    | zero =>
      intro _ j _ c hc d hd
      rw [pow_zero, proj_one]; exact hZ.rel c hc d hd
    | succ a ih =>
      intro ha
      have hd : 2 * 2 ^ a ∣ t := by
        rw [← pow_succ', hts]; exact (pow_dvd_pow 2 ha).mul_right _
      rcases hZ.double hd (ih (by omega)) with h | h
      · exact absurd h hno
      · rwa [pow_succ']
  have hs : s ≠ 0 := by
    rintro rfl
    apply hT'
    have := hZ.even
    rwa [hts, pow_zero, one_mul] at this
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
  have hclg := hcl _ le_rfl
  -- g = 2 e
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = 2 ^ s' := ⟨_, rfl⟩
  have hepos : 0 < e := by rw [he]; positivity
  have hg : (2 : ℤ) ^ (s' + 1) = 2 * e := by rw [he, pow_succ']
  rw [Nat.succ_eq_add_one, hg] at hclg hts
  have hgt : 2 * e ∣ t := ⟨T', hts⟩
  have odd4 : ∀ A, 2 * e ∣ 2 * A → t ∣ 4 * A → t ∣ 2 * A := by
    rintro A ⟨x, hx⟩ ⟨y, hy⟩
    have e1 : 2 * x = T' * y := by
      have : (2 * e) * (2 * x) = (2 * e) * (T' * y) := by
        linear_combination -2 * hx + hy + y * hts
      exact mul_left_cancel₀ (by omega) this
    obtain ⟨y', rfl⟩ : 2 ∣ y := by
      rcases Int.prime_two.dvd_or_dvd (Dvd.intro _ e1) with h | h
      · exact absurd h hT'
      · exact h
    refine ⟨y', ?_⟩
    have : x = T' * y' := by
      have : 2 * x = 2 * (T' * y') := by linear_combination e1
      omega
    rw [hx, this, hts]; ring
  -- the class 0
  obtain ⟨l, -, hl⟩ := hZ.mid 0 (by simp)
  obtain ⟨i, k, h0, hi, hmin, hLk, hHk, h⟩ := hZ.least hgt (by simp) hclg ⟨l, hgt.trans hl⟩
  -- the class e
  obtain ⟨T1, hT1⟩ : ∃ T1, T' = 2 * T1 + 1 := ⟨T' / 2, by omega⟩
  obtain ⟨l', -, hl'⟩ := hZ.mid (e * T') ⟨1, by rw [hts]; ring⟩
  have hl'' : 2 * e ∣ H l' - e := by
    have e1 : H l' - e = (H l' - e * T') + 2 * e * T1 := by rw [hT1]; ring
    rw [e1]; exact dvd_add (hgt.trans hl') (dvd_mul_right _ _)
  obtain ⟨i', k', h0', hi', hmin', hLk', hHk', h'⟩ := hZ.least hgt dvd_rfl hclg ⟨l', hl''⟩
  rcases h with ⟨rfl, h⟩ | ⟨hik, h⟩
  · exact hno (hasAnti_of_centred hC h0 h)
  rcases h' with ⟨rfl, h'⟩ | ⟨hik', h'⟩
  · exact hno (hasAnti_of_centred hC h0' h')
  have n1 := hZ.not_dvd hgt hik h0 hi hmin hHk
  have n2 := hZ.not_dvd hgt hik' h0' hi' hmin' hHk'
  have n3 : ¬ t ∣ 4 * H i := fun h4 => n1 (odd4 _ ((by simpa using hi : 2 * e ∣ H i).mul_left 2) h4)
  have hAB : H i ≠ H i' := by
    intro hAB
    have h5 : 2 * e ∣ e := by
      have h6 := dvd_sub hi hi'
      rwa [show H i - 0 - (H i' - e) = e by rw [hAB]; ring] at h6
    have := Int.le_of_dvd hepos h5
    omega
  have p1 := hC.lt i
  have p2 := hC.lt k
  have p3 := hC.lt i'
  have p4 := hC.lt k'
  have p5 : L i ≠ L k := fun h => hik (hC.injL h)
  have p6 : H k' ≠ H i' := fun h => hik' (hC.injH h).symm
  obtain ⟨c, hc, hc0, -⟩ := hZ.reach i
  have hpc : poly H L c ≠ 0 := poly_ne_zero hC (fun h => hc0 (by rw [h]; rfl))
  have hR := (h c hc).trans hpc (h' c hc).symm
  have e1 : H k = (H k - L k) - H i := by omega
  have e2 : H k' = (H k' - L k') - H i' := by omega
  have hR' : Rel (bin (H i) (H i - L i) + bin ((H k - L k) - H i) (H k - L k) : K[T;T⁻¹])
      (bin (H i') (H i' - L i') + bin ((H k' - L k') - H i') (H k' - L k')) := by
    rw [← e1, ← e2]; exact hR
  have hpl := final_computation (hC.dvd i) (hC.dvd k) (hC.dvd i') (hC.dvd k') (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) n1 n2 n3 hAB hR'
  refine hno ⟨_, pair_ne_zero hC hik h0 hHk, ?_, h⟩
  rw [map_add, invert_bin, invert_bin, show H i - L i - H i = H k by omega, show H k - L k - H k = H i by omega,
    ← hpl]
  ring

/-- **Antisymmetry.** Every element of `W` changes sign under `x ↦ x⁻¹`. -/
theorem Centred.anti (hZ : Centred t H L W) {c : ι → K} (hc : c ∈ W) (n : ℤ) :
    (poly H L c).coeff (-n) = -(poly H L c).coeff n := by
  obtain ⟨w, hw0, hw, h⟩ := hZ.hasAnti
  have := congrArg (fun g : K[T;T⁻¹] => g.coeff n) ((h c hc).anti hw0 hw)
  simpa [AddMonoidAlgebra.coeff_neg] using this

/-- **The set of all the ends is symmetric.** -/
theorem Centred.symm (hZ : Centred t H L W) {n : ℤ} (hn : n ∈ Set.range H ∪ Set.range L) :
    -n ∈ Set.range H ∪ Set.range L := by
  have hC := hZ.chain
  by_contra hcon
  simp only [Set.mem_union, Set.mem_range, not_or, not_exists] at hcon hn
  have hz : ∀ c ∈ W, (poly H L c).coeff n = 0 := by
    intro c hc
    have h1 := hZ.anti hc n
    rw [coeff_poly, sum_none fun j hj => absurd hj (hcon.1 j), sum_none fun j hj => absurd hj (hcon.2 j)] at h1
    simpa using h1.symm
  by_cases hH : ∃ i, H i = n
  · obtain ⟨i, rfl⟩ := hH
    by_cases hL : ∃ j, L j = H i
    · obtain ⟨j, hj⟩ := hL
      have heq : ∀ c ∈ W, c i = c j := by
        intro c hc
        have := hz c hc
        rw [coeff_poly, sum_single hC.injH, ← hj, sum_single hC.injL] at this
        exact sub_eq_zero.1 this
      obtain ⟨c, hc, hci, hmi⟩ := hZ.reach i
      obtain ⟨d, hd, hdj, hmj⟩ := hZ.reach j
      have a1 := hmi j (heq c hc ▸ hci)
      have a2 := hmj i ((heq d hd).symm ▸ hdj)
      have a3 := hC.lt i
      have a4 := hC.lt j
      have a5 : H j = -L i := by omega
      -- the three consecutive elements `L i < H i < H j` of one class, with `L i = - H j`
      have d1 : t ∣ H j - H i := hj ▸ hC.dvd j
      obtain ⟨a, ha, ha'⟩ := hZ.mid (H j) (by
        have e : 2 * H j = (H j - L j) + (H i - L i) := by rw [hj]; linear_combination a5
        rw [e]; exact dvd_add (hC.dvd j) (hC.dvd i))
      have d2 : t ∣ H i - H a := by
        have e : H i - H a = -(H a - H j) - (H j - H i) := by ring
        rw [e]; exact dvd_sub ((dvd_neg).2 ha') d1
      have b0 := hC.lt a
      have b1 := hC.gapH a i d2
      have b2 := hC.gapL a i d2
      have b3 := hC.gapH i a (by rw [← neg_sub, dvd_neg]; exact d2)
      have b4 := hC.gapL i a (by rw [← neg_sub, dvd_neg]; exact d2)
      have b5 := hC.gapH j a ha'
      have b6 := hC.gapL j a ha'
      have c1 := hcon.1 a
      have c2 := hcon.2 a
      omega
    · push Not at hL
      obtain ⟨c, hc, hci, -⟩ := hZ.reach i
      have := hz c hc
      rw [coeff_poly, sum_single hC.injH, sum_none fun j hj => absurd hj (hL j), sub_zero] at this
      exact hci this
  · push Not at hH
    obtain ⟨i, rfl⟩ := hn.resolve_left (by push Not; exact hH)
    obtain ⟨c, hc, hci, -⟩ := hZ.reach i
    have := hz c hc
    rw [coeff_poly, sum_single hC.injL, sum_none fun j hj => absurd hj (hH j), zero_sub, neg_eq_zero] at this
    exact hci this

omit [DecidableEq ι] in
theorem poly_shift (s : ℤ) (c : ι → K) :
    poly (fun i => H i - s) (fun i => L i - s) c = T (-s) * poly H L c := by
  rw [poly_apply, poly_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm]
  congr 1
  unfold bin
  rw [mul_sub, ← T_add, ← T_add]
  congr 2 <;> ring

/-- **The converse, for pairs.** -/
theorem exists_reflection (hC : Chain t H L) (ht : 0 < t) {r : ℕ} (hr : Fintype.card ι = 2 * r)
    (W : Submodule K (ι → K)) (hW : r + 1 ≤ Module.finrank K W)
    (hrel : ∀ c ∈ W, ∀ d ∈ W, Rel (poly H L c) (poly H L d)) :
    ∃ C, (∀ n ∈ Set.range H ∪ Set.range L, C - n ∈ Set.range H ∪ Set.range L) ∧ ∃ i, H i + L i = C := by
  obtain ⟨C, hends, hreach, i, j, hij, hi, hj⟩ := exists_centre hC hr W hW hrel
  refine ⟨C, ?_, i, hi⟩
  obtain ⟨u, hu⟩ := hC.dvd i
  obtain ⟨v, hv⟩ := hC.dvd j
  have huv : ¬ (2 : ℤ) ∣ v - u := fun h => hij (hC.eq_of_parity (hi.trans hj.symm) hu hv h)
  have hte : 2 ∣ t := by
    have h1 : (2 : ℤ) ∣ t * (v - u) := ⟨H j - H i, by linear_combination hu - hv + hi - hj⟩
    exact (Int.prime_two.dvd_or_dvd h1).resolve_right huv
  obtain ⟨s, hs⟩ : 2 ∣ C := by
    have e : C = 2 * L i + t * u := by linear_combination hu - hi
    rw [e]; exact dvd_add (dvd_mul_right _ _) (hte.mul_right _)
  let H' := fun i => H i - s
  let L' := fun i => L i - s
  have hZ : Centred t H' L' W :=
    { chain :=
        { lt := fun a => by have := hC.lt a; simp only [H', L']; omega
          dvd := fun a => by simpa [H', L'] using hC.dvd a
          injH := fun a b h => hC.injH (by simp only [H'] at h; omega)
          injL := fun a b h => hC.injL (by simp only [L'] at h; omega)
          gapH := fun a b h => by
            have := hC.gapH a b (by simpa [H'] using h)
            simp only [H', L']; omega
          gapL := fun a b h => by
            have := hC.gapL a b (by simpa [H'] using h)
            simp only [H', L']; omega }
      pos := ht
      even := hte
      rel := fun c hc d hd => by
        have h := hrel c hc d hd
        unfold Rel at *
        rw [poly_shift, poly_shift, map_mul, map_mul, invert_T, neg_neg]
        linear_combination (T (-s) * T s) * h
      ends0 := fun c hc a b h => by
        have := hends c hc a b ⟨h.1, h.2.1, fun l hl => by
          have := h.2.2 l hl; simp only [H', L'] at this; omega⟩
        simp only [H', L']; omega
      reach := fun k => by
        obtain ⟨c, hc, hck, h⟩ := hreach k
        exact ⟨c, hc, hck, fun l hl => by have := h l hl; simp only [H', L']; omega⟩
      mid := by
        rintro n ⟨w, hw⟩
        by_cases hwu : (2 : ℤ) ∣ u - w
        · obtain ⟨q, hq⟩ := hwu
          refine ⟨i, by simp only [H', L']; omega, q, ?_⟩
          have : 2 * (H' i - n) = 2 * (t * q) := by
            simp only [H']; linear_combination hu + hi + hs - hw + t * hq
          omega
        · obtain ⟨q, hq⟩ : (2 : ℤ) ∣ v - w := by omega
          refine ⟨j, by simp only [H', L']; omega, q, ?_⟩
          have : 2 * (H' j - n) = 2 * (t * q) := by
            simp only [H']; linear_combination hv + hj + hs - hw + t * hq
          omega }
  intro n hn
  have h1 : n - s ∈ Set.range H' ∪ Set.range L' := by
    rcases hn with ⟨a, rfl⟩ | ⟨a, rfl⟩
    exacts [.inl ⟨a, rfl⟩, .inr ⟨a, rfl⟩]
  rcases hZ.symm h1 with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact .inl ⟨a, by simp only [H'] at ha; omega⟩
  · exact .inr ⟨a, by simp only [L'] at ha; omega⟩

end Pairs

section Evaluation

open LaurentPolynomial Filter

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {H L : ι → ℤ}

/-- Evaluation of a Laurent polynomial at a unit. -/
noncomputable def ev (u : Kˣ) : K[T;T⁻¹] →+* K := eval₂ (RingHom.id K) u

/-- The functional `c ↦ ∑ c i (x^(H i) - x^(L i))`. -/
def pt (H L : ι → ℤ) (x : K) : (ι → K) →ₗ[K] K := Fintype.linearCombination K fun i => binom (H i) (L i) x

theorem pt_apply (x : K) (c : ι → K) : pt H L x c = ∑ i, c i * binom (H i) (L i) x := by
  simp [pt, Fintype.linearCombination_apply]

theorem ev_poly (u : Kˣ) (c : ι → K) : ev u (poly H L c) = pt H L (u : K) c := by
  rw [poly_apply, map_sum, pt_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_C_mul, map_mul]
  simp [ev, bin, binom]

theorem ev_invert_poly (u : Kˣ) (c : ι → K) : ev u (invert (poly H L c)) = pt H L (u : K)⁻¹ c := by
  rw [poly_apply, map_sum, map_sum, pt_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_C_mul, map_mul, map_mul, invert_C]
  simp [ev, bin, binom]

/-- A nonzero Laurent polynomial has finitely many zeros. -/
theorem eventually_ev_ne_zero {f : K[T;T⁻¹]} (hf : f ≠ 0) : ∀ᶠ u : Kˣ in cofinite, ev u f ≠ 0 := by
  classical
  obtain ⟨n, q, hq⟩ := exists_T_pow f
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact mul_ne_zero hf (isUnit_T n).ne_zero hq.symm
  have hfin : (Units.val ⁻¹' (q.roots.toFinset : Set K) : Set Kˣ).Finite :=
    (Finset.finite_toSet _).preimage Units.val_injective.injOn
  refine Set.Finite.subset hfin fun u hu => ?_
  have h0 : ev u f = 0 := by simpa using hu
  have h1 := congrArg (ev u) hq
  rw [map_mul, h0, zero_mul] at h1
  simp only [ev, eval₂_toLaurent] at h1
  simpa [hq0, Polynomial.IsRoot, Polynomial.eval₂_id] using h1

/-- The units of an infinite field are infinitely many. -/
theorem units_infinite [Infinite K] : Infinite Kˣ := by
  have : Infinite {x : K // x ≠ 0} := Set.infinite_coe_iff.2 (Set.finite_singleton (0 : K)).infinite_compl
  exact Infinite.of_injective _ (unitsEquivNeZero (G₀ := K)).symm.injective

/-- **Necessity**, for pairs in chains. -/
theorem exists_reflection_of_det [Infinite K] {r : ℕ} {H L : Idx r → ℤ} {t : ℤ} (hC : Chain t H L) (ht : 0 < t)
    (hdet : ∀ z : Fin r → K, (∀ j, z j ≠ 0) → (reduced H L z).det = 0) :
    ∃ C, (∀ n ∈ Set.range H ∪ Set.range L, C - n ∈ Set.range H ∪ Set.range L) ∧ ∃ i, H i + L i = C := by
  have hcard : Fintype.card (Idx r) = 2 * r := by simp [two_mul]
  have := units_infinite (K := K)
  obtain ⟨W, hW, hrel⟩ := exists_isotropic (K := K) (E := Idx r → K) (r := r) (cofinite : Filter Kˣ)
    (fun u => pt H L (u : K)) (fun u => pt H L (u : K)⁻¹) (by rw [Module.finrank_fintype_fun_eq_card, hcard])
    (fun c hc => by
      simp only [← ev_poly]
      exact eventually_ev_ne_zero (poly_ne_zero hC hc))
    (fun c d y hy => by
      simp only [← ev_poly, ← ev_invert_poly, ← map_mul, ← map_sub] at hy ⊢
      exact eventually_ev_ne_zero fun h => hy (by rw [h, map_zero]))
    (fun z hz => by
      obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 (hdet (fun j => (z j : K)) fun j => (z j).ne_zero)
      apply hv
      ext s
      refine Fintype.linearIndependent_iff.1 hz v ?_ s
      ext i
      have h := congrFun hv0 i
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, reduced, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, Pi.zero_apply] at h
      simp only [Fintype.sum_sum_type, evals, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, pt_apply, LinearMap.single_apply,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_eq_mul]
      exact h)
  refine exists_reflection hC ht hcard W hW fun c hc d hd => ?_
  by_contra hne
  have h1 := eventually_ev_ne_zero (sub_ne_zero.2 hne)
  obtain ⟨u, hu1, hu2⟩ := (h1.and (hrel c hc d hd)).exists
  apply hu1
  rw [map_sub, map_mul, map_mul, ev_poly, ev_poly, ev_invert_poly, ev_invert_poly, hu2, sub_self]

/-- **Sufficiency**, in every characteristic: an involution `(H, L) ↦ (C - L, C - H)` of the pairs with a fixed pair
makes the reduced determinant zero. The combinations that it fixes are a space of dimension more than `r`, and on it the
evaluations at `z j` and at `(z j)⁻¹` are proportional. -/
theorem det_reduced_eq_zero_of_involution {r : ℕ} {H L : Idx r → ℤ} (hH : Function.Injective H) {z : Fin r → K}
    (hz : ∀ j, z j ≠ 0) (C : ℤ) (σ : Idx r → Idx r) (hinv : Function.Involutive σ)
    (hσ : ∀ i, H (σ i) = C - L i ∧ L (σ i) = C - H i) (hfix : ∃ i, σ i = i) : (reduced H L z).det = 0 := by
  classical
  obtain ⟨i0, hi0⟩ := hfix
  let S : Finset (Idx r) := univ.filter fun i => C ≤ H i + L i
  have hS : ∀ i, i ∈ S ↔ C ≤ H i + L i := fun i => by simp [S]
  have hnot : ∀ i, i ∉ S → σ i ∈ S := fun i hi => by
    rw [hS] at hi ⊢; have := hσ i; omega
  have hi0S : i0 ∈ S := by rw [hS]; have := hσ i0; rw [hi0] at this; omega
  have hcard : r + 1 ≤ S.card := by
    have h1 : (Sᶜ.image σ) ⊆ S.erase i0 := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
      have hi := Finset.mem_compl.1 hi
      refine Finset.mem_erase.2 ⟨fun h => hi ?_, hnot i hi⟩
      have : i = i0 := by rw [← hinv i, h, hi0]
      rwa [this]
    have h2 := Finset.card_le_card h1
    rw [Finset.card_image_of_injective _ hinv.injective, Finset.card_erase_of_mem hi0S, Finset.card_compl] at h2
    have h3 : Fintype.card (Idx r) = 2 * r := by simp [two_mul]
    have h4 := Finset.card_pos.2 ⟨i0, hi0S⟩
    omega
  let rep : Idx r → S := fun i => if h : i ∈ S then ⟨i, h⟩ else ⟨σ i, hnot i h⟩
  have hrep : ∀ i, rep (σ i) = rep i := by
    intro i
    by_cases h : i ∈ S
    · by_cases h' : σ i ∈ S
      · have : σ i = i := hH (by rw [hS] at h h'; have := hσ i; omega)
        rw [this]
      · simp only [rep, h, h', dite_eq_left, dite_eq_right, not_false_iff, hinv i]
    · simp only [rep, h, hnot i h, dite_eq_left, dite_eq_right, not_false_iff]
  let F : (S → K) →ₗ[K] (Fin r → K) :=
    (LinearMap.pi fun j => pt H L (z j)).comp (LinearMap.funLeft K K rep)
  have hker : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let c : Idx r → K := fun i => e (rep i)
  have hc : ∀ i, c (σ i) = c i := fun i => by simp only [c, hrep]
  have hrow : ∀ j, ∑ i, c i * binom (H i) (L i) (z j) = 0 := fun j => by
    have := congrFun (LinearMap.mem_ker.1 he) j
    rw [← pt_apply]; exact this
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, fun h => he0 ?_, ?_⟩
  · ext s
    have := congrFun h s
    simpa [c, rep] using this
  · ext s
    simp only [Matrix.mulVec, dotProduct, reduced, Matrix.of_apply, Pi.zero_apply]
    rcases s with j | j
    · simp only [Sum.elim_inl]
      rw [← hrow j]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · simp only [Sum.elim_inr]
      rw [← Equiv.sum_comp hinv.toPerm]
      have : ∀ i, binom (H (σ i)) (L (σ i)) (z j)⁻¹ * c (σ i) = -(z j) ^ (-C) * (c i * binom (H i) (L i) (z j)) := by
        intro i
        have e1 : (z j) ^ (-(C - L i)) = (z j) ^ (L i) * (z j) ^ (-C) := by
          rw [← zpow_add₀ (hz j)]; congr 1; ring
        have e2 : (z j) ^ (-(C - H i)) = (z j) ^ (H i) * (z j) ^ (-C) := by
          rw [← zpow_add₀ (hz j)]; congr 1; ring
        rw [hc, (hσ i).1, (hσ i).2, binom, binom, inv_zpow', inv_zpow', e1, e2]
        ring
      simp only [Function.Involutive.coe_toPerm, this]
      rw [← Finset.mul_sum, hrow j, mul_zero]

end Evaluation

/-- `(h, l)` are consecutive elements of `β` inside one residue class modulo `t`. -/
def IsAdjacent (t : ℕ) (β : Finset ℤ) (h l : ℤ) : Prop :=
  h ∈ β ∧ l ∈ β ∧ l < h ∧ h ≡ l [ZMOD t] ∧ ∀ x ∈ β, x ≡ h [ZMOD t] → ¬ (l < x ∧ x < h)

/-- `H, L` enumerate, once each, all the adjacent pairs of `β`. -/
structure Enumerates (t : ℕ) (β : Finset ℤ) {r : ℕ} (H L : Idx r → ℤ) : Prop where
  adj : ∀ i, IsAdjacent t β (H i) (L i)
  inj : Function.Injective H
  surj : ∀ h l, IsAdjacent t β h l → ∃ i, H i = h ∧ L i = l

/-- The excess part: the elements that lie in some adjacent pair, i.e. in a class with at least two elements. -/
def excess {r : ℕ} (H L : Idx r → ℤ) : Set ℤ := Set.range H ∪ Set.range L

/-- The criterion: a centre `C` of symmetry of the excess part which is also the sum of an adjacent pair. -/
def Reflects {r : ℕ} (H L : Idx r → ℤ) : Prop :=
  ∃ C : ℤ, (∀ x, x ∈ excess H L ↔ C - x ∈ excess H L) ∧ ∃ i, H i + L i = C

section Main

variable {t r : ℕ} {β : Finset ℤ} {H L : Idx r → ℤ}

theorem Enumerates.excess_subset (h : Enumerates t β H L) {x : ℤ} (hx : x ∈ excess H L) : x ∈ β := by
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [(h.adj i).1, (h.adj i).2.1]

theorem Enumerates.chain (h : Enumerates t β H L) : Chain (t : ℤ) H L where
  lt i := (h.adj i).2.2.1
  dvd i := Int.modEq_iff_dvd.1 (h.adj i).2.2.2.1.symm
  injH := h.inj
  injL i j hij := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := h.adj i
    obtain ⟨b1, b2, b3, b4, b5⟩ := h.adj j
    rw [hij] at a3 a4 a5
    have e1 := a5 _ b1 (b4.trans a4.symm)
    have e2 := b5 _ a1 (a4.trans b4.symm)
    apply h.inj
    omega
  gapH i j hij := (h.adj i).2.2.2.2 _ (h.adj j).1 (Int.modEq_iff_dvd.2 hij).symm
  gapL i j hij := (h.adj i).2.2.2.2 _ (h.adj j).2.1
    ((h.adj j).2.2.2.1.symm.trans (Int.modEq_iff_dvd.2 hij).symm)

/-- An element of `β` that is not the last one of its class is the lower end of an adjacent pair. -/
theorem Enumerates.mem_range_L (h : Enumerates t β H L) {x y : ℤ} (hx : x ∈ β) (hy : y ∈ β) (hxy : x < y)
    (hc : y ≡ x [ZMOD t]) : ∃ i, L i = x := by
  have hne : (β.filter fun b => x < b ∧ b ≡ x [ZMOD t]).Nonempty := ⟨y, Finset.mem_filter.2 ⟨hy, hxy, hc⟩⟩
  obtain ⟨hb, hb1, hb2⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne)
  obtain ⟨i, -, hi⟩ := h.surj _ x ⟨hb, hx, hb1, hb2, fun w hw hwc hlt => by
    have := Finset.min'_le (β.filter fun b => x < b ∧ b ≡ x [ZMOD t]) w (Finset.mem_filter.2 ⟨hw, hlt.1, hwc.trans hb2⟩)
    omega⟩
  exact ⟨i, hi⟩

/-- Sufficiency of the criterion, over any field. -/
theorem det_reduced_eq_zero_of_reflects {K : Type*} [Field K] (hHL : Enumerates t β H L) (h : Reflects H L)
    {z : Fin r → K} (hz : ∀ j, z j ≠ 0) : (reduced H L z).det = 0 := by
  obtain ⟨C, hsym, i0, hi0⟩ := h
  have hex : ∀ i, ∃ j, H j = C - L i ∧ L j = C - H i := by
    intro i
    obtain ⟨a1, a2, a3, a4, a5⟩ := hHL.adj i
    have m1 : C - L i ∈ β := hHL.excess_subset ((hsym _).1 (.inr ⟨i, rfl⟩))
    have m2 : C - H i ∈ β := hHL.excess_subset ((hsym _).1 (.inl ⟨i, rfl⟩))
    refine hHL.surj _ _ ⟨m1, m2, by omega, (Int.ModEq.refl C).sub a4.symm, fun x hx hxc hlt => ?_⟩
    obtain ⟨j, hj⟩ := hHL.mem_range_L hx m1 hlt.2 hxc.symm
    have m3 : C - x ∈ β := hHL.excess_subset ((hsym _).1 (.inr ⟨j, hj⟩))
    refine a5 _ m3 ?_ ⟨by omega, by omega⟩
    have := (Int.ModEq.refl C).sub hxc
    rw [sub_sub_cancel] at this
    exact this.trans a4.symm
  choose σ hσ using hex
  refine det_reduced_eq_zero_of_involution hHL.inj hz C σ (fun i => hHL.inj ?_) hσ ⟨i0, hHL.inj ?_⟩
  · rw [(hσ _).1, (hσ _).2, sub_sub_cancel]
  · rw [(hσ _).1]; omega

/-- Main theorem. Any infinite field, characteristic two included. -/
theorem det_reduced_identically_zero_iff {K : Type*} [Field K] [Infinite K] {t r : ℕ} (ht : 1 ≤ t)
    {β : Finset ℤ} {H L : Idx r → ℤ} (hHL : Enumerates t β H L) :
    (∀ z : Fin r → K, (∀ j, z j ≠ 0) → (reduced H L z).det = 0) ↔ Reflects H L := by
  refine ⟨fun h => ?_, fun h z hz => det_reduced_eq_zero_of_reflects hHL h hz⟩
  obtain ⟨C, hsym, hi⟩ := exists_reflection_of_det hHL.chain (by exact_mod_cast ht) h
  exact ⟨C, fun x => ⟨hsym x, fun hx => by have := hsym _ hx; rwa [sub_sub_cancel] at this⟩, hi⟩

/-- The vanishing does not depend on the infinite field, nor on its characteristic. -/
theorem identically_zero_field_independent {K K' : Type*} [Field K] [Infinite K] [Field K'] [Infinite K']
    {t r : ℕ} (ht : 1 ≤ t) {β : Finset ℤ} {H L : Idx r → ℤ} (hHL : Enumerates t β H L) :
    (∀ z : Fin r → K, (∀ j, z j ≠ 0) → (reduced H L z).det = 0) ↔
      (∀ z : Fin r → K', (∀ j, z j ≠ 0) → (reduced H L z).det = 0) :=
  (det_reduced_identically_zero_iff ht hHL).trans (det_reduced_identically_zero_iff ht hHL).symm

end Main

end TwistedSchur
