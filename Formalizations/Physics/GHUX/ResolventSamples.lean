/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Integrated
public import Mathlib.Tactic.FieldSimp

/-!
# Residues of the resolvent and distinct samples

Partial fractions with distinct poles vanish at as many regular samples as poles exactly when all
their residues are zero. The numerator is constructed and its degree and its value at each pole
are checked before applying the moment lemma of GHUX.Integrated.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Observability
open Matrix
open scoped ComplexConjugate

open Polynomial Finset
variable {n : ℕ} {a v u : Fin n → ℂ}

def reduced (a v : Fin n → ℂ) : ℂ[X] :=
  ∑ i, C (v i) * ∏ j ∈ univ.erase i, (X + C (a j))

def other (a : Fin n → ℂ) (i : Fin n) (x : ℂ) :=
  ∏ j ∈ univ.erase i, (x + a j)

theorem reduced_degree (a v : Fin n → ℂ) (hn : 0 < n) :
    (reduced a v).natDegree < n := by
  refine lt_of_le_of_lt ?_ (Nat.sub_lt hn (by decide : 0 < 1))
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  simp [card_erase_of_mem]

theorem reduced_eval (a v : Fin n → ℂ) (x : ℂ) :
    (reduced a v).eval x = ∑ i, v i * other a i x := by
  simp [reduced,other,eval_finsetSum,eval_prod]

theorem reduced_pole (a v : Fin n → ℂ) (i : Fin n) :
    (reduced a v).eval (-a i) = v i * other a i (-a i) := by
  rw [reduced_eval]
  apply sum_eq_single_of_mem i (mem_univ i)
  intro j _ hj
  have hh : other a j (-a i) = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨hj.symm,mem_univ _⟩) (neg_add_cancel _)
  rw [hh,mul_zero]

theorem reduced_regular (v : Fin n → ℂ) {x : ℂ} (ha : ∀ i, x + a i ≠ 0) :
    (reduced a v).eval x = (∑ i, v i * (x + a i)⁻¹) * ∏ i, (x + a i) := by
  rw [reduced_eval,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [other,← prod_erase_mul univ (fun j => x+a j) (mem_univ i)]
  have he := ha i
  field_simp

theorem residues (v : Fin n → ℂ) (ha : Function.Injective a) (hu : Function.Injective u)
    (hx : ∀ i j, u i + a j ≠ 0) :
    (∀ i, (∑ j, v j * (u i + a j)⁻¹) = 0) ↔ v = 0 := by
  constructor
  · intro hs
    rcases Nat.eq_zero_or_pos n with hz|hn
    · subst n
      exact Subsingleton.elim _ _
    have hc (i : Fin n) : other a i (-a i) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro j hj
      rw [neg_add_eq_sub]
      exact sub_ne_zero.mpr (ha.ne (mem_erase.mp hj).1)
    have hq := GHUX.Integrated.samples_iff_moments a u v (fun i => other a i (-a i))
      ha hu hc (reduced a v) (reduced_degree a v hn) (reduced_pole a v)
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha
    apply hq.mp
    intro i
    rw [reduced_regular v (hx i),hs,zero_mul]
  · intro hv i
    simp [hv]

end GHUX.Observability
