/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Reciprocal pairs in specialized Schur polynomials: the three-factor atom and a vanishing criterion

After subtracting columns inside residue classes, the numerator of a Schur polynomial specialized at
roots of unity and reciprocal pairs is a determinant whose entries are binomials at a point and at
its inverse. Each reciprocal pair of rows contributes an alternating matrix whose entries are
products of three binomials, the sum of these matrices has determinant equal to the square of the
reduced determinant, and a reflection of the pairs with exactly two fixed pairs forces the reduced
determinant to vanish. The step from the Schur polynomial to the reduced determinant is not
formalized here.

## Main results

* `TwistedSchur.minor_eq_atom`: the two by two minor of a reciprocal pair of rows is a product of three binomials
* `TwistedSchur.det_sum_atom`: the determinant of the sum of the atoms is the square of the reduced determinant
* `TwistedSchur.det_reduced_eq_zero`: a reflection of the pairs with exactly two fixed pairs makes the reduced determinant zero

## References

* C. Marín, *Schur polynomials twisted by roots of unity and reciprocal pairs: torsion filters,
  fusion quotients, and total unimodularity at odd order*, arXiv:2608.18302 (2026),
  `schur-reciprocal-pairs-algebra`.
-/

@[expose] public section

open Matrix Finset

namespace TwistedSchur

variable {K : Type*} [Field K] {r : ℕ}

/-- The columns: `2 r` adjacent pairs `(H i, L i)`. The rows: `inl j` is evaluation at `z j`, `inr j` at `(z j)⁻¹`. -/
abbrev Idx (r : ℕ) := Fin r ⊕ Fin r

/-- The binomial of an adjacent pair. -/
def binom (h l : ℤ) (x : K) : K := x ^ h - x ^ l

/-- The reduced matrix of the numerator of the specialized Schur polynomial. -/
def reduced (H L : Idx r → ℤ) (z : Fin r → K) : Matrix (Idx r) (Idx r) K :=
  Matrix.of fun s i => Sum.elim (fun j => binom (H i) (L i) (z j)) (fun j => binom (H i) (L i) (z j)⁻¹) s

/-- The atom: the product of three binomials of the rank-one case. -/
def atom (H L : Idx r → ℤ) (x : K) : Matrix (Idx r) (Idx r) K :=
  Matrix.of fun i k => binom (H i) (L i) x * binom (H k) (L k) x * (x ^ (-(H i + L i)) - x ^ (-(H k + L k)))

/-- A binomial at the inverse point. -/
theorem binom_inv {x : K} (hx : x ≠ 0) (h l : ℤ) :
    binom h l x⁻¹ = -(x ^ (-(h + l)) * binom h l x) := by
  have e1 : x ^ (-(h + l)) * x ^ h = x ^ (-l) := by
    rw [← zpow_add₀ hx]; congr 1; ring
  have e2 : x ^ (-(h + l)) * x ^ l = x ^ (-h) := by
    rw [← zpow_add₀ hx]; congr 1; ring
  simp only [binom, inv_zpow', mul_sub, e1, e2]
  ring

/-- The two by two minor of a reciprocal pair of rows is a product of three binomials. -/
theorem minor_eq_atom {x : K} (hx : x ≠ 0) (H L : Idx r → ℤ) (i k : Idx r) :
    binom (H i) (L i) x * binom (H k) (L k) x⁻¹ - binom (H i) (L i) x⁻¹ * binom (H k) (L k) x = atom H L x i k := by
  rw [binom_inv hx (H k) (L k), binom_inv hx (H i) (L i)]
  simp only [atom, of_apply]
  ring

/-- The sum of the atoms is a congruence transform of the standard alternating matrix. -/
theorem sum_atom_eq (H L : Idx r → ℤ) {z : Fin r → K} (hz : ∀ j, z j ≠ 0) :
    ∑ j, atom H L (z j) = (reduced H L z)ᵀ * Matrix.fromBlocks 0 1 (-1) 0 * reduced H L z := by
  ext i k
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, reduced, of_apply,
    Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one, Finset.sum_const_zero,
    zero_add, add_zero, neg_mul, mul_neg, Finset.sum_neg_distrib]
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← minor_eq_atom (hz j) H L i k]

/-- Sign of an involution: it depends only on the number of fixed points. -/
theorem sign_involution {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (hinv : ∀ i, σ (σ i) = i) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) =
      (-1) ^ ((Fintype.card α - (univ.filter fun i => σ i = i).card) / 2) := by
  have h2 : σ ^ 2 = 1 := by
    ext i
    simp [pow_two, hinv i]
  have hrep : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 2 := by
    rw [Multiset.eq_replicate_card]
    intro b hb
    have h1 := (Equiv.Perm.dvd_of_mem_cycleType hb).trans (orderOf_dvd_of_pow_eq_one h2)
    have h3 := Nat.le_of_dvd (by norm_num) h1
    have h4 := Equiv.Perm.two_le_of_mem_cycleType hb
    omega
  have := Equiv.Perm.sign_of_cycleType_eq_replicate (σ := σ) (n := 2) (by norm_num) hrep
  have hc : Fintype.card (Function.fixedPoints σ) = (univ.filter fun i => σ i = i).card := by
    rw [← Fintype.card_subtype]
    rfl
  rw [hc] at this
  rw [this, ite_eq_right (by decide)]
  simp [Units.val_pow_eq_pow_val]

/-- The sign of the swap of the two halves. -/
theorem sign_sumComm_eq : ((Equiv.Perm.sign (Equiv.sumComm (Fin r) (Fin r)) : ℤˣ) : ℤ) = (-1) ^ r := by
  rw [sign_involution _ (fun i => by simp)]
  have : (univ.filter fun i : Fin r ⊕ Fin r => (Equiv.sumComm (Fin r) (Fin r)) i = i) = ∅ := by
    ext i
    rcases i with a | a <;> simp
  rw [this]
  simp only [Finset.card_empty, Fintype.card_sum, Fintype.card_fin, Nat.sub_zero]
  congr 1
  omega

/-- The determinant of `fromBlocks 0 1 (-1) 0` is one. -/
theorem det_J_eq_one :
    (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K) (1 : Matrix (Fin r) (Fin r) K) (-1) 0).det = 1 := by
  have h1 : (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K) (1 : Matrix (Fin r) (Fin r) K) (-1) 0) =
      Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 (-1) *
        (1 : Matrix (Idx r) (Idx r) K).submatrix (Equiv.sumComm (Fin r) (Fin r)) id := by
    ext s t
    rcases s with a | a <;> rcases t with b | b <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
  rw [h1, det_mul, det_permute, det_one, det_fromBlocks_zero₂₁, det_one, det_neg, det_one]
  have := sign_sumComm_eq (r := r)
  have h5 : (((Equiv.Perm.sign (Equiv.sumComm (Fin r) (Fin r)) : ℤˣ) : ℤ) : K) = (-1) ^ r := by
    rw [this]; push_cast; rfl
  simp only [Fintype.card_fin, mul_one, one_mul]
  rw [h5, ← mul_pow]
  simp

/-- **The determinant of the sum of the atoms is the square of the reduced determinant.** -/
theorem det_sum_atom (H L : Idx r → ℤ) {z : Fin r → K} (hz : ∀ j, z j ≠ 0) :
    (∑ j, atom H L (z j)).det = (reduced H L z).det ^ 2 := by
  rw [sum_atom_eq H L hz, det_mul, det_mul, det_transpose, det_J_eq_one]
  ring

/-- A reflection of the pairs exchanges the two rows of every reciprocal pair, up to monomials. -/
theorem det_reduced_reflection (H L : Idx r → ℤ) {z : Fin r → K} (hz : ∀ j, z j ≠ 0) (C : ℤ) (σ : Equiv.Perm (Idx r))
    (hσ : ∀ i, H (σ i) = C - L i ∧ L (σ i) = C - H i) :
    ((Equiv.Perm.sign σ : ℤ) : K) * (reduced H L z).det = (-1) ^ r * (reduced H L z).det := by
  set M := reduced H L z with hM
  let d : Idx r → K := Sum.elim (fun j => -(z j) ^ C) (fun j => -(z j) ^ (-C))
  have hA : ∀ j i, M (Sum.inl j) (σ i) = -(z j) ^ C * M (Sum.inr j) i := by
    intro j i
    simp only [hM, reduced, of_apply, Sum.elim_inl, Sum.elim_inr, binom, (hσ i).1, (hσ i).2, inv_zpow',
      sub_eq_add_neg C, zpow_add₀ (hz j)]
    ring
  have hB : ∀ j i, M (Sum.inr j) (σ i) = -(z j) ^ (-C) * M (Sum.inl j) i := by
    intro j i
    have e1 : (z j) ^ (-(C - L i)) = (z j) ^ (L i) * (z j) ^ (-C) := by
      rw [← zpow_add₀ (hz j)]; congr 1; ring
    have e2 : (z j) ^ (-(C - H i)) = (z j) ^ (H i) * (z j) ^ (-C) := by
      rw [← zpow_add₀ (hz j)]; congr 1; ring
    simp only [hM, reduced, of_apply, Sum.elim_inl, Sum.elim_inr, binom, (hσ i).1, (hσ i).2, inv_zpow', e1, e2]
    ring
  have hmat : M.submatrix id σ = diagonal d * M.submatrix Sum.swap id := by
    ext s i
    rcases s with j | j
    · simp [hA, d, Matrix.diagonal_mul]
    · simp [hB, d, Matrix.diagonal_mul]
  have hd : (∏ s, d s) = 1 := by
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    simp only [d, Sum.elim_inl, Sum.elim_inr]
    refine Finset.prod_eq_one fun j _ => ?_
    have : (z j) ^ C * (z j) ^ (-C) = 1 := by
      rw [← zpow_add₀ (hz j)]; simp
    linear_combination this
  have hdet := congrArg Matrix.det hmat
  rw [det_permute', det_mul, det_diagonal, hd, one_mul] at hdet
  have hsw := det_permute (Equiv.sumComm (Fin r) (Fin r)) M
  have hsw' : (M.submatrix Sum.swap id).det = ((-1 : K)) ^ r * M.det := by
    have e : (M.submatrix (⇑(Equiv.sumComm (Fin r) (Fin r))) id) = M.submatrix Sum.swap id := rfl
    rw [e] at hsw
    rw [hsw]
    have := sign_sumComm_eq (r := r)
    have h5 : (((Equiv.Perm.sign (Equiv.sumComm (Fin r) (Fin r)) : ℤˣ) : ℤ) : K) = (-1) ^ r := by
      rw [this]; push_cast; rfl
    rw [h5]
  rw [hsw'] at hdet
  exact hdet.trans rfl

/-- **Sufficiency of the vanishing criterion.** If a reflection permutes the pairs and fixes exactly two of them, the
reduced determinant is zero. -/
theorem det_reduced_eq_zero (h2 : (2 : K) ≠ 0) (H L : Idx r → ℤ) {z : Fin r → K} (hz : ∀ j, z j ≠ 0) (C : ℤ)
    (σ : Equiv.Perm (Idx r)) (hinv : ∀ i, σ (σ i) = i) (hσ : ∀ i, H (σ i) = C - L i ∧ L (σ i) = C - H i)
    (hfix : (univ.filter fun i => σ i = i).card = 2) :
    (reduced H L z).det = 0 := by
  have href := det_reduced_reflection H L hz C σ hσ
  have hs := sign_involution σ hinv
  rw [hfix] at hs
  have hcard : Fintype.card (Idx r) = 2 * r := by simp [Fintype.card_sum]; ring
  have hr : 1 ≤ r := by
    have := Finset.card_le_univ (univ.filter fun i => σ i = i)
    omega
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hm : (Fintype.card (Idx (s + 1)) - 2) / 2 = s := by omega
  rw [hm] at hs
  rw [hs] at href
  push_cast at href
  have : (2 : K) * (-1) ^ s * (reduced H L z).det = 0 := by
    rw [pow_succ] at href
    linear_combination href
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h h2
    · exact absurd h (pow_ne_zero _ (by simp))
  · exact h

/-- Stronger version: the number of fixed pairs only needs to be congruent to `2` modulo `4`. -/
theorem det_reduced_eq_zero_mod_four (h2 : (2 : K) ≠ 0) (H L : Idx r → ℤ) {z : Fin r → K} (hz : ∀ j, z j ≠ 0)
    (C : ℤ) (σ : Equiv.Perm (Idx r)) (hinv : ∀ i, σ (σ i) = i)
    (hσ : ∀ i, H (σ i) = C - L i ∧ L (σ i) = C - H i)
    (hfix : (univ.filter fun i => σ i = i).card % 4 = 2) :
    (reduced H L z).det = 0 := by
  have href := det_reduced_reflection H L hz C σ hσ
  have hs := sign_involution σ hinv
  have hle := Finset.card_le_univ (univ.filter fun i => σ i = i)
  have hcard : Fintype.card (Idx r) = 2 * r := by simp [Fintype.card_sum]; ring
  obtain ⟨f, hf⟩ : ∃ f, (univ.filter fun i => σ i = i).card = f := ⟨_, rfl⟩
  rw [hf] at hs hle hfix
  rw [hcard] at hs hle
  obtain ⟨t, ht⟩ : ∃ t, f = 4 * t + 2 := ⟨f / 4, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, r = m + 2 * t + 1 := ⟨r - 2 * t - 1, by omega⟩
  have hm2 : (2 * r - f) / 2 = m := by omega
  rw [hm2] at hs
  rw [hs] at href
  push_cast at href
  have hp : (-1 : K) ^ r = -(-1) ^ m := by
    rw [hm, pow_succ, pow_add, pow_mul]; simp
  rw [hp] at href
  have : (2 : K) * (-1) ^ m * (reduced H L z).det = 0 := by
    linear_combination href
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h h2
    · exact absurd h (pow_ne_zero _ (by simp))
  · exact h

end TwistedSchur
