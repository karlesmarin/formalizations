/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Analysis.Polynomial.RealRoots.NewtonInequalities
public import Formalizations.Combinatorics.SimpleGraph.MatchingPolynomial.ForestRealRooted

/-!
# The matching numbers of a finite graph are log-concave

Newton's inequalities applied to `g(y) = ∑_{k ≤ d} (-1)^k m_k y^(d-k)`, where `d = ⌊n/2⌋` and
`μ(G, x) = x^(n mod 2) g(x²)`. Real-rootedness of `μ(G)` (Heilmann–Lieb) passes to `g`.

## Main results

* `Polynomial.Splits.of_splits_comp_sq`: if `g(x²)` splits over `ℝ`, so does `g`.
* `SimpleGraph.matchingNumber_newton`: `m_{k-1} m_{k+1} C(d,k)² ≤ m_k² C(d,k-1) C(d,k+1)`.
* `SimpleGraph.matchingNumber_logConcave`: `m_{k-1} m_{k+1} ≤ m_k²` for `k ≥ 1`.

## References

* O. J. Heilmann, E. H. Lieb, *Theory of monomer-dimer systems*, Comm. Math. Phys. 25 (1972)
  190–232.
* C. Marín, *Newton's inequalities, in Lean 4*, Zenodo (2026), doi:10.5281/zenodo.20693064.
-/

@[expose] public section

open Polynomial Finset

/-- If `g(x²)` splits over `ℝ`, so does `g`. -/
theorem Polynomial.Splits.of_splits_comp_sq {g : ℝ[X]} (h : (g.comp (X ^ 2)).Splits) :
    g.Splits := by
  induction hn : g.natDegree using Nat.strong_induction_on generalizing g with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact Splits.of_natDegree_le_one (by omega)
    have hg0 : g ≠ 0 := by rintro rfl; simp at hn; omega
    have hdeg : (g.comp (X ^ 2)).natDegree = 2 * n := by
      rw [natDegree_comp, natDegree_X_pow, hn, mul_comm]
    have hc0 : g.comp (X ^ 2) ≠ 0 := fun h' => by rw [h', natDegree_zero] at hdeg; omega
    obtain ⟨a, ha⟩ := h.exists_eval_eq_zero
      (fun h' => by have := natDegree_eq_zero_iff_degree_le_zero.mpr h'.le; omega)
    have hroot : g.IsRoot (a ^ 2) := by
      rw [eval_comp, eval_pow, eval_X] at ha
      exact ha
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
    have hq0 : q ≠ 0 := by rintro rfl; exact hg0 (by rw [hq, mul_zero])
    have hqdeg : q.natDegree + 1 = n := by
      rw [← hn, hq, natDegree_mul (X_sub_C_ne_zero _) hq0, natDegree_X_sub_C, add_comm]
    have hqs : (q.comp (X ^ 2)).Splits := by
      refine h.of_dvd hc0 ⟨(X - C (a ^ 2)).comp (X ^ 2), ?_⟩
      rw [hq, mul_comp, mul_comm]
    rw [hq]
    exact (Splits.X_sub_C _).mul (ih q.natDegree (by omega) hqs rfl)

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Newton's inequalities for matching numbers**, with `d = ⌊n/2⌋`. -/
theorem matchingNumber_newton {k : ℕ} (hk : 1 ≤ k) (hkd : k + 1 ≤ Fintype.card V / 2) :
    (G.matchingNumber (k - 1) : ℝ) * G.matchingNumber (k + 1) *
        ((Fintype.card V / 2).choose k : ℝ) ^ 2 ≤
      (G.matchingNumber k : ℝ) ^ 2 *
        (((Fintype.card V / 2).choose (k - 1) : ℝ) * ((Fintype.card V / 2).choose (k + 1) : ℝ)) := by
  set d := Fintype.card V / 2 with hd
  set g : ℝ[X] := ∑ j ∈ range (d + 1), C ((-1 : ℝ) ^ j * G.matchingNumber j) * X ^ (d - j)
    with hg
  have hcoeff : ∀ j ≤ d, g.coeff (d - j) = (-1 : ℝ) ^ j * G.matchingNumber j := by
    intro j hj
    rw [hg, finsetSum_coeff, sum_eq_single j]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro i hi hij
      rw [mem_range] at hi
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  have hdeg : g.natDegree = d := by
    refine le_antisymm (natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (by omega)) (le_natDegree_of_ne_zero ?_)
    have := hcoeff 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at this
    rw [this]
    simp [G.matchingNumber_zero]
  have hμ : G.matchingPoly = X ^ (Fintype.card V % 2) * g.comp (X ^ 2) := by
    rw [matchingPoly, hg, Polynomial.sum_comp, mul_sum, ← hd]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [mul_comp, C_comp, X_pow_comp, ← pow_mul, mul_left_comm, ← pow_add]
    congr 2
    omega
  have hsplit : g.Splits := by
    refine Splits.of_splits_comp_sq ?_
    have hμs : G.matchingPoly.Splits := G.matchingPoly_realRooted
    refine hμs.of_dvd (matchingPoly_monic G).ne_zero ⟨X ^ (Fintype.card V % 2), ?_⟩
    rw [hμ, mul_comm]
  have H := Newton.newton_inequality_coeff (p := g) hsplit (i := d - k) (by omega) (by omega)
  rw [hdeg, show d - k - 1 = d - (k + 1) by omega, show d - k + 1 = d - (k - 1) by omega,
    hcoeff k (by omega), hcoeff (k + 1) (by omega), hcoeff (k - 1) (by omega),
    Nat.choose_symm (show k ≤ d by omega), Nat.choose_symm (show k + 1 ≤ d by omega),
    Nat.choose_symm (show k - 1 ≤ d by omega)] at H
  have h1 : ((-1 : ℝ) ^ k * G.matchingNumber k) ^ 2 = (G.matchingNumber k : ℝ) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have h2 : (-1 : ℝ) ^ (k + 1) * G.matchingNumber (k + 1) *
      ((-1 : ℝ) ^ (k - 1) * G.matchingNumber (k - 1)) =
      (G.matchingNumber (k - 1) : ℝ) * G.matchingNumber (k + 1) := by
    have : (-1 : ℝ) ^ (k + 1) * (-1) ^ (k - 1) = 1 := by
      rw [← pow_add, show k + 1 + (k - 1) = 2 * k by omega, pow_mul, neg_one_sq, one_pow]
    linear_combination (G.matchingNumber (k + 1) : ℝ) * G.matchingNumber (k - 1) * this
  rw [h1, h2, mul_comm ((d.choose (k + 1) : ℝ))] at H
  exact H

/-- **The matching numbers of a finite graph are log-concave.** -/
theorem matchingNumber_logConcave {k : ℕ} (hk : 1 ≤ k) :
    G.matchingNumber (k - 1) * G.matchingNumber (k + 1) ≤ G.matchingNumber k ^ 2 := by
  rcases le_or_gt (k + 1) (Fintype.card V / 2) with hkd | hkd
  swap
  · rw [matchingNumber_eq_zero_of_card_lt G (k := k + 1) (by omega), mul_zero]
    exact Nat.zero_le _
  have H := G.matchingNumber_newton hk hkd
  set d := Fintype.card V / 2
  have hC : (d.choose (k - 1) : ℝ) * (d.choose (k + 1) : ℝ) ≤ (d.choose k : ℝ) ^ 2 := by
    have e1 : d.choose k * k = d.choose (k - 1) * (d - (k - 1)) := by
      have := Nat.choose_succ_right_eq d (k - 1)
      rwa [show k - 1 + 1 = k by omega] at this
    have e2 := Nat.choose_succ_right_eq d k
    have hnat : d.choose (k - 1) * d.choose (k + 1) ≤ d.choose k ^ 2 := by
      refine Nat.le_of_mul_le_mul_right (c := (d - (k - 1)) * (k + 1)) ?_
        (Nat.mul_pos (by omega) (by omega))
      calc d.choose (k - 1) * d.choose (k + 1) * ((d - (k - 1)) * (k + 1))
          = (d.choose (k - 1) * (d - (k - 1))) * (d.choose (k + 1) * (k + 1)) := by ring
        _ = (d.choose k * k) * (d.choose k * (d - k)) := by rw [← e1, e2]
        _ = d.choose k ^ 2 * (k * (d - k)) := by ring
        _ ≤ d.choose k ^ 2 * ((d - (k - 1)) * (k + 1)) := by
            refine Nat.mul_le_mul_left _ ?_
            rw [mul_comm]
            exact Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (d.choose k : ℝ) ^ 2 := by
    have : 0 < d.choose k := Nat.choose_pos (by omega)
    positivity
  have := H.trans (mul_le_mul_of_nonneg_left hC (sq_nonneg _))
  exact_mod_cast le_of_mul_le_mul_right this hpos

end SimpleGraph
