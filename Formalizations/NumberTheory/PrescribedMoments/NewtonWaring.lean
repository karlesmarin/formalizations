/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.NumberTheory.PrescribedMoments.DegreeCount
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Newton–Waring at `e₁ = 0` for three variables

For three numbers with `x + y + z = 0`, `e₂ = xy + yz + zx` and `e₃ = xyz`, the power sums satisfy
`s_{k+3} = -e₂ s_{k+1} + e₃ s_k`, with `s₀ = 3`, `s₁ = 0`, `s₂ = -2 e₂`. This file defines that
recursion (`P3d.psum`) over any commutative ring, proves Waring's closed form
`s_k = ∑_{2i+3j=k} (-1)^i c(i,j) e₂^i e₃^j` for `k ≥ 1` with every `c(i,j)` a positive integer,
and concludes that in `ℤ[e₂, e₃]` **no monomial of weight `k` is missing** from `s_k`.

The polynomial `Q_k` of the paper is not defined here: the number of monomials of `s_k` is counted,
and the step from that number to `deg Q_k + 1` is not formalized.

## Main results

* `P3d.psum_eq_sum`: Waring's formula.
* `P3d.waringCoeff_mul_factorial`: `c(i,j) i! j! = (2i + 3j) (i + j - 1)!`.
* `P3d.sum_pow_eq_psum`: `x^k + y^k + z^k = psum e₂ e₃ k` when `x + y + z = 0`.
* `P3d.support_psum`: the monomials of `psum e₂ e₃ k` are exactly the `e₂^i e₃^j`, `2i + 3j = k`.
* `P3d.card_support_psum`: their number is `⌊k/6⌋ + 1 - [k ≡ 1 (mod 6)]`.

## References

* C. Marín, *Subsets of F_p with two prescribed moments, Part II: every exponent*, Zenodo (2026),
  doi:10.5281/zenodo.22886543, Proposition `prop:grado` (the count of
  monomials) and equation `eq:waring`.
-/

@[expose] public section

open Finset

namespace P3d

variable {R : Type*} [CommRing R]

/-- The power sums of three numbers with `e₁ = 0`, `e₂ = a`, `e₃ = b`, by Newton's recursion. -/
def psum (a b : R) : ℕ → R
  | 0 => 3
  | 1 => 0
  | 2 => -2 * a
  | n + 3 => -a * psum a b (n + 1) + b * psum a b n

/-- `x^k + y^k + z^k` is given by the recursion when `x + y + z = 0`. -/
theorem sum_pow_eq_psum {x y z : R} (h : x + y + z = 0) (k : ℕ) :
    x ^ k + y ^ k + z ^ k = psum (x * y + y * z + z * x) (x * y * z) k := by
  have hz : z = -x - y := by linear_combination h
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [psum]; norm_num
    | 1 => simp [psum]; linear_combination h
    | 2 => simp only [psum]; subst hz; ring
    | n + 3 =>
      rw [psum, ← ih (n + 1) (by omega), ← ih n (by omega)]
      subst hz
      ring

/-- The Waring coefficient `c(i,j) = (2i+3j) (i+j-1)! / (i! j!)`, written as a sum of binomials; the
equality with the quotient is `P3d.waringCoeff_mul_factorial`. -/
def waringCoeff (i j : ℕ) : ℕ := 2 * (i + j - 1).choose j + 3 * (i + j - 1).choose i

/-- The coefficient of Waring's formula in its usual form, for `i + j > 0`. -/
theorem waringCoeff_mul_factorial {i j : ℕ} (h : 0 < i + j) :
    waringCoeff i j * (i.factorial * j.factorial) = (2 * i + 3 * j) * (i + j - 1).factorial := by
  unfold waringCoeff
  rcases i with _ | a
  · rcases j with _ | b
    · omega
    · simp [Nat.factorial_succ]
      ring
  · rcases j with _ | b
    · simp [Nat.factorial_succ]
      ring
    · have e : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
      have h1 := Nat.add_choose_mul_factorial_mul_factorial a (b + 1)
      have h2 := Nat.add_choose_mul_factorial_mul_factorial (a + 1) b
      rw [← add_assoc] at h1
      rw [show a + 1 + b = a + b + 1 by omega,
        Nat.choose_symm_of_eq_add (show a + b + 1 = b + (a + 1) by omega)] at h2
      rw [e]
      have ha : (a + 1).factorial = (a + 1) * a.factorial := Nat.factorial_succ a
      have hb : (b + 1).factorial = (b + 1) * b.factorial := Nat.factorial_succ b
      calc (2 * (a + b + 1).choose (b + 1) + 3 * (a + b + 1).choose (a + 1)) *
            ((a + 1).factorial * (b + 1).factorial)
          = 2 * (a + 1) * ((a + b + 1).choose (b + 1) * a.factorial * (b + 1).factorial) +
            3 * (b + 1) * ((a + b + 1).choose (a + 1) * (a + 1).factorial * b.factorial) := by
            rw [ha, hb]; ring
        _ = (2 * (a + 1) + 3 * (b + 1)) * (a + b + 1).factorial := by rw [h1, h2]; ring

lemma waringCoeff_pos {i j : ℕ} (h : 0 < i + j) : 0 < waringCoeff i j := by
  unfold waringCoeff
  rcases Nat.eq_zero_or_pos i with hi | hi
  · have : 0 < (i + j - 1).choose i := by rw [hi]; simp
    omega
  · have : 0 < (i + j - 1).choose j := Nat.choose_pos (by omega)
    omega

/-- Pascal's rule for the Waring coefficients. -/
lemma waringCoeff_succ_succ (i j : ℕ) :
    waringCoeff (i + 1) (j + 1) = waringCoeff i (j + 1) + waringCoeff (i + 1) j := by
  unfold waringCoeff
  have e1 : i + 1 + (j + 1) - 1 = (i + j) + 1 := by omega
  have e2 : i + (j + 1) - 1 = i + j := by omega
  have e3 : i + 1 + j - 1 = i + j := by omega
  rw [e1, e2, e3, Nat.choose_succ_succ' (i + j) j, Nat.choose_succ_succ' (i + j) i]
  ring

lemma waringCoeff_succ_zero {i : ℕ} (hi : 0 < i) :
    waringCoeff (i + 1) 0 = waringCoeff i 0 := by
  have h1 : (i + 1 - 1).choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h2 : (i - 1).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [waringCoeff, Nat.add_zero, Nat.choose_zero_right, h1, h2]

lemma waringCoeff_zero_succ {j : ℕ} (hj : 0 < j) :
    waringCoeff 0 (j + 1) = waringCoeff 0 j := by
  have h1 : (j + 1 - 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h2 : (j - 1).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [waringCoeff, Nat.zero_add, Nat.choose_zero_right, h1, h2]

/-- One term of Waring's formula. -/
def waringTerm (a b : R) (p : ℕ × ℕ) : R :=
  (-1) ^ p.1 * (waringCoeff p.1 p.2 : R) * a ^ p.1 * b ^ p.2

/-- Waring's right-hand side. -/
def waringSum (a b : R) (k : ℕ) : R := ∑ p ∈ degreePairs k, waringTerm a b p

/-- The recursion of Waring's right-hand side: peel off one factor `a` or one factor `b`. -/
lemma waringSum_rec (a b : R) {n : ℕ} (h3 : 2 ≤ n) :
    waringSum a b (n + 3) = -a * waringSum a b (n + 1) + b * waringSum a b n := by
  -- Both sides as sums over `degreePairs (n+3)`, with the terms that come from `a` and from `b`.
  have hA : -a * waringSum a b (n + 1) =
      ∑ p ∈ degreePairs (n + 3), if p.1 = 0 then 0 else
        (-1) ^ p.1 * (waringCoeff (p.1 - 1) p.2 : R) * a ^ p.1 * b ^ p.2 := by
    rw [waringSum, mul_sum]
    symm
    rw [sum_ite, sum_const_zero, zero_add]
    refine sum_bij' (fun p _ => (p.1 - 1, p.2)) (fun q _ => (q.1 + 1, q.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_filter, mem_degreePairs] at hp
      rw [mem_degreePairs]; simp only; omega
    · intro q hq
      rw [mem_degreePairs] at hq
      rw [mem_filter, mem_degreePairs]; simp only; omega
    · intro p hp
      rw [mem_filter] at hp
      ext <;> simp only; omega
    · intro q _
      simp
    · intro p hp
      rw [mem_filter] at hp
      obtain ⟨i, hi⟩ : ∃ i, p.1 = i + 1 := ⟨p.1 - 1, by omega⟩
      simp only [waringTerm, hi, Nat.add_sub_cancel, pow_succ]
      ring
  have hB : b * waringSum a b n =
      ∑ p ∈ degreePairs (n + 3), if p.2 = 0 then 0 else
        (-1) ^ p.1 * (waringCoeff p.1 (p.2 - 1) : R) * a ^ p.1 * b ^ p.2 := by
    rw [waringSum, mul_sum]
    symm
    rw [sum_ite, sum_const_zero, zero_add]
    refine sum_bij' (fun p _ => (p.1, p.2 - 1)) (fun q _ => (q.1, q.2 + 1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_filter, mem_degreePairs] at hp
      rw [mem_degreePairs]; simp only; omega
    · intro q hq
      rw [mem_degreePairs] at hq
      rw [mem_filter, mem_degreePairs]; simp only; omega
    · intro p hp
      rw [mem_filter] at hp
      ext <;> simp only; omega
    · intro q _
      simp
    · intro p hp
      rw [mem_filter] at hp
      obtain ⟨j, hj⟩ : ∃ j, p.2 = j + 1 := ⟨p.2 - 1, by omega⟩
      simp only [waringTerm, hj, Nat.add_sub_cancel, pow_succ]
      ring
  rw [hA, hB, ← sum_add_distrib, waringSum]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_degreePairs] at hp
  obtain ⟨i, j⟩ := p
  simp only at hp ⊢
  match i, j with
  | 0, 0 => omega
  | 0, j + 1 =>
    have hj : 0 < j := by omega
    simp [waringTerm, waringCoeff_zero_succ hj]
  | i + 1, 0 =>
    have hi : 0 < i := by omega
    simp [waringTerm, waringCoeff_succ_zero hi]
  | i + 1, j + 1 =>
    simp only [waringTerm, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
      waringCoeff_succ_succ, Nat.cast_add]
    ring

lemma degreePairs_two : degreePairs 2 = {(1, 0)} := by decide
lemma degreePairs_three : degreePairs 3 = {(0, 1)} := by decide
lemma degreePairs_four : degreePairs 4 = {(2, 0)} := by decide
lemma degreePairs_one : degreePairs 1 = ∅ := by decide

/-- **Waring's formula** at `e₁ = 0` (`eq:waring`):
`s_k = ∑_{2i+3j=k} (-1)^i (k (i+j-1)! / (i! j!)) e₂^i e₃^j` for `k ≥ 1`. -/
theorem psum_eq_sum (a b : R) {k : ℕ} (hk : 1 ≤ k) : psum a b k = waringSum a b k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k, hk with
    | 1, _ => simp [psum, waringSum, degreePairs_one]
    | 2, _ =>
      have : waringCoeff 1 0 = 2 := by decide
      simp [psum, waringSum, degreePairs_two, waringTerm, this]
    | 3, _ =>
      have : waringCoeff 0 1 = 3 := by decide
      simp [psum, waringSum, degreePairs_three, waringTerm, this]
      ring
    | 4, _ =>
      have : waringCoeff 2 0 = 2 := by decide
      simp [psum, waringSum, degreePairs_four, waringTerm, this]
      ring
    | n + 5, _ =>
      rw [show n + 5 = (n + 2) + 3 from rfl, psum,
        waringSum_rec a b (n := n + 2) (by omega),
        ih (n + 2 + 1) (by omega) (by omega), ih (n + 2) (by omega) (by omega)]

open MvPolynomial in
/-- In `ℤ[e₂, e₃]` the coefficient of `e₂^i e₃^j` in `s_k` is `(-1)^i c(i,j)` on the weight `k`
and `0` elsewhere. -/
theorem coeff_psum {k : ℕ} (hk : 1 ≤ k) (i j : ℕ) :
    (psum (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) k).coeff
        (Finsupp.single 0 i + Finsupp.single 1 j) =
      if 2 * i + 3 * j = k then (-1) ^ i * (waringCoeff i j : ℤ) else 0 := by
  have hmono : ∀ p : ℕ × ℕ, waringTerm (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) p =
      monomial (Finsupp.single 0 p.1 + Finsupp.single 1 p.2)
        ((-1) ^ p.1 * (waringCoeff p.1 p.2 : ℤ)) := by
    intro p
    rw [waringTerm, monomial_eq, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _)]
    simp only [Finsupp.prod_single_index, pow_zero]
    simp [mul_assoc]
  have hinj : ∀ p : ℕ × ℕ, (Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2 =
      Finsupp.single 0 i + Finsupp.single 1 j) ↔ p = (i, j) := by
    intro p
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp at h0 h1
      exact Prod.ext h0 h1
    · rintro rfl
      rfl
  simp only [psum_eq_sum _ _ hk, waringSum, coeff_sum, hmono, coeff_monomial, hinj]
  rw [sum_ite_eq']
  simp only [mem_degreePairs]

open MvPolynomial in
/-- **No coefficient vanishes**: the monomials of `s_k ∈ ℤ[e₂, e₃]` are exactly the
`e₂^i e₃^j` with `2i + 3j = k`. -/
theorem support_psum {k : ℕ} (hk : 1 ≤ k) :
    (psum (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) k).support =
      (degreePairs k).image (fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2) := by
  ext m
  have hm : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
    ext x
    fin_cases x <;> simp
  rw [mem_support_iff, mem_image]
  conv_lhs => rw [hm, coeff_psum hk]
  constructor
  · intro h
    split_ifs at h with hw
    · exact ⟨(m 0, m 1), mem_degreePairs.mpr hw, hm.symm⟩
    · exact absurd rfl h
  · rintro ⟨p, hp, rfl⟩
    rw [mem_degreePairs] at hp
    have h0 : (Finsupp.single 0 p.1 + Finsupp.single 1 p.2 : Fin 2 →₀ ℕ) 0 = p.1 := by simp
    have h1 : (Finsupp.single 0 p.1 + Finsupp.single 1 p.2 : Fin 2 →₀ ℕ) 1 = p.2 := by simp
    rw [h0, h1, ite_eq_left hp]
    have : 0 < waringCoeff p.1 p.2 := waringCoeff_pos (by omega)
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast this.ne')

open MvPolynomial in
/-- The count behind Proposition `prop:grado`: `s_k` has `⌊k/6⌋ + 1 - [k ≡ 1 (mod 6)]` monomials. In
the paper they form the chain `e₂^{i₀+3t} e₃^{j₀-2t}` and this number is `deg Q_k + 1`; neither `Q_k`
nor that step is formalized. -/
theorem card_support_psum {k : ℕ} (hk : 1 ≤ k) :
    (psum (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) k).support.card =
      k / 6 + 1 - if k % 6 = 1 then 1 else 0 := by
  rw [support_psum hk, card_image_of_injective, card_degreePairs]
  intro p q h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp at h0 h1
  exact Prod.ext h0 h1

end P3d
