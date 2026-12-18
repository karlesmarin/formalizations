/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciVSymbols
public import Mathlib.Tactic.IntervalCases

/-!
# Ducci V. Common exponents for the symmetric spectral coordinates

Let z have order 45 in a field. Good K n b says that b annihilates
all nonzero symmetric spectral coordinates of length n. The odd rows
control doubling, and the even rows also see the undoubled symbols.
We prove the implications between rows at 6, 9, 18, 30, 45 and 90
needed for the two maxima. No assertion about density or independence
of generators is used. The order and index interpretation is separate.

Technical record. Codex based on GPT-6, version not exposed, effort not exposed
by the interface, Prometeox main thread. The results and their scope are stated above.
-/

@[expose] public section

namespace DucciVGood

open DucciVSymbols

variable {K : Type*} [Field K] {z : K} {n t : ℕ}

def Good (K : Type*) [Field K] (n t : ℕ) : Prop :=
  ∀ w : K, w ^ n = 1 → 1 + w ≠ 0 → (2 + w + w⁻¹) ^ t = 1

theorem Good.down {d : ℕ} (h : Good K n t) (hd : d ∣ n) : Good K d t := by
  obtain ⟨k, rfl⟩ := hd
  intro w hw
  apply h
  rw [pow_mul, hw, one_pow]

theorem Good.mul (h : Good K n t) (m : ℕ) : Good K n (t * m) := by
  intro w hw hw'
  rw [pow_mul, h w hw hw', one_pow]

private theorem root (hz : IsPrimitiveRoot z 45) (i : ℕ) (hi : 45 ∣ i * n) :
    (z ^ i) ^ n = 1 := by
  obtain ⟨k, hk⟩ := hi
  rw [← pow_mul, hk, pow_mul, hz.pow_eq_one, one_pow]

/-- At odd length the two symbols related by doubling agree after raising to t. -/
theorem equal_double (hz : IsPrimitiveRoot z 45) (h : Good K n t) (hn : Odd n)
    (i : ℕ) (hi : 45 ∣ i * n) (h0 : 0 < i) (h1 : i < 45) :
    A z (2*i) ^ t = A z i ^ t := by
  have hw := root hz i hi
  have he : 1 + z^i ≠ 0 := by
    intro he
    have hh : z^i = -1 := eq_neg_of_add_eq_zero_right he
    rw [hh, hn.neg_pow, one_pow] at hw
    exact hz.pow_ne_one_of_pos_of_lt h0.ne' h1 (hh.trans hw)
  rw [doubling hz, mul_pow, h _ hw he, mul_one]

/-- An even row detects every negative root in its odd half. -/
theorem symbol (hz : IsPrimitiveRoot z 45) (h : Good K n t) (hn : Even n)
    (i : ℕ) (hi : 45 ∣ i * n) (h0 : 0 < i) (h1 : i < 45) :
    A z i ^ t = 1 := by
  have he : 1 + -(z^i) ≠ 0 := by
    rw [← sub_eq_add_neg, sub_ne_zero]
    exact (hz.pow_ne_one_of_pos_of_lt h0.ne' h1).symm
  have ha := h (-(z^i)) (by rw [hn.neg_pow, root hz i hi]) he
  simpa only [A, DucciIVDistribution.pi, inv_neg, sub_eq_add_neg] using ha

/-- Pass from an odd row to its double by checking the missing symbols. -/
theorem even_of_odd (h : Good K n t) (hn : Odd n) {d : ℕ}
    (hd : IsPrimitiveRoot (z^d) n)
    (hs : ∀ i : ℕ, 0 < i → i < n → A z (d*i) ^ t = 1) : Good K (n*2) t := by
  intro w hw hw'
  rw [pow_mul, sq_eq_one_iff] at hw
  rcases hw with he | he
  · exact h w he hw'
  have hneg : (-w)^n = 1 := by rw [hn.neg_pow, he, neg_neg]
  have : NeZero n := ⟨by obtain ⟨k, hk⟩ := hn; omega⟩
  obtain ⟨i, hi, hi'⟩ := hd.eq_pow_of_pow_eq_one hneg
  have hp : 0 < i := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle, pow_zero] at hi'
    exact hw' (by rw [hi', neg_add_cancel])
  have ha := hs i hp hi
  rw [A, pow_mul, hi', DucciIVDistribution.pi, inv_neg, sub_neg_eq_add, sub_neg_eq_add] at ha
  exact ha

private theorem eq_ten (hz : IsPrimitiveRoot z 45) (h : Good K 9 t) :
    A z 10 ^ t = A z 5 ^ t := equal_double hz h (by decide) 5 (by decide) (by decide) (by decide)

private theorem eq_twenty (hz : IsPrimitiveRoot z 45) (h : Good K 9 t) :
    A z 20 ^ t = A z 5 ^ t :=
  (equal_double hz h (by decide) 10 (by decide) (by decide) (by decide)).trans (eq_ten hz h)

/-- The additive relation c = 3x on the annihilator of the length-nine row. -/
theorem cube (hz : IsPrimitiveRoot z 45) (h : Good K 9 t) :
    (A z 5 ^ t)^3 = A z 15 ^ t := by
  have e := congrArg (fun a : K => a^t) (nine_identities hz).1
  rw [mul_pow, mul_pow, eq_ten hz h, eq_twenty hz h] at e
  rw [pow_succ, sq]
  exact e

theorem six (hz : IsPrimitiveRoot z 45) (h : Good K 9 t) (e : A z 15 ^ t = 1) :
    Good K 6 t := by
  have hd : IsPrimitiveRoot (z ^ 15) 3 := hz.pow_of_dvd (by decide) (by decide)
  apply even_of_odd (h.down (by decide : 3 ∣ 9)) (by decide) hd
  intro i hi hi'
  interval_cases i
  · exact e
  · change A z 30 ^ t = 1
    rw [reflect hz (j := 15) rfl, e]

theorem eighteen (hz : IsPrimitiveRoot z 45) (h : Good K 9 t) (e : A z 5 ^ t = 1) :
    Good K 18 t := by
  have hd : IsPrimitiveRoot (z ^ 5) 9 := hz.pow_of_dvd (by decide) (by decide)
  apply even_of_odd h (by decide) hd
  have hc : A z 15 ^ t = 1 := by rw [← cube hz h, e, one_pow]
  have h10 := (eq_ten hz h).trans e
  have h20 := (eq_twenty hz h).trans e
  intro i hi hi'
  interval_cases i
  · exact e
  · exact h10
  · exact hc
  · exact h20
  · exact (congrArg (· ^ t) (reflect hz (i := 25) (j := 20) rfl)).trans h20
  · exact (congrArg (· ^ t) (reflect hz (i := 30) (j := 15) rfl)).trans hc
  · exact (congrArg (· ^ t) (reflect hz (i := 35) (j := 10) rfl)).trans h10
  · exact (congrArg (· ^ t) (reflect hz (i := 40) (j := 5) rfl)).trans e

/-- One step of height, with no truncation and no assumption on a rank. -/
theorem step (hz : IsPrimitiveRoot z 45) (h : Good K 9 t) :
    Good K 18 (t*3) ↔ Good K 6 t := by
  constructor
  · intro h18
    apply six hz h
    rw [← cube hz h, ← pow_mul]
    exact symbol hz h18 (by decide) 5 (by decide) (by decide) (by decide)
  · intro h6
    apply eighteen hz (h.mul 3)
    rw [pow_mul, cube hz h]
    exact symbol hz h6 (by decide) 15 (by decide) (by decide) (by decide)

private theorem double_fold (hz : IsPrimitiveRoot z 45) (h : Good K 45 t)
    (i j : ℕ) (hi : 0 < i ∧ i < 45) (he : 2*i = j ∨ 2*i+j = 45) :
    A z j ^ t = A z i ^ t := by
  have hd := equal_double hz h (by decide) i (dvd_mul_left _ _) hi.1 hi.2
  rcases he with rfl | hf
  · exact hd
  · rw [← reflect hz hf]
    exact hd

/-- All twelve primitive coordinates coincide along the folded doubling orbit. -/
theorem orbit (hz : IsPrimitiveRoot z 45) (h : Good K 45 t) :
    A z 2 ^ t = A z 1 ^ t ∧ A z 4 ^ t = A z 1 ^ t ∧
    A z 8 ^ t = A z 1 ^ t ∧ A z 16 ^ t = A z 1 ^ t ∧
    A z 13 ^ t = A z 1 ^ t ∧ A z 19 ^ t = A z 1 ^ t ∧
    A z 7 ^ t = A z 1 ^ t ∧ A z 14 ^ t = A z 1 ^ t ∧
    A z 17 ^ t = A z 1 ^ t ∧ A z 11 ^ t = A z 1 ^ t ∧
    A z 22 ^ t = A z 1 ^ t := by
  have e2 := double_fold hz h 1 2 (by decide) (by decide)
  have e4 := (double_fold hz h 2 4 (by decide) (by decide)).trans e2
  have e8 := (double_fold hz h 4 8 (by decide) (by decide)).trans e4
  have e16 := (double_fold hz h 8 16 (by decide) (by decide)).trans e8
  have e13 := (double_fold hz h 16 13 (by decide) (by decide)).trans e16
  have e19 := (double_fold hz h 13 19 (by decide) (by decide)).trans e13
  have e7 := (double_fold hz h 19 7 (by decide) (by decide)).trans e19
  have e14 := (double_fold hz h 7 14 (by decide) (by decide)).trans e7
  have e17 := (double_fold hz h 14 17 (by decide) (by decide)).trans e14
  have e11 := (double_fold hz h 17 11 (by decide) (by decide)).trans e17
  have e22 := (double_fold hz h 11 22 (by decide) (by decide)).trans e11
  exact ⟨e2, e4, e8, e16, e13, e19, e7, e14, e17, e11, e22⟩

/-- In additive notation, 3v = 4v = 0 implies v = 0. -/
theorem primitive (hz : IsPrimitiveRoot z 45) (h30 : Good K 30 t) (h45 : Good K 45 t) :
    A z 1 ^ t = 1 := by
  obtain ⟨_, e4, _, e16, e13, _, _, e14, _, _, e22⟩ := orbit hz h45
  obtain ⟨_, _, _, r3, _, r4, _⟩ := nine_identities hz
  have e3 := symbol hz h30 (by decide) 3 (by decide) (by decide) (by decide)
  have u := congrArg (fun a : K => a^t) r3
  rw [mul_pow, mul_pow, e14, e16, e3] at u
  have v := congrArg (fun a : K => a^t) r4
  rw [mul_pow, mul_pow, mul_pow, mul_pow, e4, e13, e14, e22, u, one_mul,
    eq_twenty hz (h45.down (by decide : 9 ∣ 45))] at v
  apply mul_right_cancel₀ (pow_ne_zero t (nonzero hz (i := 5) (by decide) (by decide)))
  rw [v, one_mul]

private theorem half (hz : IsPrimitiveRoot z 45) (h30 : Good K 30 t) (h45 : Good K 45 t)
    (e5 : A z 5 ^ t = 1) (i : ℕ) (hi : 0 < i) (hi' : i ≤ 22) : A z i ^ t = 1 := by
  have h9 := h45.down (by decide : 9 ∣ 45)
  have e1 := primitive hz h30 h45
  have h := orbit hz h45
  rw [e1] at h
  obtain ⟨e2, e4, e8, e16, e13, e19, e7, e14, e17, e11, e22⟩ := h
  have e10 := (eq_ten hz h9).trans e5
  have e20 := (eq_twenty hz h9).trans e5
  interval_cases i <;> first | assumption | (apply symbol hz h30 <;> decide)

/-- The only remaining symbol is x, at exponent 5. -/
theorem ninety (hz : IsPrimitiveRoot z 45) (h30 : Good K 30 t) (h45 : Good K 45 t)
    (e5 : A z 5 ^ t = 1) : Good K 90 t := by
  have hd : IsPrimitiveRoot (z ^ 1) 45 := by rw [pow_one]; exact hz
  apply even_of_odd h45 (by decide) hd
  intro i hi hi'
  rw [one_mul]
  by_cases le : i ≤ 22
  · exact half hz h30 h45 e5 i hi le
  rw [reflect hz (j := 45-i) (by omega)]
  exact half hz h30 h45 e5 _ (by omega) (by omega)

/-- Simultaneous rows 30 and 45 miss at most a factor three. -/
theorem cover_five (hz : IsPrimitiveRoot z 45) (h30 : Good K 30 t) (h45 : Good K 45 t) :
    Good K 90 (t * 3) := by
  apply ninety hz (h30.mul 3) (h45.mul 3)
  rw [pow_mul, cube hz (h45.down (by decide : 9 ∣ 45))]
  exact symbol hz h30 (by decide) 15 (by decide) (by decide) (by decide)

/-- Adding length 18 removes even this possible defect. -/
theorem cover_three (hz : IsPrimitiveRoot z 45) (h18 : Good K 18 t)
    (h30 : Good K 30 t) (h45 : Good K 45 t) : Good K 90 t :=
  ninety hz h30 h45 (symbol hz h18 (by decide) 5 (by decide) (by decide) (by decide))

end DucciVGood
