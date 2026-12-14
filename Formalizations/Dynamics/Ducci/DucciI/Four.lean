/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Clos

/-!
# Ducci I: length four, parametrization of the cyclic part

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper. For
odd `m`, the cyclic part of `ℤ_m^4` is parametrized by the constant vector and the vectors
`W a b = (a, b, -a, -b)`; relations `D^α = H^β` are read off from them.

## Main results

* `DucciI.rel_iff`: relations `D^α = H^β` on `K(ℤ_m^4)` in terms of the parametrization
* `DucciI.rel_iff_four`: the relations `D^α = H^β` in terms of the exponents `e` with `2^e = ±1`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

section Model

variable {m : ℕ}

/-- The constant vector `(1,1,1,1)`. -/
def c0 (m : ℕ) : Fin 4 → ZMod m := ![1, 1, 1, 1]

/-- `W a b = (a, b, -a, -b)`. -/
def W {m : ℕ} (a b : ZMod m) : Fin 4 → ZMod m := ![a, b, -a, -b]

theorem shift_four (u : Fin 4 → ZMod m) : shift u = ![u 1, u 2, u 3, u 0] := by
  funext i
  fin_cases i <;> simp

theorem shift_c0 : shift (c0 m) = c0 m := by
  rw [shift_four]; funext i; fin_cases i <;> simp [c0]

theorem shift_W (a b : ZMod m) : shift (W a b) = W b (-a) := by
  rw [shift_four]; funext i; fin_cases i <;> simp [W]

theorem map_c0 : map (c0 m) = (2 : ZMod m) • c0 m := by
  rw [map_eq_add_shift, shift_c0]; funext i; fin_cases i <;> simp [c0] <;> ring

theorem map_W (a b : ZMod m) : map (W a b) = W (a + b) (b - a) := by
  rw [map_eq_add_shift, shift_W]; funext i; fin_cases i <;> simp [W] <;> ring

theorem map_iterate_c0 (k : ℕ) : (map^[k]) (c0 m) = ((2 : ZMod m) ^ k) • c0 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Papers.arxiv_2502_03345.map_smul, map_c0, smul_smul, pow_succ]

theorem shiftZPow_c0 (β : ℤ) : shiftZPow β (c0 m) = c0 m := by
  have : ∀ k : ℕ, (shift^[k]) (c0 m) = c0 m := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, shift_c0]
  rw [shiftZPow_eq_iterate_mod (by norm_num), this]

theorem W_smul (c a b : ZMod m) : c • W a b = W (c * a) (c * b) := by
  funext i; fin_cases i <;> simp [W]

theorem map_iterate_two_W (e : ℕ) (a b : ZMod m) :
    (map^[2 * e]) (W a b) = ((2 : ZMod m) ^ e) • (shift^[e]) (W a b) := by
  induction e generalizing a b with
  | zero => simp
  | succ e ih =>
    have h2 : (map^[2]) (W a b) = (2 : ZMod m) • shift (W a b) := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
        map_W, shift_W, W_smul]
      congr 1 <;> ring
    rw [show 2 * (e + 1) = 2 * e + 2 by ring, Function.iterate_add_apply, h2, map_iterate_smul,
      shift_W, ih, Function.iterate_succ_apply, shift_W, smul_smul, pow_succ']

theorem shiftZPow_W_cases (j : ℤ) (a b : ZMod m) :
    (j % 4 = 0 ∧ shiftZPow j (W a b) = W a b) ∨
    (j % 4 = 1 ∧ shiftZPow j (W a b) = W b (-a)) ∨
    (j % 4 = 2 ∧ shiftZPow j (W a b) = W (-a) (-b)) ∨
    (j % 4 = 3 ∧ shiftZPow j (W a b) = W (-b) a) := by
  have h : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  have key : shiftZPow j (W a b) = (shift^[(j % 4).toNat]) (W a b) := by
    have := shiftZPow_eq_iterate_mod (n := 4) (R := ZMod m) (by norm_num) j (W a b)
    simpa using this
  rcases h with h | h | h | h
  · left; refine ⟨h, ?_⟩; rw [key, h]; rfl
  · right; left; refine ⟨h, ?_⟩; rw [key, h]; simp [shift_W]
  · right; right; left; refine ⟨h, ?_⟩; rw [key, h]
    simp [Function.iterate_succ_apply', shift_W]
  · right; right; right; refine ⟨h, ?_⟩; rw [key, h]
    simp [Function.iterate_succ_apply', shift_W]

end Model


section Classification

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem W_eq_iff (a b c d : ZMod m) : W a b = W c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

omit [NeZero m] in
theorem two_isUnit (hm : Odd m) : IsUnit (2 : ZMod m) := by
  have := (ZMod.isUnit_iff_coprime 2 m).mpr (hm.coprime_two_left)
  simpa using this

omit [NeZero m] in
theorem two_pow_ne_zero (hm : Odd m) (hm1 : 1 < m) (e : ℕ) : (2 : ZMod m) ^ e ≠ 0 := by
  have : Fact (1 < m) := ⟨hm1⟩
  exact ((two_isUnit hm).pow e).ne_zero

omit [NeZero m] in
theorem altSum_four (v : Fin 4 → ZMod m) : altSum v = v 0 - v 1 + v 2 - v 3 := by
  simp [altSum_apply, Fin.sum_univ_four]
  ring

omit [NeZero m] in
theorem coprime_four (hm : Odd m) : Nat.Coprime 4 m := by
  have : Nat.Coprime 2 m := hm.coprime_two_left
  simpa using Nat.Coprime.pow_left 2 this

theorem mem_K_four_iff (hm : Odd m) (v : Fin 4 → ZMod m) :
    v ∈ cycleSubgroup m 4 ↔ v 0 - v 1 + v 2 - v 3 = 0 := by
  have h := (cor_K_coprime (m := m) (n := 4) (by decide) (by norm_num) (coprime_four hm)).1
  have : v ∈ (cycleSubgroup m 4 : Set (Fin 4 → ZMod m)) ↔ v ∈ {v | altSum v = 0} := by rw [h]
  simpa [altSum_four] using this

theorem c0_mem (hm : Odd m) : c0 m ∈ cycleSubgroup m 4 := by
  rw [mem_K_four_iff hm]; simp [c0]

theorem W10_mem (hm : Odd m) : W (1 : ZMod m) 0 ∈ cycleSubgroup m 4 := by
  rw [mem_K_four_iff hm]; simp [W]

omit [NeZero m] in
theorem exists_decomp (hm : Odd m) (v : Fin 4 → ZMod m) (hv : v 0 - v 1 + v 2 - v 3 = 0) :
    ∃ c a b : ZMod m, v = c • c0 m + a • W (1 : ZMod m) 0 + b • W (0 : ZMod m) (-1) := by
  obtain ⟨u, hu⟩ := two_isUnit hm
  have hw : ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * 2 = 1 := by rw [← hu]; exact u.inv_mul
  set w : ZMod m := ((u⁻¹ : (ZMod m)ˣ) : ZMod m) with hwdef
  refine ⟨w * (v 0 + v 2), v 0 - w * (v 0 + v 2), v 3 - w * (v 0 + v 2), ?_⟩
  funext i
  fin_cases i <;> simp [c0, W] <;>
    first
    | linear_combination (-1 : ZMod m) * hv - (v 0 + v 2 : ZMod m) * hw
    | linear_combination (-1 : ZMod m) * (v 0 + v 2 : ZMod m) * hw


theorem rel_iff (hm : Odd m) (α : ℕ) (β : ℤ) :
    (∀ v ∈ cycleSubgroup m 4, (map^[α]) v = shiftZPow β v) ↔
      (2 : ZMod m) ^ α = 1 ∧
        (map^[α]) (W (1 : ZMod m) 0) = shiftZPow β (W (1 : ZMod m) 0) := by
  constructor
  · intro h
    refine ⟨?_, h _ (W10_mem hm)⟩
    have h1 := h _ (c0_mem hm)
    rw [map_iterate_c0, shiftZPow_c0] at h1
    have h2 := congrFun h1 0
    simpa [c0] using h2
  · rintro ⟨h1, h2⟩ v hv
    rw [mem_K_four_iff hm] at hv
    obtain ⟨c, a, b, rfl⟩ := exists_decomp hm v hv
    have hw1 : W (0 : ZMod m) (-1) = shift (W (1 : ZMod m) 0) := by rw [shift_W]
    rw [hw1, map_iterate_add, map_iterate_add, map_iterate_smul, map_iterate_smul,
      map_iterate_smul, map_iterate_c0, map_iterate_shift, h2, h1, one_smul,
      shiftZPow_add_vec, shiftZPow_add_vec, shiftZPow_smul, shiftZPow_smul, shiftZPow_smul,
      shiftZPow_c0]
    congr 2
    rw [← shiftZPow_one, ← shiftZPow_one, shiftZPow_comm]

omit [NeZero m] in
theorem w0_even (hm : Odd m) (hm1 : 1 < m) (e : ℕ) (β : ℤ) :
    (map^[2 * e]) (W (1 : ZMod m) 0) = shiftZPow β (W (1 : ZMod m) 0) ↔
      (((2 : ZMod m) ^ e = 1 ∧ β ≡ (e : ℤ) [ZMOD 4]) ∨
        ((2 : ZMod m) ^ e = -1 ∧ β ≡ (e : ℤ) + 2 [ZMOD 4])) := by
  have hne := two_pow_ne_zero hm hm1 e
  rw [map_iterate_two_W, ← shiftZPow_ofNat]
  have key : ((2 : ZMod m) ^ e) • shiftZPow (e : ℤ) (W (1 : ZMod m) 0) =
      shiftZPow β (W (1 : ZMod m) 0) ↔
      ((2 : ZMod m) ^ e) • W (1 : ZMod m) 0 = shiftZPow (β - e) (W (1 : ZMod m) 0) := by
    constructor
    · intro h
      have := congrArg (shiftZPow (-(e : ℤ))) h
      rwa [shiftZPow_smul, shiftZPow_neg_cancel, ← shiftZPow_add, neg_add_eq_sub] at this
    · intro h
      have := congrArg (shiftZPow (e : ℤ)) h
      rwa [shiftZPow_smul, ← shiftZPow_add, add_sub_cancel] at this
  rw [key]
  have hcases := shiftZPow_W_cases (β - e) (1 : ZMod m) 0
  unfold Int.ModEq
  rcases hcases with ⟨h0, hs⟩ | ⟨h1, hs⟩ | ⟨h2, hs⟩ | ⟨h3, hs⟩ <;> rw [hs, W_smul, W_eq_iff]
  · constructor
    · rintro ⟨h, -⟩
      exact Or.inl ⟨by simpa using h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, hmod⟩)
      · exact ⟨by simpa using h, by simp⟩
      · exfalso; omega
  · constructor
    · rintro ⟨h, -⟩
      exact absurd (by simpa using h) hne
    · rintro (⟨h, hmod⟩ | ⟨h, hmod⟩) <;> exfalso <;> omega
  · constructor
    · rintro ⟨h, -⟩
      exact Or.inr ⟨by simpa using h, by omega⟩
    · rintro (⟨h, hmod⟩ | ⟨h, hmod⟩)
      · exfalso; omega
      · exact ⟨by simpa using h, by simp⟩
  · constructor
    · rintro ⟨h, -⟩
      exact absurd (by simpa using h) hne
    · rintro (⟨h, hmod⟩ | ⟨h, hmod⟩) <;> exfalso <;> omega

omit [NeZero m] in
theorem w0_odd (hm : Odd m) (hm1 : 1 < m) (e : ℕ) (β : ℤ) :
    (map^[2 * e + 1]) (W (1 : ZMod m) 0) ≠ shiftZPow β (W (1 : ZMod m) 0) := by
  intro h
  have hne := two_pow_ne_zero hm hm1 e
  rw [Function.iterate_succ_apply, map_W, map_iterate_two_W, ← shiftZPow_ofNat] at h
  have key := congrArg (shiftZPow (-(e : ℤ))) h
  rw [shiftZPow_smul, shiftZPow_neg_cancel, ← shiftZPow_add, neg_add_eq_sub] at key
  rcases shiftZPow_W_cases (β - e) (1 : ZMod m) 0 with ⟨h0, hs⟩ | ⟨h1, hs⟩ | ⟨h2, hs⟩ | ⟨h3, hs⟩ <;>
    rw [hs, W_smul, W_eq_iff] at key
  · have := key.2; simp at this; exact hne this
  · have := key.1; simp at this; exact hne this
  · have := key.2; simp at this; exact hne this
  · have := key.1; simp at this; exact hne this

theorem rel_iff_four (hm : Odd m) (hm1 : 1 < m) (α : ℕ) (β : ℤ) :
    (∀ v ∈ cycleSubgroup m 4, (map^[α]) v = shiftZPow β v) ↔
      ∃ e : ℕ, α = 2 * e ∧
        (((2 : ZMod m) ^ e = 1 ∧ β ≡ (e : ℤ) [ZMOD 4]) ∨
          ((2 : ZMod m) ^ e = -1 ∧ β ≡ (e : ℤ) + 2 [ZMOD 4])) := by
  rw [rel_iff hm]
  constructor
  · rintro ⟨-, h⟩
    rcases Nat.even_or_odd' α with ⟨e, rfl | rfl⟩
    · exact ⟨e, rfl, (w0_even hm hm1 e β).mp h⟩
    · exact absurd h (w0_odd hm hm1 e β)
  · rintro ⟨e, rfl, h⟩
    refine ⟨?_, (w0_even hm hm1 e β).mpr h⟩
    rw [pow_mul']
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num

end Classification

end DucciI
