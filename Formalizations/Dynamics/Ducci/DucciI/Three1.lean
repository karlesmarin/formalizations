/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Crit

/-!
# Ducci I: length three, preliminaries

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper. For
tuples of length three, `D^(2e) v = H^e v + ((4^e-1)/3) (Σ v) (1,1,1)`.

## Main results

* `DucciI.cN`: the integer `(4^e - 1)/3`
* `DucciI.map_iterate_two_three`: `D^(2e) v = H^e v + ((4^e-1)/3) (Σ v) (1,1,1)`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

section Basics

variable {m : ℕ}

/-- Sum of the coordinates of a tuple of length 3. -/
def ssum (v : Fin 3 → ZMod m) : ZMod m := v 0 + v 1 + v 2

/-- The constant vector `(1,1,1)`. -/
def c3 (m : ℕ) : Fin 3 → ZMod m := ![1, 1, 1]

theorem shift_three (v : Fin 3 → ZMod m) : shift v = ![v 1, v 2, v 0] := by
  funext i
  fin_cases i <;> simp [shift_apply]

theorem map_three (v : Fin 3 → ZMod m) : map v = ![v 0 + v 1, v 1 + v 2, v 2 + v 0] := by
  rw [map_eq_add_shift, shift_three]
  funext i
  fin_cases i <;> simp

theorem shift_c3 : shift (c3 m) = c3 m := by
  rw [shift_three]; funext i; fin_cases i <;> simp [c3]

theorem ssum_shift (v : Fin 3 → ZMod m) : ssum (shift v) = ssum v := by
  simp only [ssum, shift_three]; simp; ring

theorem ssum_shift_iter (e : ℕ) (v : Fin 3 → ZMod m) : ssum ((shift^[e]) v) = ssum v := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply', ssum_shift, ih]

theorem ssum_smul (c : ZMod m) (v : Fin 3 → ZMod m) : ssum (c • v) = c * ssum v := by
  simp only [ssum]; simp; ring

theorem ssum_add (v w : Fin 3 → ZMod m) : ssum (v + w) = ssum v + ssum w := by
  simp only [ssum]; simp; ring

theorem ssum_c3 : ssum (c3 m) = 3 := by
  simp only [ssum, c3]; simp; norm_num

theorem ssum_map (v : Fin 3 → ZMod m) : ssum (map v) = 2 * ssum v := by
  rw [map_three]; simp only [ssum]; simp; ring

theorem ssum_map_iter (k : ℕ) (v : Fin 3 → ZMod m) :
    ssum ((map^[k]) v) = 2 ^ k * ssum v := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ssum_map, ih]; ring

theorem map_map_three (w : Fin 3 → ZMod m) : map (map w) = shift w + ssum w • c3 m := by
  rw [map_three, map_three, shift_three]
  funext i
  fin_cases i <;> simp [ssum, c3] <;> ring

/-- `(4^e - 1)/3`. -/
def cN (e : ℕ) : ℕ := (4 ^ e - 1) / 3

theorem three_mul_cN (e : ℕ) : 3 * cN e = 4 ^ e - 1 := by
  have h3 : 4 ^ e ≡ 1 [MOD 3] := by
    simpa using Nat.ModEq.pow e (show 4 ≡ 1 [MOD 3] by decide)
  have h1 : 1 ≤ 4 ^ e := Nat.one_le_pow _ _ (by norm_num)
  have : 3 ∣ 4 ^ e - 1 := (Nat.modEq_iff_dvd' h1).mp h3.symm
  unfold cN
  exact Nat.mul_div_cancel' this

theorem cN_succ (e : ℕ) : cN (e + 1) = 4 * cN e + 1 := by
  have h1 := three_mul_cN e
  have h2 := three_mul_cN (e + 1)
  have h3 : 1 ≤ 4 ^ e := Nat.one_le_pow _ _ (by norm_num)
  rw [pow_succ] at h2
  omega

/-- `D^(2e) v = H^e v + ((4^e-1)/3) · (Σ v) · (1,1,1)`. -/
theorem map_iterate_two_three (e : ℕ) (v : Fin 3 → ZMod m) :
    (map^[2 * e]) v = (shift^[e]) v + ((cN e : ZMod m) * ssum v) • c3 m := by
  induction e with
  | zero => simp [cN]
  | succ e ih =>
    rw [show 2 * (e + 1) = 2 * e + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_map_three, Function.iterate_succ_apply',
      shift_add, shift_smul, shift_c3, ssum_add, ssum_smul, ssum_c3, ssum_shift_iter, cN_succ]
    rw [add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

theorem shiftZPow_three (j : ℤ) (v : Fin 3 → ZMod m) :
    (j % 3 = 0 ∧ shiftZPow j v = v) ∨
    (j % 3 = 1 ∧ shiftZPow j v = ![v 1, v 2, v 0]) ∨
    (j % 3 = 2 ∧ shiftZPow j v = ![v 2, v 0, v 1]) := by
  have h : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  have key : shiftZPow j v = (shift^[(j % 3).toNat]) v := by
    have := shiftZPow_eq_iterate_mod (n := 3) (R := ZMod m) (by norm_num) j v
    simpa using this
  rcases h with h | h | h
  · left; refine ⟨h, ?_⟩; rw [key, h]; rfl
  · right; left; refine ⟨h, ?_⟩; rw [key, h]; simp [shift_three]
  · right; right; refine ⟨h, ?_⟩; rw [key, h]
    simp [Function.iterate_succ_apply', shift_three]

theorem shift_iterate_three_mul (j : ℕ) (v : Fin 3 → ZMod m) : (shift^[3 * j]) v = v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 3 * (j + 1) = 3 * j + 3 by ring, Function.iterate_add_apply]
    have : (shift^[3]) v = v := by
      simp [Function.iterate_succ_apply', shift_three]
      funext i; fin_cases i <;> rfl
    rw [this, ih]

end Basics

end DucciI
