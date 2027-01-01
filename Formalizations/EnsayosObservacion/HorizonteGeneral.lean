/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.EnsayosObservacion.Horizonte

/-!
# The testing horizon is sharp for every pair of sizes

For `n + 1` and `m + 1` states, one button, Boolean readings and fixed initial states, a cycle and a
chain first disagree after `m + n` presses. The cycle starts in a phase that brings it to zero at
step `m`. The chain copies it until then and switches off when it reaches its last state.
Cycle and chain appear in Kufleitner, *Automata and Formal Languages* (2014), Example 4.7.

## Main results

* `sharp_general`: for all `n` and `m`, the machines with `n + 1` and `m + 1` states agree on every
  word of length less than `m + n` and disagree on the word of length `m + n`.
-/

@[expose] public section

open Horizonte
namespace HorizonteGeneral

def phaseStart (n m : ℕ) : ℕ := n + 1 - m % (n + 1)

def cycleDFA (n m : ℕ) : DFA Unit (Fin (n + 1)) where
  start := ⟨phaseStart n m % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  step i _ := ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  accept := ∅

def copyLamp (n m : ℕ) (i : Fin (m + 1)) : Bool :=
  if i.val < m then decide ((phaseStart n m + i.val) % (n + 1) = n) else false

theorem cycle_from (n m : ℕ) (i : Fin (n + 1)) (w : List Unit) :
    ((cycleDFA n m).evalFrom i w).val = (i.val + w.length) % (n + 1) := by
  induction w generalizing i with
  | nil => exact (Nat.mod_eq_of_lt i.isLt).symm
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih, List.length_cons]
    change ((i.val + 1) % (n + 1) + w.length) % (n + 1) =
      (i.val + (w.length + 1)) % (n + 1)
    rw [Nat.mod_add_mod, Nat.add_right_comm, Nat.add_assoc]

theorem cycle_read (n m : ℕ) (w : List Unit) :
    lamp ((cycleDFA n m).eval w) =
      decide ((phaseStart n m + w.length) % (n + 1) = n) := by
  unfold lamp DFA.eval
  rw [cycle_from]
  exact congrArg (fun t => decide (t = n)) (Nat.mod_add_mod (phaseStart n m) (n+1) w.length)

theorem cycle_tail (n m d : ℕ) (hd : d ≤ n) :
    (phaseStart n m + (m + d)) % (n + 1) = d := by
  have h : (phaseStart n m + m) % (n + 1) = 0 := by
    rw [← Nat.add_mod_mod (phaseStart n m) m (n+1)]
    unfold phaseStart
    rw [Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt m (Nat.succ_pos n))), Nat.mod_self]
  rw [← Nat.add_assoc, ← Nat.mod_add_mod (phaseStart n m + m) (n+1) d, h,
      Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hd)]

/-- The last allowed depth is needed even when both sizes are fixed separately. -/
theorem sharp_general (n m : ℕ) :
    (∀ w : List Unit, w.length < m + n →
      lamp ((cycleDFA n m).eval w) = copyLamp n m ((timer m).eval w)) ∧
    lamp ((cycleDFA n m).eval (List.replicate (m + n) ())) ≠
      copyLamp n m ((timer m).eval (List.replicate (m + n) ())) := by
  constructor
  · intro w hw
    rw [cycle_read]
    unfold copyLamp DFA.eval
    rw [timer_from]
    change _ = if min m (0 + w.length) < m then
      decide ((phaseStart n m + min m (0 + w.length)) % (n + 1) = n) else false
    rw [Nat.zero_add]
    by_cases h : w.length < m
    · rw [min_eq_right h.le, ite_eq_left h]
    · have he : w.length = m + (w.length - m) := by omega
      have hd : w.length - m < n := by omega
      rw [min_eq_left (le_of_not_gt h), ite_eq_right (Nat.lt_irrefl m), he,
          cycle_tail n m _ hd.le, decide_eq_false (Nat.ne_of_lt hd)]
  · rw [cycle_read]
    unfold copyLamp DFA.eval
    rw [timer_from, List.length_replicate, cycle_tail n m n le_rfl]
    have stop : min m (((timer m).start).val + (m + n)) = m := min_eq_left (by omega)
    rw [stop, ite_eq_right (Nat.lt_irrefl m)]
    simp

end HorizonteGeneral
