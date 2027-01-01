/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum

/-!
# How far two finite machines must be tested

Moore's classical refinement argument for deterministic finite machines with an arbitrary output map,
using the evaluation function of `DFA`. Tests restart from the same initial state, without noise.
The bound on the number of states is a hypothesis: it is not inferred from the data.

## Main results

* `stops`: on `N` states the partition by observations stabilizes in fewer than `N` rounds.
* `test_iff`: for `n` and `m` states it is enough to test all words of length at most `n + m - 2`.
* `sharp`: a timer against a switched-off state reaches the bound.
-/

@[expose] public section

namespace Horizonte

open Function
open scoped Classical

variable {A X M O : Type*}

section Rounds

variable (S : DFA A X) (q : X → O)

/-- In round zero no question is allowed. In round one the present output is read. -/
def Agree (k : ℕ) (x y : X) : Prop :=
  ∀ w : List A, w.length < k → q (S.evalFrom x w) = q (S.evalFrom y w)

def Stable (k : ℕ) : Prop :=
  ∀ x y, Agree S q k x y → Agree S q (k+1) x y

theorem stability {k : ℕ} (st : Stable S q k) {x y : X} (agree : Agree S q k x y)
    (w : List A) : q (S.evalFrom x w) = q (S.evalFrom y w) := by
  induction w generalizing x y with
  | nil => exact st x y agree [] (Nat.zero_lt_succ k)
  | cons a w ih =>
    apply ih
    intro v hv
    exact st x y agree (a :: v) (Nat.succ_lt_succ hv)

def profile (k : ℕ) (x : X) (u : {w : List A // w.length < k}) : O :=
  q (S.evalFrom x u.val)

theorem agree_iff (k : ℕ) (x y : X) :
    Agree S q k x y ↔ profile S q k x = profile S q k y :=
  ⟨fun h => funext (fun w => h w.val w.property),
   fun e w hw => congrFun e ⟨w, hw⟩⟩

abbrev Blocks (k : ℕ) := Set.range (profile S q k)

def trim (k : ℕ) : Blocks S q (k+1) → Blocks S q k :=
  fun p => ⟨fun u => p.val ⟨u.val, Nat.lt_succ_of_lt u.property⟩, by
    obtain ⟨x, e⟩ := p.property
    exact ⟨x, by rw [← e]; rfl⟩⟩

theorem onto_trim (k : ℕ) : Surjective (trim S q k) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨⟨profile S q (k+1) x, x, rfl⟩, rfl⟩

theorem stable_of_injective (k : ℕ) (inj : Injective (trim S q k)) :
    Stable S q k := by
  intro x y same
  let p (z : X) : Blocks S q (k+1) := ⟨profile S q (k+1) z, z, rfl⟩
  have e : trim S q k (p x) = trim S q k (p y) :=
    Subtype.ext ((agree_iff S q k x y).mp same)
  exact (agree_iff S q (k+1) x y).mpr (congrArg Subtype.val (inj e))

variable [Fintype X]

noncomputable def count (k : ℕ) := Fintype.card (Blocks S q k)

theorem split_more {k : ℕ} (unstable : ¬ Stable S q k) :
    count S q k < count S q (k+1) :=
  Fintype.card_lt_of_surjective_not_injective (trim S q k) (onto_trim S q k)
    (fun inj => unstable (stable_of_injective S q k inj))

/-- Each unstable refinement adds at least one class. -/
theorem stops : ∃ k < Fintype.card X, Stable S q k := by
  by_contra never
  have growth : ∀ i ≤ Fintype.card X, i + 1 ≤ count S q i := by
    intro i
    induction i with
    | zero =>
      intro _
      exact Fintype.card_pos_iff.mpr ⟨⟨_, S.start, rfl⟩⟩
    | succ i ih =>
      intro hi
      have inc := split_more S q (k := i) (fun st => never ⟨i, hi, st⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hi)) inc)
  have lim : count S q (Fintype.card X) ≤ Fintype.card X :=
    Fintype.card_range_le (profile S q (Fintype.card X))
  exact Nat.not_succ_le_self _ ((growth _ le_rfl).trans lim)

theorem horizon (x y : X)
    (test : ∀ w : List A, w.length + 2 ≤ Fintype.card X →
          q (S.evalFrom x w) = q (S.evalFrom y w)) (w : List A) :
    q (S.evalFrom x w) = q (S.evalFrom y w) := by
  obtain ⟨k, hk, st⟩ := stops S q
  exact stability S q st (x := x) (y := y) (fun v hv => test v (by omega)) w

end Rounds

section Pair

variable (S : DFA A X) (T : DFA A M)

def both : DFA A (X ⊕ M) where
  start := .inl S.start
  accept := ∅
  step
    | .inl x, a => .inl (S.step x a)
    | .inr m, a => .inr (T.step m a)

theorem on_left (x : X) (w : List A) :
    (both S T).evalFrom (.inl x) w = .inl (S.evalFrom x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (S.step x a)

theorem on_right (m : M) (w : List A) :
    (both S T).evalFrom (.inr m) w = .inr (T.evalFrom m w) := by
  induction w generalizing m with
  | nil => rfl
  | cons a w ih => exact ih (T.step m a)

theorem test_iff [Fintype X] [Fintype M] (q : X → O) (g : M → O) :
    (∀ w, q (S.eval w) = g (T.eval w)) ↔
    (∀ w : List A, w.length + 2 ≤ Fintype.card X + Fintype.card M →
      q (S.eval w) = g (T.eval w)) := by
  refine ⟨fun e w _ => e w, ?_⟩
  intro test w
  have eq := horizon (both S T) (Sum.elim q g) (.inl S.start) (.inr T.start)
    (fun v hv => by
      rw [Fintype.card_sum] at hv
      rw [on_left, on_right]
      exact test v hv) w
  rw [on_left, on_right] at eq
  exact eq

end Pair

section Sharp

def timer (n : ℕ) : DFA Unit (Fin (n+1)) where
  start := 0
  step i _ := ⟨min n (i.val + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩
  accept := ∅

def off : DFA Unit Unit := ⟨fun _ _ => (), (), ∅⟩

def lamp {n : ℕ} (i : Fin (n+1)) : Bool := decide (i.val = n)

theorem timer_from (n : ℕ) (i : Fin (n+1)) (w : List Unit) :
    ((timer n).evalFrom i w).val = min n (i.val + w.length) := by
  induction w generalizing i with
  | nil =>
    change i.val = min n (i.val + 0)
    omega
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih, List.length_cons]
    change min n (min n (i.val + 1) + w.length) = min n (i.val + (w.length + 1))
    omega

theorem timer_read (n : ℕ) (w : List Unit) :
    lamp ((timer n).eval w) = true ↔ n ≤ w.length := by
  unfold lamp DFA.eval
  rw [timer_from, decide_eq_true_eq]
  change min n (0 + w.length) = n ↔ n ≤ w.length
  omega

/-- The timer with `n + 1` states and the switched-off machine with one state first disagree after
    `n` presses, exactly at the end of the bound. -/
theorem sharp (n : ℕ) :
    (∀ w : List Unit, w.length < n → lamp ((timer n).eval w) =
        (fun _ : Unit => false) (off.eval w)) ∧
    lamp ((timer n).eval (List.replicate n ())) ≠
      (fun _ : Unit => false) (off.eval (List.replicate n ())) := by
  constructor
  · intro w hw
    have ne : lamp ((timer n).eval w) ≠ true :=
      fun h => (Nat.not_le_of_lt hw) ((timer_read n w).mp h)
    exact Bool.eq_false_iff.mpr ne
  · have lit := (timer_read n (List.replicate n ())).mpr (by simp)
    rw [lit]
    change true ≠ false
    decide +kernel

theorem boundary :
    lamp ((timer 3).eval [(), ()]) = false ∧
    lamp ((timer 3).eval [(), (), ()]) = true ∧
    lamp ((timer 0).eval []) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Sharp

end Horizonte
