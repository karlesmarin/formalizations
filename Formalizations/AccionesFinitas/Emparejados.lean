/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.Reconstruccion
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-!
# Two designs of eleven rows with the same frequencies

Dimension four. A character is written as the integer with that binary expansion, the first coordinate in the
units place. Eight common rows and two endings of three rows, A and B. Every point appears the same number of
times in both designs; A reconstructs (16 tables) and B does not (32 tables).

## Main results

* `same_frequency`: every point has the same frequency in the eleven rows of A and of B.
* `complete_A`: design A reconstructs.
* `incomplete_B`: design B does not reconstruct.
* `card_A`, `card_B`: 16 and 32 natural rules.
* `matched`: the frequency of each point in eleven rows does not determine completeness.
-/

@[expose] public section

namespace Emparejados

open Finset Reconstruccion

/-- Support of a character written as an integer. -/
def support (n : ℕ) : Finset (Fin 4) := univ.filter fun i => n.testBit i.val

def point (n : ℕ) (h : support n ≠ ∅ := by decide +kernel) : L (Fin 4) := ⟨support n, h⟩

/-- Rows of the printed table with ending A. -/
def rowsA : Fin 11 → ℕ × ℕ × ℕ :=
  ![(1, 4, 5), (2, 4, 6), (3, 5, 6), (1, 8, 9), (2, 8, 10), (4, 8, 12), (5, 8, 13), (6, 8, 14),
    (1, 6, 7), (2, 13, 15), (3, 8, 11)]

/-- Rows of the printed table with ending B. -/
def rowsB : Fin 11 → ℕ × ℕ × ℕ :=
  ![(1, 4, 5), (2, 4, 6), (3, 5, 6), (1, 8, 9), (2, 8, 10), (4, 8, 12), (5, 8, 13), (6, 8, 14),
    (7, 8, 15), (1, 2, 3), (6, 11, 13)]

def Admissible (t : ℕ × ℕ × ℕ) : Prop :=
  support t.1 ≠ ∅ ∧ support t.2.1 ≠ ∅ ∧ support t.2.2 ≠ ∅ ∧
  (∀ v : V (Fin 4), ∑ i ∈ support t.2.2, v i = ∑ i ∈ support t.1, v i + ∑ i ∈ support t.2.1, v i) ∧
  (∀ x y : B, ∃ v : V (Fin 4), ∑ i ∈ support t.1, v i = x ∧ ∑ i ∈ support t.2.1, v i = y)

instance : DecidablePred Admissible := fun _ => by unfold Admissible; infer_instance

def plane (t : ℕ × ℕ × ℕ) (h : Admissible t) : Plane (Fin 4) where
  a := ⟨support t.1, h.1⟩
  b := ⟨support t.2.1, h.2.1⟩
  c := ⟨support t.2.2, h.2.2.1⟩
  third := h.2.2.2.1
  onto := h.2.2.2.2

theorem admissibleA : ∀ d, Admissible (rowsA d) := by decide +kernel

theorem admissibleB : ∀ d, Admissible (rowsB d) := by decide +kernel

def designA (d : Fin 11) : Plane (Fin 4) := plane (rowsA d) (admissibleA d)

def designB (d : Fin 11) : Plane (Fin 4) := plane (rowsB d) (admissibleB d)

/-- Number of rows of the design containing the point. -/
def frequency (P : Fin 11 → Plane (Fin 4)) (x : L (Fin 4)) : ℕ :=
  (univ.filter fun d => x = (P d).a ∨ x = (P d).b ∨ x = (P d).c).card

theorem same_frequency : ∀ x, frequency designA x = frequency designB x := by decide +kernel

/-- The eleven rows of each design are distinct planes. -/
def rowSet (P : Fin 11 → Plane (Fin 4)) (d : Fin 11) : Finset (L (Fin 4)) :=
  {(P d).a, (P d).b, (P d).c}

theorem distinct_rows :
    (∀ d e, rowSet designA d = rowSet designA e → d = e) ∧
    (∀ d e, rowSet designB d = rowSet designB e → d = e) := by
  constructor <;> decide +kernel

theorem every_point : ∀ a : L (Fin 4), ∃ n : Fin 16, a.val = support n.val := by decide +kernel

theorem ev_point (a : L (Fin 4)) (v : V (Fin 4)) (n : ℕ) (h : a.val = support n) :
    ev a v = (if n.testBit 0 then v 0 else 0) + (if n.testBit 1 then v 1 else 0) +
      (if n.testBit 2 then v 2 else 0) + (if n.testBit 3 then v 3 else 0) := by
  unfold ev
  rw [h, support, sum_filter, Fin.sum_univ_four]
  rfl

theorem solve : ∀ x y z : B, z = x + y → x = z + y ∧ y = z + x := by decide +kernel

/-- The four coordinates that are fixed. -/
def coords (c : L (Fin 4) → B) : V (Fin 4) :=
  ![c (point 1), c (point 2), c (point 4), c (point 8)]

/-- The bits determined in order by the eight common rows. -/
theorem common (P : Fin 11 → Plane (Fin 4)) (c : L (Fin 4) → B) (ok : Parity P c)
    (h0 : (P 0).a = point 1 ∧ (P 0).b = point 4 ∧ (P 0).c = point 5)
    (h1 : (P 1).a = point 2 ∧ (P 1).b = point 4 ∧ (P 1).c = point 6)
    (h2 : (P 2).a = point 3 ∧ (P 2).b = point 5 ∧ (P 2).c = point 6)
    (h3 : (P 3).a = point 1 ∧ (P 3).b = point 8 ∧ (P 3).c = point 9)
    (h4 : (P 4).a = point 2 ∧ (P 4).b = point 8 ∧ (P 4).c = point 10)
    (h5 : (P 5).a = point 4 ∧ (P 5).b = point 8 ∧ (P 5).c = point 12)
    (h6 : (P 6).a = point 5 ∧ (P 6).b = point 8 ∧ (P 6).c = point 13)
    (h7 : (P 7).a = point 6 ∧ (P 7).b = point 8 ∧ (P 7).c = point 14) :
    c (point 5) = c (point 1) + c (point 4) ∧
    c (point 6) = c (point 2) + c (point 4) ∧
    c (point 3) = c (point 1) + c (point 2) ∧
    c (point 9) = c (point 1) + c (point 8) ∧
    c (point 10) = c (point 2) + c (point 8) ∧
    c (point 12) = c (point 4) + c (point 8) ∧
    c (point 13) = c (point 1) + c (point 4) + c (point 8) ∧
    c (point 14) = c (point 2) + c (point 4) + c (point 8) := by
  have e0 := ok 0
  have e1 := ok 1
  have e2 := ok 2
  have e3 := ok 3
  have e4 := ok 4
  have e5 := ok 5
  have e6 := ok 6
  have e7 := ok 7
  rw [h0.1, h0.2.1, h0.2.2] at e0
  rw [h1.1, h1.2.1, h1.2.2] at e1
  rw [h2.1, h2.2.1, h2.2.2] at e2
  rw [h3.1, h3.2.1, h3.2.2] at e3
  rw [h4.1, h4.2.1, h4.2.2] at e4
  rw [h5.1, h5.2.1, h5.2.2] at e5
  rw [h6.1, h6.2.1, h6.2.2] at e6
  rw [h7.1, h7.2.1, h7.2.2] at e7
  have q3 : c (point 3) = c (point 1) + c (point 2) := by
    rw [(solve _ _ _ e2).1, e1, e0]
    generalize c (point 1) = x
    generalize c (point 2) = y
    generalize c (point 4) = z
    revert x y z
    decide +kernel
  refine ⟨e0, e1, q3, e3, e4, e5, ?_, ?_⟩
  · rw [e6, e0]
  · rw [e7, e1]

theorem complete_A : Complete designA := by
  intro c ok
  obtain ⟨c5, c6, c3, c9, c10, c12, c13, c14⟩ := common designA c ok
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  have c7 : c (point 7) = c (point 1) + c (point 6) := ok 8
  have c15 : c (point 15) = c (point 2) + c (point 13) := ok 9
  have c11 : c (point 11) = c (point 3) + c (point 8) := ok 10
  rw [c6] at c7
  rw [c13] at c15
  rw [c3] at c11
  refine ⟨coords c, fun a => ?_⟩
  obtain ⟨n, hn⟩ := every_point a
  have key : ∀ m : ℕ, ∀ h : support m ≠ ∅, a.val = support m →
      c (point m h) = ev a (coords c) → c a = ev a (coords c) := by
    intro m h e q
    have eq : a = point m h := Subtype.ext e
    rw [eq] at q ⊢
    exact q
  have ne : support n.val ≠ ∅ := hn ▸ a.property
  refine key n.val ne hn ?_
  rw [ev_point a _ n.val hn]
  fin_cases n
  · exact absurd (by decide +kernel : support 0 = ∅) ne
  all_goals
    simp (config := { decide := true }) only [coords, ite_true, ite_false,
      add_zero, zero_add, Matrix.cons_val]
  all_goals
    first
    | exact c3 | exact c5 | exact c6 | exact c9 | exact c10 | exact c12 | exact c13 | exact c14
    | (refine c7.trans ?_; ac_rfl)
    | (refine c11.trans ?_; ac_rfl)
    | (refine c15.trans ?_; ac_rfl)

/-- The table that flips the points 7 and 15 at once. -/
def flip (a : L (Fin 4)) : B := if a.val = support 7 ∨ a.val = support 15 then 1 else 0

theorem flip_parity : Parity designB flip := by
  unfold Parity
  decide +kernel

theorem incomplete_B : ¬ Complete designB := by
  intro h
  obtain ⟨v, hv⟩ := h flip flip_parity
  have zero : v = 0 := by
    funext i
    have q : ∀ i : Fin 4, flip (unitLabel i) = 0 := by decide +kernel
    exact (ev_unit i v).symm.trans ((hv _).symm.trans (q i))
  have bad := hv (point 7)
  rw [zero] at bad
  have one : flip (point 7) = 1 := by decide +kernel
  have nil : ev (point 7) (0 : V (Fin 4)) = 0 := by simp [ev]
  exact one_ne_zero (one.symm.trans (bad.trans nil))

theorem parity_B_form (c : L (Fin 4) → B) (ok : Parity designB c) :
    ∀ a, c a = ev a (coords c) + (c (point 7) - ev (point 7) (coords c)) * flip a := by
  obtain ⟨c5, c6, c3, c9, c10, c12, c13, c14⟩ := common designB c ok
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  have c15 : c (point 15) = c (point 7) + c (point 8) := ok 8
  have q11 : c (point 13) = c (point 6) + c (point 11) := ok 10
  have c11 : c (point 11) = c (point 1) + c (point 2) + c (point 8) := by
    rw [(solve _ _ _ q11).2, c13, c6]
    generalize c (point 1) = x
    generalize c (point 2) = y
    generalize c (point 4) = z
    generalize c (point 8) = w
    revert x y z w
    decide +kernel
  have e7 : ev (point 7) (coords c) = c (point 1) + c (point 2) + c (point 4) := by
    rw [ev_point (point 7) _ 7 rfl]
    simp (config := { decide := true }) only [coords, ite_true, ite_false,
      add_zero, Matrix.cons_val]
  intro a
  obtain ⟨n, hn⟩ := every_point a
  have ne : support n.val ≠ ∅ := hn ▸ a.property
  have ha : a = point n.val ne := Subtype.ext hn
  rw [e7, ha, ev_point (point n.val ne) _ n.val rfl]
  clear ha hn
  fin_cases n
  · exact absurd (by decide +kernel : support 0 = ∅) ne
  all_goals
    simp (config := { decide := true }) only [flip, point, ite_true, ite_false,
      add_zero, zero_add, mul_one, mul_zero, coords, Matrix.cons_val]
  all_goals
    first
    | exact c3 | exact c5 | exact c6 | exact c9 | exact c10 | exact c11 | exact c12 | exact c13
    | exact c14
    | exact (add_sub_cancel _ _).symm
    | (refine c15.trans ?_
       change c (point 7) + c (point 8) = c (point 1) + c (point 2) + c (point 4) + c (point 8) +
         (c (point 7) - (c (point 1) + c (point 2) + c (point 4)))
       ring)

theorem card_tables_A : Nat.card {c : L (Fin 4) → B // Parity designA c} = 16 := by
  let f : V (Fin 4) → {c : L (Fin 4) → B // Parity designA c} :=
    fun v => ⟨fun a => ev a v, fun d => (designA d).third v⟩
  have bij : Function.Bijective f := by
    constructor
    · intro u v h
      funext i
      have := congrFun (congrArg Subtype.val h) (unitLabel i)
      simpa [f] using this
    · intro c
      obtain ⟨v, hv⟩ := complete_A c.val c.property
      exact ⟨v, Subtype.ext (funext fun a => (hv a).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  decide +kernel

theorem card_tables_B : Nat.card {c : L (Fin 4) → B // Parity designB c} = 32 := by
  let f : V (Fin 4) × B → {c : L (Fin 4) → B // Parity designB c} :=
    fun p => ⟨fun a => ev a p.1 + p.2 * flip a, fun d => by
      have h1 := (designB d).third p.1
      have h2 := flip_parity d
      simp only [h1, h2, mul_add]
      exact add_add_add_comm _ _ _ _⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨u, s⟩ ⟨v, t⟩ h
      have val := congrFun (congrArg Subtype.val h)
      have q : ∀ i : Fin 4, flip (unitLabel i) = 0 := by decide +kernel
      have uv : u = v := by
        funext i
        have := val (unitLabel i)
        simpa [f, q] using this
      subst uv
      have := val (point 7)
      have one : flip (point 7) = 1 := by decide +kernel
      simp only [f, one, mul_one] at this
      exact congrArg (Prod.mk u) (add_left_cancel this)
    · intro c
      exact ⟨(coords c.val, c.val (point 7) - ev (point 7) (coords c.val)),
        Subtype.ext (funext fun a => (parity_B_form c.val c.property a).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, Nat.card_fun, Nat.card_zmod,
    Nat.card_fin]
  decide +kernel

theorem card_A : Nat.card {F : Rule (Fin 4) (Fin 11) // Natural designA F} = 16 :=
  (Nat.card_congr (naturalEquiv designA)).trans card_tables_A

theorem card_B : Nat.card {F : Rule (Fin 4) (Fin 11) // Natural designB F} = 32 :=
  (Nat.card_congr (naturalEquiv designB)).trans card_tables_B

/-- In dimension four, even the frequency of each point in eleven rows does not determine completeness. -/
theorem matched : ∃ P Q : Fin 11 → Plane (Fin 4),
    (∀ d e, rowSet P d = rowSet P e → d = e) ∧ (∀ d e, rowSet Q d = rowSet Q e → d = e) ∧
    (∀ x, frequency P x = frequency Q x) ∧ Reconstructs P ∧ ¬ Reconstructs Q :=
  ⟨designA, designB, distinct_rows.1, distinct_rows.2, same_frequency,
    (criterion _).mpr complete_A, fun h => incomplete_B ((criterion _).mp h)⟩

end Emparejados
