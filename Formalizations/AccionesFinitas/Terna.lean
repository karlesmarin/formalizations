/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Data.Fintype.Pi

/-!
# A ternary operation and its six failures

We show that B(x,y,z) commutes with injections and count the functions on three distinct labels, numbered by
input order, for which it fails to commute. A relabelling allows `Fin 3` as both source and target. The count
of 27 functions refers to these sizes only.
-/

@[expose] public section

namespace Terna

def branch {X : Type} [DecidableEq X] (x y z : X) : X :=
  if x = y then z else x

theorem injection {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {f : X → Y} (hf : Function.Injective f) (x y z : X) :
    f (branch x y z) = branch (f x) (f y) (f z) := by
  by_cases h : x = y
  · simp [branch, h]
  · have ne : f x ≠ f y := fun e => h (hf e)
    simp [branch, h, ne]

theorem six_failures :
    (Finset.univ : Finset (Fin 3 → Fin 3)).card = 27 ∧
    (Finset.univ.filter (fun f : Fin 3 → Fin 3 =>
      f (branch (0 : Fin 3) 1 2) ≠ branch (f 0) (f 1) (f 2))).card = 6 := by
  decide +kernel

end Terna
