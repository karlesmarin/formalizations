/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Adyacencia18

/-!
# Una tapa y sus dos aristas de cierre en la unión efectiva

Se fijan dos elecciones de la semilla cuyo primer paso parte de 4.
En el segundo triple queda activo el brazo correspondiente, de forma
que el índice de inicio se conserva para todo t. Al deshacer la expansión
de la primera arista y aislar los pasos iniciales se recuperan, en una
elección, la cadena R₀ L₀, la tapa larga y L₁, y en la otra el paso R₀ L₁.
La relación utilizada exige presencia en un orden hamiltoniano concreto.
La contención de la unión en la red auxiliar por sí sola no bastaría.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Existencia de los lados del ciclo corto para todo t y cualquier parámetro u de la construcción.

## Main results

* `unweave_chain`: Extracción de todas las cadenas insertadas en una lista.
* `cap_start`: La primera sustitución contiene la trayectoria inicial seleccionada.
* `cap_edges`: La unión efectiva contiene la tapa y ambos pasos de cierre.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Semilla Multiplicidad.Pares Multiplicidad.Traza Point Site

def seen (t u : Nat) (x y : Point) : Prop := ∃ c, Uses x y (order c t u)

theorem seen_order (c : Choice) (t u : Nat) : (order c t u).IsChain (seen t u) :=
  chain_uses _ (fun _ _ h => ⟨c,h⟩)

theorem segment_first {V : Type} {R : V → V → Prop} {x y : V} {xs ys : List V}
    (h : (x :: (xs ++ ys)).IsChain R) (hy : ys.head? = some y) :
    (x :: (xs ++ [y])).IsChain R := by
  obtain ⟨zs,rfl⟩ := List.head?_eq_some_iff.mp hy
  exact h.prefix ⟨zs, by simp⟩

theorem unweave_chain {V A : Type} {R : V → V → Prop} (put : A → V)
    (pieces : A → A → List V) (xs : List A) (h : (weave put pieces xs).IsChain R) :
    xs.IsChain (fun x y => (put x :: (pieces x y ++ [put y])).IsChain R) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [weave] at h
      refine List.isChain_cons_cons.mpr ⟨segment_first h ?_,ih ?_⟩
      · exact (extreme put pieces (y::ys)).1
      · exact h.of_cons.right_of_append

def capChoice (a : Bool) : Choice := (false,if a then 1 else 0,1)

theorem first_lift (a : Bool) (t u : Nat) :
    (lifted 0 t u a true false).IsChain (seen t u) := by
  let c := capChoice a
  let y := target 0 false a
  have pair : ∃ zs, route c = 4 :: y :: zs := by
    cases a <;> exact ⟨_,rfl⟩
  obtain ⟨zs,eq⟩ := pair
  have h := seen_order c t u
  rw [order,eq,expand] at h
  have loc := segment_first h (show (expand old (stitch c t u) (y::zs)).head? = some (old y)
    from (endpoints _ _ _).1)
  have link : between (stitch c t u) 4 y = inside 0 t u a true false := by
    have q : edge 4 y = keyed c 0 false := by cases a <;> rfl
    unfold between
    rw [q,stitch_key]
    cases a
    · exact rfl
    · exact List.reverse_reverse _
  rw [link] at loc
  rw [lift_ends]
  exact loc

theorem cap_start (a : Bool) (t u : Nat) :
    (Pares.start a true false).IsChain (fun x y =>
      (label 0 t x :: (gap 0 u x y ++ [label 0 t y])).IsChain (seen t u)) := by
  have h := unweave_chain (label 0 t) (gap 0 u) (routes a true t false) (first_lift a t u)
  have idx : armIndex a true t false = false := by
    clear h
    induction t with
    | zero => rfl
    | succ t ih => simp [armIndex,turn,ih]
  rw [routes,idx] at h
  have part (n : Nat) : Pares.start a true false <:+: walkList a true n false := by
    induction n with
    | zero => exact List.infix_refl _
    | succ n ih =>
      rw [walkList]
      exact ih.trans ⟨_,_,rfl⟩
  exact h.infix (part _)

def capRow (t u : Nat) :=
  label 0 t (.right false 0) :: label 0 t (.left false 0) ::
    (cable u (.cap 0 false) ++ [label 0 t (.left false 1)])

theorem cap_edges (t u : Nat) :
    (capRow t u).IsChain (seen t u) ∧
    seen t u (label 0 t (.right false 0)) (label 0 t (.left false 1)) := by
  have low := cap_start false t u
  have high := cap_start true t u
  refine ⟨List.isChain_cons_cons.mpr ⟨?_,?_⟩,?_⟩
  · exact low.rel.rel
  · exact low.of_cons.rel
  · exact high.rel.rel

end Multiplicidad.Montaje
