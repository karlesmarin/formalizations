/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Semilla18
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.OrdenDeCamino
public import Mathlib.Data.List.Chain

/-!
# Sustitución simultánea de aristas de una lista de vértices

Cada arista no orientada tiene una lista de vértices interiores. Se invierte
esa lista al recorrer el segmento en sentido contrario. Se prueban las fórmulas
de multiplicidad, de adyacencia y de extremos después de la sustitución.
Cuando la proyección borra los interiores, se recupera la lista original. El
argumento de multiplicidades no presupone que los interiores sean distintos,
de modo que también comprueba cuándo hay repeticiones.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Lemas de ensamblaje para el núcleo con dieciocho rutas. La legalidad de los segmentos y la disjunción en cada aplicación se comprueban por separado.

## Main results

* `expand_count`: Fórmula exacta de multiplicidad después de subdividir.
* `expand_chain`: Los pasos locales permitidos se mantienen al unir los segmentos.
* `recover`: La proyección borra las subdivisiones y recupera la lista de entrada.
* `different`: Cada orden de entrada se distingue por aristas en la expansión simple.
-/

@[expose] public section

namespace Multiplicidad.Traza

open Multiplicidad.Semilla

variable {V : Type}

/-- Los interiores se dan en el sentido de menor a mayor etiqueta. -/
def between (mid : Edge → List V) (x y : Nat) :=
  if x ≤ y then mid (edge x y) else (mid (edge x y)).reverse

def expand (put : Nat → V) (mid : Edge → List V) : List Nat → List V
  | [] => []
  | [x] => [put x]
  | x :: y :: zs => put x :: (between mid x y ++ expand put mid (y::zs))

def segment (put : Nat → V) (mid : Edge → List V) (e : Edge) : List V :=
  put e.1 :: (mid e ++ [put e.2])

variable (put : Nat → V) (mid : Edge → List V)

theorem edges_step (x y : Nat) (zs : List Nat) :
    edges (x::y::zs) = edge x y :: edges (y::zs) := rfl

theorem endpoints (xs : List Nat) :
    (expand put mid xs).head? = xs.head?.map put ∧
    (expand put mid xs).getLast? = xs.getLast?.map put := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons y ys =>
      refine ⟨rfl, ?_⟩
      have ex : ∃ v, (expand put mid (y::ys)).getLast? = some v := by
        cases ys with
        | nil => exact ⟨put y,rfl⟩
        | cons z zs =>
          exact ⟨_,List.getLast?_eq_some_getLast (by simp [expand])⟩
      obtain ⟨v,hv⟩ := ex
      change ((put x :: between mid x y) ++ expand put mid (y::ys)).getLast? =
        (y::ys).getLast?.map put
      rw [List.getLast?_append, hv, ← ih.2, hv]
      rfl

theorem expand_count [DecidableEq V] (xs : List Nat) (v : V) :
    (expand put mid xs).count v = (xs.map put).count v +
    ((edges xs).map (fun e => (mid e).count v)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [expand, edges]
    | cons y ys =>
      have h : (between mid x y).count v = (mid (edge x y)).count v := by
        unfold between
        split <;> simp
      rw [expand, List.count_cons, List.count_append, ih, h, edges_step]
      simp only [List.count_cons, List.map_cons, List.sum_cons]
      omega

theorem recover (drop : V → Option Nat) (old : ∀ i, drop (put i) = some i) (xs : List Nat)
    (fresh : ∀ e ∈ edges xs, (mid e).filterMap drop = []) :
    (expand put mid xs).filterMap drop = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [expand, old]
    | cons y ys =>
      rw [edges_step] at fresh
      have loc := fresh (edge x y) (by simp)
      have del : (between mid x y).filterMap drop = [] := by
        unfold between
        split <;> simp [loc, List.filterMap_reverse]
      have rest := ih (fun e he => fresh e (List.mem_cons_of_mem _ he))
      simp only [expand, List.filterMap_cons, old, List.filterMap_append, del, rest, List.nil_append]

theorem joint {R : V → V → Prop} {l t : List V} {x : V}
    (a : (l ++ [x]).IsChain R) (b : (x::t).IsChain R) : (l ++ x::t).IsChain R := by
  cases t with
  | nil => exact a
  | cons y ys => exact List.isChain_append_cons_cons.mpr ⟨a,List.isChain_cons_cons.mp b⟩

theorem expand_chain {R : V → V → Prop} (sym : ∀ {u v}, R u v → R v u)
    (xs : List Nat) (h : ∀ e ∈ edges xs, (segment put mid e).IsChain R) :
    (expand put mid xs).IsChain R := by
  induction xs with
  | nil => simp [expand]
  | cons x xs ih =>
    cases xs with
    | nil => simp [expand]
    | cons y ys =>
      rw [edges_step] at h
      have loc := h (edge x y) (by simp)
      have bridge : ((put x :: between mid x y) ++ [put y]).IsChain R := by
        by_cases le : x ≤ y
        · simpa [between, segment, edge, Nat.min_eq_left le, Nat.max_eq_right le, le] using loc
        · have rev : (segment put mid (edge x y)).reverse.IsChain R :=
            List.isChain_reverse.mpr (loc.imp (fun _ _ h' => sym h'))
          have lt := Nat.le_of_not_ge le
          simpa [between, segment, edge, Nat.min_eq_right lt, Nat.max_eq_left lt, le] using rev
      have rest := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      rw [expand]
      change ((put x :: between mid x y) ++ expand put mid (y::ys)).IsChain R
      cases he : expand put mid (y::ys) with
      | nil =>
        have bad := (endpoints put mid (y::ys)).1
        rw [he] at bad
        contradiction
      | cons z zs =>
        have eq := (endpoints put mid (y::ys)).1
        rw [he] at eq
        have ez : z = put y := Option.some.inj eq
        subst z
        rw [he] at rest
        exact joint bridge rest

theorem different {xs ys : List Nat} (a b : Edge → List V)
    (drop : V → Option Nat) (old : ∀ i, drop (put i) = some i)
    (hx : (expand put a xs).Nodup) (hy : (expand put b ys).Nodup)
    (head : xs.head? = ys.head?)
    (fx : ∀ e ∈ edges xs, (a e).filterMap drop = [])
    (fy : ∀ e ∈ edges ys, (b e).filterMap drop = [])
    (same : ∀ u v, Uses u v (expand put a xs) ↔ Uses u v (expand put b ys)) : xs = ys := by
  have hd : (expand put a xs).head? = (expand put b ys).head? := by
    rw [(endpoints put a xs).1, (endpoints put b ys).1, head]
  have ord := unique_order hx hy hd same
  rw [← recover put a drop old xs fx, ord, recover put b drop old ys fy]

end Multiplicidad.Traza
