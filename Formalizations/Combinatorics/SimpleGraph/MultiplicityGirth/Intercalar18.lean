/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Enlaces18
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Sustituir

/-!
# Inserción de los interiores de los enlaces en recorridos locales

Se conserva el orden de los extremos de cada salto y se permite que el
interior dependa de la orientación. El recuento en un vértice se descompone
en el de los sitios originales y la suma de las contribuciones de los pasos.
Se transportan los extremos y la adyacencia cuando la relación local se
cumple en cada segmento usado. La ausencia de repeticiones requiere además
los recuentos del modelo concreto y no es una hipótesis del transporte.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Lemas para expandir las listas de sitios de los brazos. Las inserciones son listas finitas y pueden ser vacías.

## Main results

* `insert_count`: Contribución de cada paso al recuento en el recorrido expandido.
* `insert_chain`: Transporte de la adyacencia a todos los segmentos.
* `peel_ends`: Descomposición de una ruta con extremos distintos.
-/

@[expose] public section

namespace Multiplicidad.Traza

open Multiplicidad.Pares
variable {A V : Type}

def weave (put : A → V) (pieces : A → A → List V) : List A → List V
  | [] => []
  | [x] => [put x]
  | x :: y :: zs => put x :: (pieces x y ++ weave put pieces (y::zs))

variable (put : A → V) (pieces : A → A → List V)

theorem extreme (xs : List A) :
    (weave put pieces xs).head? = xs.head?.map put ∧
    (weave put pieces xs).getLast? = xs.getLast?.map put := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons y ys =>
      refine ⟨rfl, ?_⟩
      have ex : ∃ v, (weave put pieces (y::ys)).getLast? = some v := by
        cases ys with
        | nil => exact ⟨put y,rfl⟩
        | cons z zs =>
          exact ⟨_,List.getLast?_eq_some_getLast (by simp [weave])⟩
      obtain ⟨v,hv⟩ := ex
      change ((put x :: pieces x y) ++ weave put pieces (y::ys)).getLast? =
        (y::ys).getLast?.map put
      rw [List.getLast?_append, hv, ← ih.2, hv]
      rfl

theorem insert_count [DecidableEq V] (xs : List A) (v : V) :
    (weave put pieces xs).count v = (xs.map put).count v +
    toll (fun x y => (pieces x y).count v) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [weave, toll]
    | cons y ys =>
      rw [weave, List.count_cons, List.count_append, ih, toll]
      simp only [List.count_cons, List.map_cons]
      omega

theorem insert_chain {R : V → V → Prop} {S : A → A → Prop} (xs : List A)
    (hx : xs.IsChain S)
    (step : ∀ x ∈ xs, ∀ y ∈ xs, S x y → (put x :: (pieces x y ++ [put y])).IsChain R) :
    (weave put pieces xs).IsChain R := by
  induction xs with
  | nil => simp [weave]
  | cons x xs ih =>
    cases xs with
    | nil => simp [weave]
    | cons y ys =>
      obtain ⟨hxy,hy⟩ := List.isChain_cons_cons.mp hx
      have rest := ih hy (fun u hu v hv => step u (List.mem_cons_of_mem _ hu)
        v (List.mem_cons_of_mem _ hv))
      have bridge : ((put x :: pieces x y) ++ [put y]).IsChain R :=
        step x (by simp) y (by simp) hxy
      rw [weave]
      change ((put x :: pieces x y) ++ weave put pieces (y::ys)).IsChain R
      cases he : weave put pieces (y::ys) with
      | nil =>
        have bad := (extreme put pieces (y::ys)).1
        rw [he] at bad
        contradiction
      | cons z zs =>
        have eq := (extreme put pieces (y::ys)).1
        rw [he] at eq
        have ez : z = put y := Option.some.inj eq
        subst z
        rw [he] at rest
        exact joint bridge rest

def inner (l : List V) : List V := l.tail.dropLast

theorem peel_ends {l : List V} {x y : V} (hd : l.head? = some x)
    (last : l.getLast? = some y) (hne : x ≠ y) :
    l = x :: (inner l ++ [y]) := by
  obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp hd
  cases xs with
  | nil => exact (hne (Option.some.inj last)).elim
  | cons b ys =>
    have h : (b::ys).getLast? = some y := last
    obtain ⟨ws, hw⟩ := List.getLast?_eq_some_iff.mp h
    rw [hw]
    simp [inner]

end Multiplicidad.Traza
