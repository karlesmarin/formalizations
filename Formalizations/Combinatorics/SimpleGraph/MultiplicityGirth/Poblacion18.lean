/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Interior18

/-!
# Inventario de vértices por pareja de brazos y en el núcleo

Se enumeran las etiquetas que debe visitar una vez cada recorrido. Hay
16 vértices del núcleo y cinco enlaces antiguos. Cada una de las tres
parejas añade sus sitios nuevos, dos enlaces largos y dos transversales
por nivel. La enumeración es independiente de los bits de selección. Su
cardinal, al usar el menor alargamiento admisible, es la expresión del
artículo. Se cuentan interiores de enlaces, sin volver a contar extremos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Prueba para toda cintura natural en el modelo de etiquetas. La ausencia de duplicados y la comparación con los recorridos se tratan en lemas separados.

## Main results

* `site_inventory`: La lista de sitios nuevos produce la función de recuento de una pareja.
* `part_count`: La enumeración fija y la expansión local tienen idénticas multiplicidades.
* `population_length`: Longitud exacta de la enumeración de todas las etiquetas.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Semilla Multiplicidad.Pares Multiplicidad.Traza
open Multiplicidad.Pares.Site Point

def newSites (t : Nat) :=
  ((List.range (6*t+2)).map (left false) ++ (List.range (6*t+2)).map (left true)) ++
  ((List.range (6*t)).map (right false) ++ (List.range (6*t)).map (right true))

theorem count_range (m n : Nat) :
    (List.range n).count m = if m < n then 1 else 0 := by
  by_cases h : m < n
  · rw [List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr h), ite_eq_left h]
  · simp [List.count_eq_zero_of_not_mem (show m ∉ List.range n by simpa using h), h]

theorem site_inventory (t : Nat) (x : Site) : (newSites t).count x = activeSite t x := by
  have left_inj (i : Bool) : Function.Injective (left i) := fun _ _ h => (Site.left.inj h).2
  have right_inj (i : Bool) : Function.Injective (right i) := fun _ _ h => (Site.right.inj h).2
  cases x with
  | first i | left i _ | right i _ =>
    cases i <;>
      simp [newSites, List.count_map_of_injective _ _ (left_inj _),
        List.count_map_of_injective _ _ (right_inj _), activeSite,
        List.count_eq_zero_of_not_mem]

def crosses (k : Fin 3) (n g : Nat) := (List.range n).flatMap fun j =>
    cable g (.cross k false j) ++ cable g (.cross k true j)

def part (k : Fin 3) (t g : Nat) :=
  ((newSites t).map (aux k) ++ cable g (.cap k false) ++ cable g (.cap k true)) ++
    crosses k (6*t) g

def spine (g : Nat) := links.flatMap fun e => cable g (.base e)

def population (t g : Nat) :=
  (List.range 16).map old ++ spine g ++ part 0 t g ++ part 1 t g ++ part 2 t g

theorem crosses_count (k : Fin 3) (n g : Nat) (v : Point) :
    (crosses k n g).count v = through (onCross k g v) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold crosses at ih ⊢
    unfold through at ih ⊢
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.count_append, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, ih, onCross]

theorem part_count (k : Fin 3) (t g : Nat) (v : Point) :
    (part k t g).count v = visits k t g v := by
  have h : ((newSites t).map (aux k)).count v = ownSite k t v := by
    cases v with
    | old i | mid _ _ =>
      rw [List.count_eq_zero_of_not_mem (by simp)]
      rfl
    | aux h x =>
      by_cases eq : h = k
      · subst h
        rw [List.count_map_of_injective _ (aux k) (fun _ _ h => (Point.aux.inj h).2), site_inventory]
        simp [ownSite]
      · rw [List.count_eq_zero_of_not_mem (by simp [Ne.symm eq])]
        simp [ownSite, eq]
  simp only [part, List.count_append, h, crosses_count, visits, onCap]

theorem crosses_length (k : Fin 3) (n g : Nat) :
    (crosses k n g).length = n * (2 * (Orden.halfUp g + 2)) := by
  induction n with
  | zero => simp [crosses]
  | succ n ih =>
    have step : crosses k (n+1) g = crosses k n g ++
        (cable g (.cross k false n) ++ cable g (.cross k true n)) := by
      simp [crosses, List.range_succ]
    rw [step, List.length_append, ih, Nat.succ_mul n (2 * (Orden.halfUp g + 2))]
    simp only [cable, slots, List.length_append, List.length_map, List.length_range, Nat.two_mul]

theorem part_length (k : Fin 3) (t g : Nat) :
    (part k t g).length = 24*t + 4 + 2*(g-1) + (6*t)*(2*(Orden.halfUp g+2)) := by
  simp only [part, List.length_append, crosses_length, List.length_map,
    newSites, List.length_range, cable, slots]
  omega

theorem population_length (g : Nat) :
    (population ((g+15)/24) g).length = Orden.vertices g := by
  let t := (g+15)/24
  have base : (spine g).length = 5*(g-1) := by
    simp [spine, links, cable, slots]
    omega
  have elt : Orden.blocks g = 2+6*t := rfl
  have cancel : Orden.blocks g-2 = 6*t := by omega
  change (population t g).length = _
  rw [Orden.vertices, cancel, elt]
  simp only [population, List.length_append, List.length_map, List.length_range,
    base, part_length, Nat.mul_left_comm (6*t) 2, Nat.mul_assoc 6 (6*t)]
  omega

end Multiplicidad.Montaje
