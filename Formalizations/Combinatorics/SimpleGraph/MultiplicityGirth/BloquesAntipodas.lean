/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PuertosAntipodas
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Range

/-!
# Los dos órdenes recorren cada columna una sola vez

Para r≥2, se enumeran las columnas no nulas en orden creciente
o decreciente. La orientación de la columna depende de su paridad,
con el caso r=2 separado. El puerto inicial y el tramo final aportan
la columna cero. Se prueban las permutaciones de un mismo conjunto de
vértices sin repeticiones y su cardinalidad, para cualquier familia
de longitudes. La adyacencia exige hipótesis adicionales.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Forma explícita de los dos órdenes cíclicos del artículo, abiertos en la columna cero.

## Main results

* `board_nodup`: Las coordenadas no tienen repeticiones.
* `board_length`: La longitud total es la suma de las longitudes de columna más uno.
* `row_perm`: Cada recorrido es una permutación de la tabla de coordenadas.
-/

@[expose] public section

namespace Multiplicidad.Pareja

def column (L : Nat → Nat) (i : Nat) : List Site :=
  (List.range (L i+1)).map (fun j => (i,j))

def board (r : Nat) (L : Nat → Nat) : List Site :=
  (List.range r).flatMap (column L)

def towards (r : Nat) (red : Bool) (i : Nat) : Bool :=
  decide (i%2=0 ∨ (r=2 ∧ red=true))

def block (r : Nat) (L : Nat → Nat) (red : Bool) (i : Nat) : List Site :=
  if towards r red i then (column L i).reverse else column L i

def sequenceOf (r : Nat) (red : Bool) : List Nat :=
  let ids := (List.range (r-1)).map Nat.succ
  if red then ids.reverse else ids

def center (r : Nat) (L : Nat → Nat) (red : Bool) : List Site :=
  (sequenceOf r red).flatMap (block r L red)

def ending (L : Nat → Nat) : List Site :=
  ((List.range (L 0)).map (fun j => (0,j+1))).reverse

def row (r : Nat) (L : Nat → Nat) (red : Bool) : List Site :=
  (0,0) :: (center r L red ++ ending L)

variable {r i : Nat} {L : Nat → Nat}

theorem mem_column {v : Site} (h : v ∈ column L i) : v.1 = i := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem board_nodup (r : Nat) (L : Nat → Nat) : (board r L).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact List.nodup_range.map (fun x y h => congrArg Prod.snd h)
  · apply (List.nodup_range (n := r)).imp
    intro i j h x hx hy
    exact h ((mem_column hx).symm.trans (mem_column hy))

theorem board_length (r : Nat) (L : Nat → Nat) :
    (board r L).length = ∑ i ∈ Finset.range r, (L i+1) := by
  induction r with
  | zero => simp [board]
  | succ r ih =>
    unfold board at ih ⊢
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,
      Finset.sum_range_succ]
    simp [column]

theorem ending_perm (L : Nat → Nat) : ((0,0) :: ending L).Perm (column L 0) := by
  unfold column ending
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  exact List.Perm.cons _ (List.reverse_perm _)

theorem row_perm (hr : 2 ≤ r) (L : Nat → Nat) (red : Bool) :
    (row r L red).Perm (board r L) := by
  have eq : List.range r = 0 :: (List.range (r-1)).map Nat.succ := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ r by omega)]
    exact List.range_succ_eq_map
  have ids : (sequenceOf r red).Perm ((List.range (r-1)).map Nat.succ) := by
    cases red
    · exact .refl _
    · exact List.reverse_perm _
  have mid : (center r L red).Perm
      (((List.range (r-1)).map Nat.succ).flatMap (column L)) := by
    refine ids.flatMap (fun i _ => ?_)
    unfold block
    split
    · exact List.reverse_perm _
    · exact .refl _
  unfold row board
  rw [eq,List.flatMap_cons]
  refine (List.Perm.cons _ List.perm_append_comm).trans ?_
  exact (ending_perm L).append mid

end Multiplicidad.Pareja
