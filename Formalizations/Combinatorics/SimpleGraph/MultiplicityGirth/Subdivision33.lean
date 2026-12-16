/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParSaturado

/-!
# Una subdivisión explícita de K₃,₃ en el grafo variable

La subdivisión se da mediante nueve caminos simples con dos ternas de
polos distintos e interiores privados. Se demuestra que sus aristas son
disjuntas y se identifican sus aristas extremas. Este módulo supone
explícitamente que la subdivisión se ha dado. No contiene el teorema
de Kuratowski ni una construcción de esa subdivisión a partir de la
no planitud de un grafo de rango cinco.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Primer paso para aplicar la tabla firmada del artículo a caminos propios de Mathlib.

## Main results

* `Grid.private_edge`: Una arista no pertenece a dos caminos de índices distintos.
* `Grid.first_mem`: La arista inicial pertenece a la cadena indicada y toca su polo.
* `Grid.last_mem`: Análogo para la arista del polo derecho.
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open SimpleGraph Multiplicidad.Cuota
open scoped Classical
noncomputable section

variable {V : Type} {H : SimpleGraph V}

structure Grid (H : SimpleGraph V) where
  left : Fin 3 → V
  right : Fin 3 → V
  way : (i j : Fin 3) → H.Walk (left i) (right j)
  simple : ∀ i j, (way i j).IsPath
  distinct : ∀ i j, left i ≠ right j
  left_only : ∀ i j a, left a ∈ (way i j).support → a = i
  right_only : ∀ i j b, right b ∈ (way i j).support → b = j
  private_inside : ∀ i j k l x, x ∈ (way i j).support → x ∈ (way k l).support →
    x ≠ left i → x ≠ right j → i = k ∧ j = l

theorem Grid.private_edge (D : Grid H) {e : Sym2 V} {i j k l : Fin 3}
    (a : e ∈ (D.way i j).edges) (b : e ∈ (D.way k l).edges) :
    i = k ∧ j = l := by
  induction e using Sym2.ind with
  | _ x y =>
    have ne := ((D.way i j).adj_of_mem_edges a).ne
    have xi := (D.way i j).fst_mem_support_of_mem_edges a
    have yi := (D.way i j).snd_mem_support_of_mem_edges a
    have xk := (D.way k l).fst_mem_support_of_mem_edges b
    have yk := (D.way k l).snd_mem_support_of_mem_edges b
    by_cases xl : x = D.left i
    · by_cases yr : y = D.right j
      · exact ⟨D.left_only k l i (xl ▸ xk),D.right_only k l j (yr ▸ yk)⟩
      · exact D.private_inside i j k l y yi yk (fun eq => ne (xl.trans eq.symm)) yr
    by_cases xr : x = D.right j
    · by_cases yl : y = D.left i
      · exact ⟨D.left_only k l i (yl ▸ yk),D.right_only k l j (xr ▸ xk)⟩
      · exact D.private_inside i j k l y yi yk yl (fun eq => ne (xr.trans eq.symm))
    exact D.private_inside i j k l x xi xk xl xr

variable [DecidableEq V]

def Grid.line (D : Grid H) (i j : Fin 3) := (D.way i j).edges.toFinset

def Grid.used (D : Grid H) :=
  Finset.univ.biUnion (fun i => Finset.univ.biUnion (D.line i))

theorem Grid.mem_used (D : Grid H) (e : Sym2 V) :
    e ∈ D.used ↔ ∃ i j, e ∈ D.line i j := by simp [Grid.used]

theorem Grid.at_pole (D : Grid H) (i j : Fin 3) (x : V)
    (endpt : x = D.left i ∨ x = D.right j) :
    ∃! e, e ∈ D.line i j ∧ x ∈ e := by
  have degree := trail_degree (D.way i j) (D.simple i j).isTrail.edges_nodup x
  have occurs : x ∈ (D.way i j).support := by
    rcases endpt with rfl|rfl
    · exact Walk.start_mem_support _
    · exact Walk.end_mem_support _
  have cnt := List.count_pos_iff.mpr occurs
  have cap := List.nodup_iff_count_le_one.mp (D.simple i j).support_nodup x
  have one : (Cuota.star (D.line i j) x).card = 1 := by
    change hits (D.way i j).edges.toFinset x = 1
    have ne := D.distinct i j
    rcases endpt with rfl|rfl <;> simp [mark,ne,Ne.symm ne] at degree <;> omega
  simpa only [Cuota.star,Finset.mem_filter] using Finset.card_eq_one_iff_existsUnique.mp one

def Grid.first (D : Grid H) (i j : Fin 3) :=
  (D.at_pole i j (D.left i) (Or.inl rfl)).choose

def Grid.last (D : Grid H) (i j : Fin 3) :=
  (D.at_pole i j (D.right j) (Or.inr rfl)).choose

theorem Grid.first_mem (D : Grid H) (i j : Fin 3) :
    D.first i j ∈ D.line i j ∧ D.left i ∈ D.first i j :=
  (D.at_pole i j (D.left i) (Or.inl rfl)).choose_spec.1

theorem Grid.last_mem (D : Grid H) (i j : Fin 3) :
    D.last i j ∈ D.line i j ∧ D.right j ∈ D.last i j :=
  (D.at_pole i j (D.right j) (Or.inr rfl)).choose_spec.1

theorem Grid.unique_line (D : Grid H) {e : Sym2 V} {i j k l : Fin 3}
    (a : e ∈ D.line i j) (b : e ∈ D.line k l) : i = k ∧ j = l :=
  D.private_edge (List.mem_toFinset.mp a) (List.mem_toFinset.mp b)

theorem Grid.first_inj (D : Grid H) (i : Fin 3) : Function.Injective (D.first i) := by
  intro j l eq
  have h := (D.first_mem i j).1
  rw [eq] at h
  exact (D.unique_line h (D.first_mem i l).1).2

theorem Grid.last_inj (D : Grid H) (j : Fin 3) : Function.Injective (fun i => D.last i j) := by
  intro i k eq
  have h := (D.last_mem i j).1
  change D.last i j = D.last k j at eq
  rw [eq] at h
  exact (D.unique_line h (D.last_mem k j).1).1

end

end Multiplicidad.Subdivision
