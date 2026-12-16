/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Subdivision33

/-!
# Cuatro rectángulos independientes en la subdivisión de K₃,₃

Con el tercer polo izquierdo y el tercero derecho como referencias,
cada par de índices de la submatriz 2 por 2 determina un rectángulo.
Sus cuatro cadenas tienen frontera total nula módulo dos. Las dieciséis
diferencias simétricas de esos rectángulos se distinguen mediante las
primeras aristas de las cuatro cadenas iniciales. Se construyen
subconjuntos pares del grafo, sin requerir que sean selecciones admisibles.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Realización explícita de los dieciséis cambios interiores usados para acotar la imagen exterior.

## Main results

* `Grid.rectangle_even`: La suma de las cuatro cadenas es par.
* `Grid.flip_even`: Cada selección de rectángulos es un conjunto par de la subdivisión.
* `Grid.flip_inj`: Las primeras aristas permiten leer los cuatro bits independientes.
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open SimpleGraph Multiplicidad.Betti Multiplicidad.Cuota
open Multiplicidad.Saturacion Multiplicidad.Paridad
open scoped symmDiff Classical
noncomputable section

variable {V : Type} [DecidableEq V] {H : SimpleGraph V}

theorem Grid.anchor (D : Grid H) (i j k l : Fin 3) :
    D.first i j ∈ D.line k l ↔ i = k ∧ j = l := by
  constructor
  · exact D.unique_line (D.first_mem i j).1
  · rintro ⟨rfl,rfl⟩
    exact (D.first_mem i j).1

def Grid.rectangle (D : Grid H) (i j : Fin 3) :=
  (D.line i j ∆ D.line i 2) ∆ (D.line 2 j ∆ D.line 2 2)

theorem Grid.rectangle_even (D : Grid H) (i j : Fin 3) :
    EvenEdges (D.rectangle i j) := by
  intro x
  have bound (a b : Fin 3) : (∑ e ∈ D.line a b, pulse x e) =
      point x (D.left a) + point x (D.right b) :=
    trail_parity _ (D.simple a b).isTrail.edges_nodup x
  have pair (a : Fin 3) :
      (∑ e ∈ D.line a j ∆ D.line a 2, pulse x e) = point x (D.right j) + point x (D.right 2) := by
    rw [pulse_add,bound,bound,add_add_add_comm,ZModModule.add_self,zero_add]
  rw [Grid.rectangle,pulse_add,pair,pair,ZModModule.add_self]

theorem Grid.rectangle_sub (D : Grid H) (i j : Fin 3) : D.rectangle i j ⊆ D.used := by
  have sub (a b : Fin 3) : D.line a b ⊆ D.used :=
    fun e he => (D.mem_used e).mpr ⟨a,b,he⟩
  have part (a : Fin 3) : D.line a j ∆ D.line a 2 ⊆ D.used :=
    Finset.symmDiff_subset_union.trans (Finset.union_subset (sub a j) (sub a 2))
  exact Finset.symmDiff_subset_union.trans (Finset.union_subset (part i) (part 2))

abbrev Four := Bool × Bool × Bool × Bool

def Grid.pick (D : Grid H) (i j : Fin 3) (z : Bool) :=
  if z then D.rectangle i j else ∅

def Grid.flip (D : Grid H) (c : Four) :=
  (D.pick 0 0 c.1 ∆ D.pick 0 1 c.2.1) ∆ (D.pick 1 0 c.2.2.1 ∆ D.pick 1 1 c.2.2.2)

theorem Grid.flip_even (D : Grid H) (c : Four) : D.flip c ∈ evens D.used := by
  have sel (a b : Fin 3) (z : Bool) : D.pick a b z ∈ evens D.used := by
    cases z
    · exact mem_evens.mpr ⟨Finset.empty_subset _,fun _ => Finset.sum_empty⟩
    · exact mem_evens.mpr ⟨D.rectangle_sub a b,D.rectangle_even a b⟩
  have add : ∀ A ∈ evens D.used, ∀ B ∈ evens D.used, A ∆ B ∈ evens D.used := by
    intro A ha B hb
    obtain ⟨sa,ea⟩ := mem_evens.mp ha
    obtain ⟨sb,eb⟩ := mem_evens.mp hb
    exact mem_evens.mpr ⟨Finset.symmDiff_subset_union.trans (Finset.union_subset sa sb),
      even_diff ea eb⟩
  exact add _ (add _ (sel 0 0 c.1) _ (sel 0 1 c.2.1)) _
    (add _ (sel 1 0 c.2.2.1) _ (sel 1 1 c.2.2.2))

theorem Grid.flip_inj (D : Grid H) : Function.Injective D.flip := by
  have read (c : Four) :
      (D.first 0 0 ∈ D.flip c ↔ c.1 = true) ∧
      (D.first 0 1 ∈ D.flip c ↔ c.2.1 = true) ∧
      (D.first 1 0 ∈ D.flip c ↔ c.2.2.1 = true) ∧
      (D.first 1 1 ∈ D.flip c ↔ c.2.2.2 = true) := by
    have of_pick (a b i j : Fin 3) (z : Bool) :
        D.first a b ∈ D.pick i j z ↔ z = true ∧ D.first a b ∈ D.rectangle i j := by
      cases z <;> simp [Grid.pick]
    simp [Grid.flip, Finset.mem_symmDiff, of_pick, Grid.rectangle, D.anchor]
  intro c d h
  have rc := read c
  rw [h] at rc
  have rd := read d
  have bit : ∀ x y : Bool, (x = true ↔ y = true) → x = y := by decide
  exact Prod.ext (bit _ _ (rc.1.symm.trans rd.1))
    (Prod.ext (bit _ _ (rc.2.1.symm.trans rd.2.1))
      (Prod.ext (bit _ _ (rc.2.2.1.symm.trans rd.2.2.1))
        (bit _ _ (rc.2.2.2.symm.trans rd.2.2.2))))

end

end Multiplicidad.Subdivision
