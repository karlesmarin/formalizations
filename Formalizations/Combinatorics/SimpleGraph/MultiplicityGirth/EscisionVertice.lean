/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ContraerCero
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParidadSubdivision

/-!
# Escisión de un vértice e incidencia de la contracción inversa

Se desdobla un vértice trasladando al nuevo vértice un conjunto elegido de incidencias y añadiendo una arista entre ambos. Al contraer esa arista se recuperan las evaluaciones de incidencia del grafo inicial. Una palabra válida del grafo escindido se proyecta en una palabra válida inicial.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Esta parte del lema 2.2 de Kennard, Wiemeler y Wilking no depende de la elección de las incidencias trasladadas. Se conserva libertad para elegirlas al controlar los grados.

## Main results

* `merge_end`: La contracción devuelve cada extremo a su posición inicial
* `undo_test`: Las evaluaciones de incidencia coinciden al deshacer la escisión
* `undo_valid`: Equivalencia de paridad entre el grafo inicial y el recontraído
* `project_valid`: Proyección de cada palabra sobre las etiquetas iniciales
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision
open scoped Classical
noncomputable section

variable {V E : Type}

def moveEnd (v : V) (A : Finset E) (i : E) (x : V) : Option V :=
  if i ∈ A ∧ x = v then none else some x

def expand (G : Multi V E) (v : V) (A : Finset E) : Multi (Option V) (Option E) where
  src
    | none => some v
    | some i => moveEnd v A i (G.src i)
  dst
    | none => none
    | some i => moveEnd v A i (G.dst i)

theorem fresh (G : Multi V E) (v : V) (A : Finset E) :
    (expand G v A).src none ≠ (expand G v A).dst none :=
  Option.some_ne_none _

theorem merge_end (v : V) (A : Finset E) (i : E) (x : V) :
    merge (some v) none (moveEnd v A i x) = some x := by
  by_cases h : i ∈ A ∧ x = v
  · simp [moveEnd,h,merge]
  simp [moveEnd,h,merge]

variable [Fintype E] {G : Multi V E} {v : V} {A : Finset E}

theorem undo_test (G : Multi V E) (v : V) (A : Finset E)
    (x : Option E → ZMod 2) (f : Option V → ZMod 2) :
    test (expand G v A) x (fun t => f (merge (some v) none t)) =
      test G (forget x) (forget f) := by
  rw [test,Fintype.sum_option,test]
  have zero := merge_col (expand G v A) none f
  change col (expand G v A) (fun t => f (merge (some v) none t)) none = 0 at zero
  rw [zero,mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  simp only [col,expand,merge_end,forget]

theorem undo_valid (G : Multi V E) (v : V) (A : Finset E) (x : Option E → ZMod 2) :
    (∀ f : Option V → ZMod 2, test (expand G v A) x (fun t => f (merge (some v) none t)) = 0) ↔ Valid G (forget x) := by
  constructor
  · intro h f
    let g (t : Option V) := Option.elim t 0 f
    have eq := h g
    rw [undo_test] at eq
    exact eq
  intro h f
  rw [undo_test]
  exact h _

theorem project_valid {x : Option E → ZMod 2} (hx : Valid (expand G v A) x) :
    Valid G (forget x) :=
  (undo_valid G v A x).mp (fun _ => hx _)

end

end Multiplicidad.KWW
