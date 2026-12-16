/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TramosCamino
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DatosInferiores

/-!
# Realización del recuento en una familia de caminos

Para cualquier familia de caminos hamiltonianos de extremos fijos y
cualquier fila elegida se construye una familia finita de tramos del
tamaño indicado por stretches. Se prueba que cada arista de cada tramo
pertenece a todas las filas, los tramos son disjuntos y la desigualdad
del orden incluye los dos extremos posibles. Se usa una cota para la
longitud total, sin identificar por separado las dos colas terminales.
La construcción sigue siendo válida con cero tramos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Enlace geométrico del recuento de cuotas con los datos para empaquetar.

## Main results

* `strip_in_path`: Cada arista de un tramo pertenece al camino de partida.
* `realise_stretches`: Existencia de los tramos comunes con su recuento, longitud y disjunción.
-/

@[expose] public section

namespace Multiplicidad.Tramos

open SimpleGraph Multiplicidad.Betti Multiplicidad.Cuota Multiplicidad.Inferior
open scoped Classical
noncomputable section

variable {V ι : Type} [DecidableEq V] {G H : SimpleGraph V} {u v : V}

theorem strip_in_path {p : G.Walk u v} (hp : p.IsPath) (a : free p H) :
    (makeStrip hp a).body ⊆ p.edges.toFinset := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  exact List.mem_toFinset.mpr (p.mk_mem_edges_iff_exists.mpr ⟨i,gap_limit a.property hi,rfl⟩)

theorem realise_stretches [Fintype V] (p : ι → G.Walk u v)
    (hp : ∀ i, (p i).IsHamiltonian) (i : ι) :
    let S := routeSets p
    let H := variableGraph S
    ∃ (I : Type) (_ : Fintype I) (R : I → Strip G H),
      Fintype.card I = stretches S i ∧
      (∀ a b, a ≠ b → Disjoint (R a).body (R b).body) ∧
      (∀ a j, (R a).body ⊆ S j) ∧
      Nat.card H.support + (∑ a, (R a).body.card) ≤ Nat.card V + stretches S i := by
  intro S H
  let I := free (p i) H
  let R (a : I) := makeStrip (hp i).isPath a
  have count : I.card = stretches S i := free_count H (hp i)
  refine ⟨I,inferInstance,R,?_,fun _ _ h => strip_disjoint (hp i).isPath h,?_,?_⟩
  · rw [Fintype.card_coe]
    exact count
  · intro a j e he
    have old : e ∈ S i := strip_in_path (hp i).isPath a he
    have outside : e ∉ edges H := fun h => (R a).outside e he (mem_edges.mp h)
    have h : e ∈ S i \ edges H := Finset.mem_sdiff.mpr ⟨old,outside⟩
    rw [show H = variableGraph S from rfl,common S (route_sets_le p) i j] at h
    exact (Finset.mem_sdiff.mp h).1
  · rw [← count]
    exact strip_total H (hp i)

end

end Multiplicidad.Tramos
