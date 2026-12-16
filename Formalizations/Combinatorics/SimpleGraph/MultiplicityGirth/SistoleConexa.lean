/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CinturaRaiz
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AristasMinimas

/-!
# La cota sistólica de rango seis basta para grafos conexos

La única entrada sistólica de este paso es la desigualdad 3g ≤ m
para grafos simples finitos conexos de rango m + 1 − n = 6 y cintura
al menos g. Se descartan los vértices aislados y se identifica una
raíz por componente para obtener la misma conclusión en el grafo
original. No se demuestra la entrada conexa, que es la especialización
no ponderada de la tabla de Kennard, Wiemeler y Wilking, teorema B.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Forma conexa del caso requerido de la proposición sistólica. La desigualdad queda como premisa explícita.

## Main results

* `ConnectedSixLaw`: Caso conexo no ponderado de rango seis.
* `six_of_connected`: Extensión de la cota sistólica a grafos no necesariamente conexos.
-/

@[expose] public section

namespace Multiplicidad.Inferior

open SimpleGraph Multiplicidad.Betti Multiplicidad.Conexion
open scoped ENat Classical

def ConnectedSixLaw (g : Nat) : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V), H.Connected →
    Nat.card H.edgeSet + 1 = Nat.card V + 6 →
    (g : ℕ∞) ≤ H.egirth → 3*g ≤ Nat.card H.edgeSet

theorem six_of_connected {g : Nat} (sys : ConnectedSixLaw g) : SixLaw g := by
  intro V fin H rank gir
  let G := H.induce H.support
  have edges : Nat.card G.edgeSet = Nat.card H.edgeSet := by
    have e := card_edgeFinset_induce_support (G := H)
    rw [edgeFinset_card,edgeFinset_card] at e
    simpa only [Nat.card_eq_fintype_card,G] using e
  have low : (g : ℕ∞) ≤ G.egirth := gir.trans (Copy.induce H H.support).isContained.egirth_le
  have ex (c : G.ConnectedComponent) : ∃ v, G.connectedComponentMk v = c :=
    Quot.exists_rep c
  let r (c : G.ConnectedComponent) := (ex c).choose
  have hr (c) : G.connectedComponentMk (r c) = c := (ex c).choose_spec
  let _ : Fintype (Join G r) := Fintype.ofFinite _
  have dim : Nat.card (G.map (foldVertex G r)).edgeSet + 1 = Nat.card (Join G r) + 6 := by
    rw [join_size,edges]
    change Nat.card H.edgeSet + Nat.card G.ConnectedComponent - Nat.card H.support = 6 at rank
    have h := join_card G r hr
    omega
  rw [← edges,← join_size G r]
  exact sys _ _ (join_connected G r hr) dim (Multiplicidad.Conexion.join_girth G r low)

end Multiplicidad.Inferior
