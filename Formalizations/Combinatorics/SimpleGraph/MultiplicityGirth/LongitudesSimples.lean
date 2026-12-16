/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CinturaRaiz
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Longitudes de códigos de ciclos y orden de su representante conexo

Lengths b d recoge las longitudes de grafos simples finitos
de primer número de Betti b y cintura al menos d. Para b positivo
se conserva la longitud al identificar una raíz de cada componente
y se obtiene la restricción del número de aristas de un grafo simple
de orden m+1−b. En particular todo código de rango cuatro tiene al
menos ocho aristas. La relación entre rango, distancia y código usa
aquí la formulación gráfica. El testigo se trata por separado.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Forma general del paso al representante conexo, aplicada a la observación de redondeo.

## Main results

* `connected_size`: Representante conexo del mismo coste para b>0.
* `simple_size`: Restricción por el número de pares de vértices.
* `four_lower`: Toda longitud admisible de rango cuatro es al menos ocho.
-/

@[expose] public section

namespace Multiplicidad.Longitudes

open SimpleGraph Multiplicidad.Betti Multiplicidad.Conexion
open scoped ENat Classical

def Lengths (b d : Nat) : Set Nat := { m | ∃ (V : Type) (_ : Fintype V)
  (H : SimpleGraph V), betti H = b ∧ (d : ℕ∞) ≤ H.egirth ∧ Nat.card H.edgeSet = m }

noncomputable def L (b d : Nat) : Nat := sInf (Lengths b d)

variable {b d m : Nat}

theorem connected_size (hb : 0 < b) (h : m ∈ Lengths b d) :
    ∃ (V : Type) (_ : Fintype V) (J : SimpleGraph V), J.Connected ∧
      m+1 = Nat.card V+b ∧ (d : ℕ∞) ≤ J.egirth ∧ Nat.card J.edgeSet = m := by
  obtain ⟨V,fin,H,rank,gir,rfl⟩ := h
  let G := H.induce H.support
  have edges : Nat.card G.edgeSet = Nat.card H.edgeSet := by
    have e := card_edgeFinset_induce_support (G := H)
    rw [edgeFinset_card,edgeFinset_card] at e
    simpa only [Nat.card_eq_fintype_card,G] using e
  have low : (d : ℕ∞) ≤ G.egirth := gir.trans (Copy.induce H H.support).isContained.egirth_le
  have ex (c : G.ConnectedComponent) : ∃ v, G.connectedComponentMk v = c := Quot.exists_rep c
  let r (c : G.ConnectedComponent) := (ex c).choose
  have hr (c) : G.connectedComponentMk (r c) = c := (ex c).choose_spec
  let _ : Fintype (Join G r) := Fintype.ofFinite _
  refine ⟨Join G r,inferInstance,G.map (foldVertex G r),join_connected G r hr,?_,
    Multiplicidad.Conexion.join_girth G r low, (join_size G r).trans edges⟩
  change Nat.card H.edgeSet + Nat.card G.ConnectedComponent - Nat.card H.support = b at rank
  have h := join_card G r hr
  omega

theorem simple_size (hb : 0 < b) (h : m ∈ Lengths b d) :
    ∃ n, m+1 = n+b ∧ m ≤ n.choose 2 := by
  obtain ⟨V,fin,J,_,dim,_,eq⟩ := connected_size hb h
  refine ⟨Nat.card V,dim,?_⟩
  have le := card_edgeFinset_le_card_choose_two (G := J)
  rw [edgeFinset_card] at le
  rw [← eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact le

theorem four_lower (h : m ∈ Lengths 4 d) : 8 ≤ m := by
  obtain ⟨n,dim,le⟩ := simple_size (by decide) h
  by_contra! small
  have low : n ≤ 4 := by omega
  interval_cases n <;> norm_num [Nat.choose] at le <;> omega

end Multiplicidad.Longitudes
