/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EstrellasSistole
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RangoUnion

/-!
# Topes de tamaño para las estrellas de grado al menos tres

En un grafo simple de rango positivo con todos los vértices activos de grado al menos tres hay como máximo 2b−2 vértices activos y 3b−3 aristas. El rango se lee a partir del cardinal del código binario de etiquetas. La fórmula incluye grafos con varias componentes y permite vértices aislados.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Estos son los topes usados en la especialización de los recuentos de Kennard, Wiemeler y Wilking a los rangos tres y seis. No se presupone que el grafo sea conexo.

## Main results

* `read_rank`: Lectura del rango de un grafo simple etiquetado
* `rank_support`: Cota del número de aristas a través de rango y soporte
* `dense_size`: Cotas del número de vértices activos y de aristas
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Betti
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E} {b : Nat}

def Dense (G : Multi V E) := ∀ v ∈ active G, 3 ≤ (star G v).card

def Cubic (G : Multi V E) := ∀ v ∈ active G, (star G v).card = 3

theorem Cubic.dense (h : Cubic G) : Dense G :=
  fun v hv => (h v hv).ge

theorem read_rank (hs : Simple G) (rank : Nat.card (Words G) = 2^b) :
    betti (readGraph G) = b :=
  Nat.pow_right_injective (by decide : 2 ≤ 2) ((read_count hs).symm.trans rank)

theorem rank_support (hs : Simple G) (rank : Nat.card (Words G) = 2^b) (hb : 0 < b) :
    Nat.card E + 1 ≤ b + (active G).card := by
  let H := readGraph G
  have r : betti H = b := read_rank hs rank
  have big := hb.trans_le (r.ge.trans (Inferior.rank_le_edges H))
  rw [read_size hs] at big
  obtain ⟨i⟩ := (Nat.card_pos_iff.mp big).1
  have pos := Finset.card_pos.mpr (show (active G).Nonempty from
    ⟨G.src i,touched (left_star G i)⟩)
  rw [← active_card hs] at pos
  let _ : Nonempty H.support := (Nat.card_pos_iff.mp pos).1
  have cc := Nat.card_pos (α := (H.induce H.support).ConnectedComponent)
  rw [← active_card hs,← read_size hs]
  change Nat.card H.edgeSet + 1 ≤ b + Nat.card H.support
  unfold betti at r
  omega

theorem dense_size (hs : Simple G) (rank : Nat.card (Words G) = 2^b) (hb : 0 < b)
    (h : Dense G) : (active G).card ≤ 2*b-2 ∧ Nat.card E ≤ 3*b-3 := by
  have low : (∑ _v ∈ active G, (3 : Nat)) ≤ ∑ v ∈ active G, (star G v).card :=
    Finset.sum_le_sum h
  rw [Finset.sum_const,smul_eq_mul,sum_valence hs] at low
  have r := rank_support hs rank hb
  omega

end

end Multiplicidad.KWW
