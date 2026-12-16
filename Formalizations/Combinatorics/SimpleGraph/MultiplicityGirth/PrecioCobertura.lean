/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LeerCircuitos

/-!
# Cota métrica certificada en las hojas cúbicas

Cuando una lista de recorridos es aceptada, cada uno cuesta al menos d y cada arista se usa a lo sumo q veces. El doble recuento da la desigualdad r·d ≤ s·m para toda realización del patrón en un grafo simple de distancia d, si q es positivo y la lista tiene al menos r·q/s entradas. La verificación de una tabla completa de hojas suministra la base del ascenso por ramas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. El criterio vale con longitudes naturales arbitrarias, sin presuponer conectividad, y no confía en el resolvedor de programación entera.

## Main results

* `sum_word_cost`: Cota inferior de la suma por recorridos.
* `pack_price`: Cota métrica de una cobertura válida.
* `leaf_table`: Validez de todas las entradas de una tabla de hojas aceptada.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

open Multiplicidad.Subdivision Multiplicidad.KWW Multiplicidad.Nucleos
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Multi V E} {w : E → Nat}
variable {a d q r s : Nat} {f : Nat → V} {read : Nat → E} {ws : List Nat}

def masks (ws : List Nat) := ws.map (fun x => marks (circuit x))

theorem sum_word_cost (hr : Reads G a f read) (hw : Distance G d w)
    (ok : ws.all (circuitOK a) = true) :
    ws.length*d ≤ ∑ e ∈ marked a, uses e (masks ws) * w (read e) := by
  induction ws with
  | nil => simp [masks,uses]
  | cons z zs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have low := one_word_cost hr hw ok.1
    have eq : (circuit z).toFinset = (marked a).filter (fun e => (marks (circuit z)).testBit e = true) := by
      ext e
      rw [Finset.mem_filter,marks_hit,List.mem_toFinset,marked_iff]
      exact ⟨fun he => ⟨(circuit_data ok.1).2.2 _ he,he⟩,And.right⟩
    rw [eq,Finset.sum_filter] at low
    have bound := Nat.add_le_add low (ih ok.2)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    simp only [masks,List.map_cons,uses,Nat.add_mul,Finset.sum_add_distrib,unitAt,
      ite_mul,one_mul,zero_mul]
    exact bound

theorem pack_price (hr : Reads G a f read) (hw : Distance G d w)
    (ok : packOK r s a q ws = true) : r*d ≤ s*cost w := by
  simp only [packOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  have cap (i : Nat) : uses i (masks ws) ≤ q := by
    have lo := allocate_bound i _ _ ok.2
    rw [List.length_replicate] at lo
    exact (Nat.le_add_right _ _).trans lo
  have high : (∑ e ∈ marked a, uses e (masks ws) * w (read e)) ≤
      ∑ e ∈ marked a, q * w (read e) :=
    Finset.sum_le_sum (fun e _ => Nat.mul_le_mul_right _ (cap e))
  rw [← Finset.mul_sum,← Finset.sum_image hr.1] at high
  have mass : (∑ e ∈ (marked a).image read, w e) ≤ cost w :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have both := ((sum_word_cost hr hw ok.1.2).trans high).trans (Nat.mul_le_mul_left q mass)
  apply Nat.le_of_mul_le_mul_left _ ok.1.1.1
  calc
    q*(r*d) = r*q*d := by ac_rfl
    _ ≤ s*ws.length*d := Nat.mul_le_mul_right _ ok.1.1.2
    _ = s*(ws.length*d) := by rw [Nat.mul_assoc]
    _ ≤ s*(q*cost w) := Nat.mul_le_mul_left s both
    _ = q*(s*cost w) := by ac_rfl

variable [Fintype V] [Nonempty E]

theorem leaf_table {table : Sheet} (hs : Simple G) (hw : Distance G d w)
    (ok : scan (leaf r s) table = true) : Complete G (r*d ≤ s*cost w) table := by
  intro i _ g picture
  obtain ⟨read,hr⟩ := picture.edgeReading hs
  have pass := scan_item ok i
  exact pack_price hr hw pass

end

end Multiplicidad.TablaCubica
