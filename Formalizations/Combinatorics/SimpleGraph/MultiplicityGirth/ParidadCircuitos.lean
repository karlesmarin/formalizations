/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ContarCircuitos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TrianguloSistole
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.FilasCubicas

/-!
# Validez de los recorridos codificados

La codificación de una arista ordena sus extremos de 0 a 15. En una lista cerrada, la suma en ZMod 2 de los pares de valores en los extremos es nula. El comprobador exige que haya alguna arista, que ninguna se repita y que todas estén marcadas en la matriz. Esto permite pasar de una lista de índices a una palabra binaria no nula.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Comprobación de paridad de los testigos de las hojas. Admite recorridos que repiten vértices sin repetir aristas.

## Main results

* `walk_data`: Presencia y no repetición de las aristas.
* `circuit_parity`: Suma de columnas nula en cualquier recorrido codificado.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

open scoped Classical

def Legal (a e : Nat) : Prop := e/16 < 16 ∧ e/16 ≤ e%16 ∧ a.testBit e = true

theorem marks_hit (i : Nat) (w : List Nat) : (marks w).testBit i = true ↔ i ∈ w := by
  induction w with
  | nil => simp [marks]
  | cons e es ih =>
    rw [marks,Nat.testBit_or,Bool.or_eq_true,bit_one,ih,List.mem_cons]

theorem walk_data {a : Nat} {w : List Nat} (ok : walkOK a w = true) :
    w.Nodup ∧ ∀ e ∈ w, a.testBit e = true := by
  induction w with
  | nil => simp
  | cons e es ih =>
    simp only [walkOK,Bool.and_eq_true] at ok
    obtain ⟨nd,sub⟩ := ih ok.2
    have ne : e ∉ es := by
      intro h
      have z := ok.1.2
      rw [(marks_hit e es).mpr h] at z
      contradiction
    rw [List.nodup_cons,List.forall_mem_cons]
    exact ⟨⟨ne,nd⟩,ok.1.1,sub⟩

theorem edgeNo_read (x y : Nat) :
    edgeNo x y / 16 = min (x%16) (y%16) ∧ edgeNo x y % 16 = max (x%16) (y%16) := by
  unfold edgeNo
  omega

theorem from_legal {x y e : Nat} {xs : List Nat} (h : e ∈ circuitFrom x y xs) :
    e/16 < 16 ∧ e/16 ≤ e%16 := by
  induction xs generalizing y with
  | nil =>
    simp only [circuitFrom,List.mem_singleton] at h
    rw [h,(edgeNo_read _ _).1,(edgeNo_read _ _).2]
    omega
  | cons z zs ih =>
    rw [circuitFrom,List.mem_cons] at h
    rcases h with rfl|h
    · rw [(edgeNo_read _ _).1,(edgeNo_read _ _).2]
      omega
    exact ih h

theorem circuit_data {a z : Nat} (ok : circuitOK a z = true) :
    circuit z ≠ [] ∧ (circuit z).Nodup ∧ ∀ e ∈ circuit z, Legal a e := by
  simp only [circuitOK,Bool.and_eq_true] at ok
  obtain ⟨nd,pres⟩ := walk_data ok.2
  refine ⟨?_,nd,?_⟩
  · intro eq
    have h := ok.1
    rw [eq] at h
    contradiction
  intro e he
  have p := pres _ he
  unfold circuit at he
  split at he
  · contradiction
  obtain ⟨h,g⟩ := from_legal he
  exact ⟨h,g,p⟩

def contribution (f : Nat → ZMod 2) (e : Nat) := f (e/16) + f (e%16)

theorem contribution_pair (f : Nat → ZMod 2) (x y : Nat) :
    contribution f (edgeNo x y) = f (x%16) + f (y%16) := by
  rw [contribution,(edgeNo_read _ _).1,(edgeNo_read _ _).2]
  rcases Nat.le_total (x%16) (y%16) with h|h
  · rw [min_eq_left h,max_eq_right h]
  rw [min_eq_right h,max_eq_left h,add_comm]

theorem from_parity (f : Nat → ZMod 2) (x y : Nat) (xs : List Nat) :
    ((circuitFrom x y xs).map (contribution f)).sum = f (y%16) + f (x%16) := by
  induction xs generalizing y with
  | nil => simp [circuitFrom,contribution_pair]
  | cons z zs ih =>
    rw [circuitFrom,List.map_cons,List.sum_cons,ih,contribution_pair,add_assoc,
      ← add_assoc (f (z%16)),ZModModule.add_self,zero_add]

theorem circuit_parity (f : Nat → ZMod 2) (z : Nat) :
    ((circuit z).map (contribution f)).sum = 0 := by
  unfold circuit
  split
  · rfl
  rw [from_parity,ZModModule.add_self]

end Multiplicidad.TablaCubica
