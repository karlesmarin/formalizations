/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.GradosPuertos
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum

/-!
# Los enlaces de longitud cero completan las r−p parejas de puertos

Los vértices de grado cuatro de la diferencia simétrica dan
exactamente 2r−|soporte H| enlaces de longitud cero. Sus dos
puertos se consideran formalmente distintos. Junto con los enlaces
positivos se obtienen r−p enlaces de longitud total a lo sumo
n−r−p. Todos sus extremos pertenecen al soporte de K, aunque no
se presupone que estén en una misma componente.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Recuento de los tramos reducidos a un vértice, sin excluir aristas incidentes de la misma fila.

## Main results

* `Duo.zero_count`: Número exacto de enlaces nulos.
* `Links.total_count`: Número total de enlaces positivos y nulos.
* `Links.live`: Cada extremo formal es un puerto activo.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Cuota
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p : Nat}
variable (D : Duo G p)

def Duo.zeros : Finset V := D.H.support.toFinset.filter (fun x => hits D.delta x = 4)

theorem Duo.zero_spec (z : D.zeros) : z.val ∈ D.H.support ∧ hits D.delta z.val = 4 :=
  ⟨Set.mem_toFinset.mp (Finset.mem_filter.mp z.property).1,(Finset.mem_filter.mp z.property).2⟩

theorem Duo.zero_count : D.zeros.card + Nat.card D.H.support = 2*D.r := by
  have double := D.H.sum_degrees_support_eq_twice_card_edges
  have size' : D.H.edgeFinset.card = 2*D.r := by
    rw [edgeFinset_card,← Nat.card_eq_fintype_card,← size,D.edge_delta,D.delta_size]
  have sum : (∑ x ∈ D.H.support.toFinset, D.H.degree x) =
      ∑ x ∈ D.H.support.toFinset, (2 + 2*(if hits D.delta x = 4 then 1 else 0)) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [← D.delta_hits]
    have := (D.at_port (Set.mem_toFinset.mp hx)).1
    split <;> omega
  rw [double,size',Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Set.toFinset_card,
    ← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at sum
  unfold Duo.zeros
  rw [Nat.card_eq_fintype_card]
  omega

variable {D} {I : Type} [Fintype I] (T : Links D I)

include T in
theorem Links.total_count : Fintype.card (I ⊕ D.zeros) + p = D.r := by
  rw [Fintype.card_sum,Fintype.card_coe]
  have h := T.count
  have z := D.zero_count
  omega

def Links.len : (I ⊕ D.zeros) → Nat := Sum.elim (fun i => (T.R i).body.card) (fun _ => 0)

def Links.tip : (I ⊕ D.zeros) → Bool → (V × Bool)
  | .inl a, b => ((T.R a).tip b,false)
  | .inr z, b => (z.val,b)

theorem Links.total_length : D.r+p+(∑ i, T.len i) ≤ Nat.card V := by
  simpa [Fintype.sum_sum_type,Links.len] using T.length

theorem Links.live (a : I ⊕ D.zeros) (i : Bool) : T.tip a i ∈ D.K.support := by
  cases a with
  | inl a => exact D.left_live ((T.R a).marked i)
  | inr z =>
    obtain ⟨h,d⟩ := D.zero_spec z
    cases i
    · exact D.left_live h
    · exact D.right_live h d

end

end Multiplicidad.Pareja
