/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TrasladoSistole
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParidadEstrellas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.BosqueCeros

/-!
# Eliminación de vértices activos de grado uno o dos

Mientras el grafo sea simple, toda estrella de grado uno impone una coordenada nula y toda estrella de grado dos impone dos coordenadas iguales. Se contrae una arista tras trasladar su longitud y se conserva la cota de distancia. El número de etiquetas baja en cada paso.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. El proceso, adaptado del lema 2.2 de Kennard, Wiemeler y Wilking, se detiene si existe un lazo o una pareja paralela. En ese caso se aplican las cotas independientes del módulo CicloCorto.

## Main results

* `thin_step`: Una estrella de grado menor que tres permite eliminar una etiqueta
* `dense_reduction`: Se alcanza un caso no simple o uno de grado mínimo tres sobre el soporte
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Nucleos
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E}
variable {w : E → Nat} {b d m : Nat}

theorem thin_step (hs : Simple G) (thin : ¬ Dense G) (state : Realizes G b d m w)
    (hd : 0 < d) :
    ∃ (i : E) (y : Rest i → Nat) (n : Nat), n ≤ m ∧ Realizes (contracted G i) b d n y := by
  unfold Dense at thin
  push Not at thin
  obtain ⟨v,hv,small⟩ := thin
  have pos := Finset.card_pos.mpr (active_iff.mp hv)
  rcases (by omega : (star G v).card = 1 ∨ (star G v).card = 2) with one|two
  · obtain ⟨i,eq⟩ := Finset.card_eq_one.mp one
    have absent (x : E → ZMod 2) (hx : Valid G x) : x i = 0 := by
      have h := star_parity hs hx v
      rwa [eq,Finset.sum_singleton] at h
    exact ⟨i,_,cost (trim i w),(trim_le w i).trans_eq state.2.2,
      contract_state hd (trim_state state absent) (show trim i w i = 0 by simp [trim])⟩
  obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp two
  have same (x : E → ZMod 2) (hx : Valid G x) : x i = x j := by
    have h := star_parity hs hx v
    rw [eq,Finset.sum_pair ne] at h
    exact (eq_neg_of_add_eq_zero_left h).trans (ZModModule.neg_eq_self _)
  exact ⟨i,_,m,le_rfl,contract_state hd (transfer_state state same) (transfer_zero w ne)⟩

omit [Fintype E] in
theorem dense_reduction {A : Type} [Fintype A] {M : Multi V A} {x : A → Nat} {N : Nat}
    (state : Realizes M b d N x) (hd : 0 < d) :
    ∃ (F : Type) (_ : Fintype F) (J : Multi V F) (y : F → Nat) (n : Nat),
      n ≤ N ∧ Realizes J b d n y ∧ (Simple J → Dense J) := by
  by_cases done : Simple M → Dense M
  · exact ⟨A,inferInstance,M,x,N,le_rfl,state,done⟩
  push Not at done
  obtain ⟨i,y,n,le,rest⟩ := thin_step done.1 done.2 state hd
  obtain ⟨F,fin,J,z,k,low,h,r⟩ := dense_reduction rest hd
  exact ⟨F,fin,J,z,k,low.trans le,h,r⟩
termination_by Nat.card A
decreasing_by exact (rest_smaller i).le

end

end Multiplicidad.KWW
