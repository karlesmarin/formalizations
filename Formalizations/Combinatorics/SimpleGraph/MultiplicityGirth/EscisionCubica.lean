/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CosteEscision
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.GradosEscision
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TopesSistole

/-!
# Terminación de la reducción cúbica de grado alto

En un grafo simple de grado mínimo tres sobre el soporte se escinden exactamente dos incidencias de un vértice de grado al menos cuatro. Ambos grados nuevos son al menos tres y el número de aristas sube en una sin aumentar el coste. El tope 3b−3 garantiza la terminación. El resultado es cúbico simple o presenta un ciclo de una o dos aristas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Variante autorizada del lema 2.2 de Kennard, Wiemeler y Wilking. Se permite terminar antes de alcanzar el caso cúbico si aparece un lazo o una pareja paralela. Se preservan la masa, el rango positivo y la cota de distancia sin atribuir conectividad por tres aristas al grafo final.

## Main results

* `expand_dense`: La escisión mantiene grado mínimo tres sobre el soporte
* `expansion_exists`: Existe una elección de dos incidencias si el grafo no es cúbico
* `expand_drop`: Descenso estricto de la diferencia entre el triple del rango y el número de aristas
* `cubic_reduction`: Terminación con un caso cúbico simple o un ciclo corto
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision
open scoped Classical
noncomputable section

variable {b d m : Nat}

section
variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E} {A : Finset E} {v : V}

theorem expand_dense (h : Dense G) (big : 4 ≤ (star G v).card)
    (sub : A ⊆ star G v) (size : A.card = 2) : Dense (expand G v A) := by
  obtain ⟨hl,hr,ho⟩ := expanded_degrees sub
  intro t ht
  cases t with
  | none => rw [hl,size]
  | some t =>
    by_cases eq : t = v
    · subst t
      rw [hr,size]
      omega
    rw [ho t eq]
    apply h
    have pos := Finset.card_pos.mpr (active_iff.mp ht)
    rw [ho t eq] at pos
    exact active_iff.mpr (Finset.card_pos.mp pos)

theorem expansion_exists (h : Dense G) (bad : ¬ Cubic G) :
    ∃ (v : V) (A : Finset E), Dense (expand G v A) := by
  unfold Cubic at bad
  push Not at bad
  obtain ⟨v,hv,ne⟩ := bad
  have large := h v hv
  obtain ⟨A,sub,size⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ (star G v).card)
  exact ⟨v,A,expand_dense h (by omega) sub size⟩

theorem expand_drop (hs : Simple G) (rank : Nat.card (Words G) = 2^b)
    (hb : 0 < b) (h : Dense G) : 3*b - Nat.card (Option E) < 3*b - Nat.card E := by
  have bound := (dense_size hs rank hb h).2
  rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card]
  omega

end

theorem cubic_reduction {V E : Type} [Fintype V] [Fintype E] {G : Multi V E} {w : E → Nat}
    (hb : 0 < b) (state : Realizes G b d m w) (h : Simple G → Dense G) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (J : Multi W F) (y : F → Nat),
      Realizes J b d m y ∧ (Simple J → Cubic J) := by
  by_cases done : Simple G → Cubic G
  · exact ⟨V,E,inferInstance,inferInstance,G,w,state,done⟩
  push Not at done
  obtain ⟨v,A,ok⟩ := expansion_exists (h done.1) done.2
  exact cubic_reduction hb (expand_state state v A) (fun _ => ok)
termination_by 3*b - Nat.card E
decreasing_by
  push Not at done
  exact expand_drop done.1 state.1 hb (h done.1)

end

end Multiplicidad.KWW
