/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SuprimirEtiquetas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.VecindadesSistole
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParidadContraccion

/-!
# Ecuaciones de paridad para una y dos estrellas cúbicas

En una estrella, imponer ceros en todas las aristas salvo una obliga a anular la restante. En las dos estrellas de una arista cúbica simple, tres coordenadas bastan para forzar las cinco. Así se justifican las pérdidas de dos y tres unidades de rango en el lema 2.4 de Kennard, Wiemeler y Wilking.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Los ceros se refieren a los bits de una palabra del código, con independencia de la elección de las longitudes. La ecuación de una estrella se aplica en un grafo simple de cualquier grado.

## Main results

* `star_parity`: Suma binaria nula en cada vértice
* `star_forced`: Una coordenada queda determinada por las demás en su estrella
* `patch_forced`: En la vecindad de una arista cúbica bastan tres ceros independientes
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Multi V E} {i : E} {v : V}

theorem star_parity (hs : Simple G) {x : E → ZMod 2} (hx : Valid G x) (v : V) :
    (∑ e ∈ star G v, x e) = 0 := by
  refine Eq.trans ?_ (hx (spike v))
  rw [star,Finset.sum_filter,test]
  apply Finset.sum_congr rfl
  intro e _
  by_cases a : v = G.src e
  · subst v
    simp [col,spike,(hs.1 e).symm]
  by_cases b : v = G.dst e
  · subst v
    simp [col,spike,hs.1 e]
  simp [col,spike,a,b,Ne.symm a,Ne.symm b]

theorem star_forced (hs : Simple G) (hi : i ∈ star G v) :
    Forces G ((star G v).erase i) (star G v) := by
  intro x hx z j hj
  by_cases eq : j = i
  · subst j
    have single := Finset.sum_eq_single_of_mem i hi
      (f := x) (fun k hk ne => z k (Finset.mem_erase.mpr ⟨ne,hk⟩))
    exact single.symm.trans (star_parity hs hx v)
  exact z j (Finset.mem_erase.mpr ⟨eq,hj⟩)

variable [Fintype V]

theorem another (hc : Cubic G) (hi : i ∈ star G v) : ∃ e ∈ star G v, e ≠ i := by
  have pos : 0 < ((star G v).erase i).card := by
    rw [Finset.card_erase_of_mem hi,hc v (touched hi)]
    decide
  obtain ⟨e,he⟩ := Finset.card_pos.mp pos
  exact ⟨e,(Finset.mem_erase.mp he).2,(Finset.mem_erase.mp he).1⟩

theorem patch_forced (hs : Simple G) (hc : Cubic G) (i : E) :
    ∃ K : Finset E, K.card = 3 ∧ Forces G K (patch G i) := by
  obtain ⟨a,ha,an⟩ := another hc (left_star G i)
  obtain ⟨b,hb,bn⟩ := another hc (right_star G i)
  have missA : a ∉ star G (G.dst i) := by
    intro h
    have mem := Finset.mem_inter.mpr ⟨ha,h⟩
    rw [star_meet hs,Finset.mem_singleton] at mem
    exact an mem
  have missB : b ∉ star G (G.src i) := by
    intro h
    have mem := Finset.mem_inter.mpr ⟨h,hb⟩
    rw [star_meet hs,Finset.mem_singleton] at mem
    exact bn mem
  have ap : a ∈ patch G i := Finset.mem_union.mpr (Or.inl ha)
  have bp : b ∈ (patch G i).erase a :=
    Finset.mem_erase.mpr ⟨fun eq => missB (eq.symm ▸ ha),Finset.mem_union.mpr (Or.inr hb)⟩
  refine ⟨((patch G i).erase a).erase b,?_,?_⟩
  · rw [Finset.card_erase_of_mem bp,Finset.card_erase_of_mem ap,patch_card hs hc]
  intro x hx z j hj
  rcases Finset.mem_union.mp hj with left|right
  · refine star_forced hs ha x hx ?_ j left
    intro k hk
    obtain ⟨ne,inA⟩ := Finset.mem_erase.mp hk
    exact z k (Finset.mem_erase.mpr ⟨fun eq => missB (eq ▸ inA),
      Finset.mem_erase.mpr ⟨ne,Finset.mem_union.mpr (Or.inl inA)⟩⟩)
  refine star_forced hs hb x hx ?_ j right
  intro k hk
  obtain ⟨ne,inB⟩ := Finset.mem_erase.mp hk
  exact z k (Finset.mem_erase.mpr ⟨ne,
    Finset.mem_erase.mpr ⟨fun eq => missA (eq ▸ inB),Finset.mem_union.mpr (Or.inr inB)⟩⟩)

end

end Multiplicidad.KWW
