/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TopesSistole

/-!
# Cinco aristas alrededor de una arista cúbica

En un grafo cúbico simple etiquetado la unión de las dos estrellas de una arista tiene cardinal cinco. Por simetría de la incidencia entre aristas, sumar los pesos de todas estas uniones cuenta cada arista exactamente cinco veces.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Identidad local del lema 2.4(2) de Kennard, Wiemeler y Wilking. Se permite que el grafo tenga componentes distintas y vértices aislados.

## Main results

* `patch_symm`: La pertenencia a las vecindades de aristas es simétrica
* `star_meet`: Las dos estrellas se cortan en la propia arista
* `patch_card`: Cada vecindad de arista cúbica contiene cinco etiquetas
* `sum_patch`: Doble recuento de pesos sobre las vecindades de aristas
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Nucleos
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Multi V E}

def patch (G : Multi V E) (i : E) := star G (G.src i) ∪ star G (G.dst i)

theorem patch_symm (G : Multi V E) (i j : E) : j ∈ patch G i ↔ i ∈ patch G j := by
  simp only [patch,Finset.mem_union,star_iff]
  constructor <;> rintro ((h|h)|(h|h)) <;>
    first | exact Or.inl (Or.inl h.symm) | exact Or.inl (Or.inr h.symm)
          | exact Or.inr (Or.inl h.symm) | exact Or.inr (Or.inr h.symm)

theorem star_meet (hs : Simple G) (i : E) :
    star G (G.src i) ∩ star G (G.dst i) = {i} := by
  ext j
  rw [Finset.mem_inter,Finset.mem_singleton]
  constructor
  · intro h
    apply hs.2
    apply Sym2.eq_iff.mpr
    rcases star_iff.mp h.1 with h1|h1 <;> rcases star_iff.mp h.2 with h2|h2
    · exact (hs.1 i (h1.trans h2.symm)).elim
    · exact Or.inl ⟨h1.symm,h2.symm⟩
    · exact Or.inr ⟨h2.symm,h1.symm⟩
    · exact (hs.1 i (h1.trans h2.symm)).elim
  rintro rfl
  exact ⟨left_star G _,right_star G _⟩

variable [Fintype V]

theorem patch_card (hs : Simple G) (hc : Cubic G) (i : E) : (patch G i).card = 5 := by
  have eq := Finset.card_union_add_card_inter (star G (G.src i)) (star G (G.dst i))
  rw [star_meet hs,Finset.card_singleton,hc _ (touched (left_star G i)),
    hc _ (touched (right_star G i))] at eq
  unfold patch
  omega

theorem sum_patch (hs : Simple G) (hc : Cubic G) (w : E → Nat) :
    (∑ i, ∑ j ∈ patch G i, w j) = 5 * cost w := by
  have eq (i : E) : (Finset.univ.filter (fun j => i ∈ patch G j)) = patch G i := by
    ext j
    simp [patch_symm G j i]
  have spread (i : E) : (∑ j ∈ patch G i, w j) = ∑ j, if j ∈ patch G i then w j else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp_rw [spread]
  unfold cost
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter,eq,Finset.sum_const,smul_eq_mul,patch_card hs hc]

end

end Multiplicidad.KWW
