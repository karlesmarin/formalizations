/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EscisionVertice
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EstrellasSistole

/-!
# Estrellas de los dos vértices después de la escisión

Se trasladan al vértice nuevo todas las incidencias de un conjunto A contenido en la estrella del vértice desdoblado. Las dos estrellas resultantes son A y su complemento en la estrella original, cada una aumentada con la arista nueva. En los demás vértices las estrellas conservan su cardinal.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Esta cuenta local del lema 2.2 de Kennard, Wiemeler y Wilking no usa pesos ni exige que se conserve la conectividad por tres aristas. La escisión posterior emplea exactamente dos incidencias trasladadas.

## Main results

* `new_star`: La estrella del vértice nuevo recibe las etiquetas trasladadas y la arista nueva
* `old_star`: El vértice original conserva las etiquetas restantes y recibe la arista nueva
* `intact_star`: Descripción de las estrellas ajenas a la escisión
* `expanded_degrees`: Recuento de los tres tipos de grados tras la operación
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision
open scoped Classical
noncomputable section

variable {V E : Type}

theorem to_none (v x : V) (A : Finset E) (i : E) :
    none = moveEnd v A i x ↔ i ∈ A ∧ v = x := by
  by_cases h : i ∈ A ∧ x = v
  · simp [moveEnd,h]
  rw [moveEnd,ite_eq_right h]
  exact ⟨fun z => (Option.some_ne_none _ z.symm).elim,
    fun z => (h ⟨z.1,z.2.symm⟩).elim⟩

theorem to_some (v t x : V) (A : Finset E) (i : E) :
    some t = moveEnd v A i x ↔ t = x ∧ ¬ (i ∈ A ∧ t = v) := by
  by_cases h : i ∈ A ∧ x = v
  · rw [moveEnd,ite_eq_left h]
    exact ⟨fun z => (Option.some_ne_none _ z).elim,
      fun z => (z.2 ⟨h.1,z.1.trans h.2⟩).elim⟩
  rw [moveEnd,ite_eq_right h,Option.some.injEq]
  exact ⟨fun eq => ⟨eq,eq.symm ▸ h⟩,And.left⟩

variable [Fintype E] {G : Multi V E} {A : Finset E} {v : V}

theorem new_star (sub : A ⊆ star G v) :
    star (expand G v A) none = insert none (A.image some) := by
  ext i
  cases i with
  | none => simp [star_iff,expand]
  | some i =>
    have h : i ∈ A → v = G.src i ∨ v = G.dst i := fun hi => star_iff.mp (sub hi)
    simp only [star_iff,expand,to_none,← and_or_left]
    simpa using (show (i ∈ A ∧ (v = G.src i ∨ v = G.dst i)) ↔ i ∈ A from
      ⟨And.left,fun hi => ⟨hi,h hi⟩⟩)

theorem old_star (G : Multi V E) (v : V) (A : Finset E) :
    star (expand G v A) (some v) = insert none ((star G v \ A).image some) := by
  ext i
  cases i with
  | none => simp [star_iff,expand]
  | some i => simp [star_iff,expand,to_some,← or_and_right]

theorem intact_star (G : Multi V E) (v : V) (A : Finset E) {t : V} (ne : t ≠ v) :
    star (expand G v A) (some t) = (star G t).image some := by
  ext i
  cases i with
  | none => simp [star_iff,expand,ne]
  | some i => simp [star_iff,expand,to_some,ne]

theorem expanded_degrees (sub : A ⊆ star G v) :
    (star (expand G v A) none).card = A.card+1 ∧
    (star (expand G v A) (some v)).card = (star G v).card-A.card+1 ∧
    ∀ t, t ≠ v → (star (expand G v A) (some t)).card = (star G t).card := by
  have count (B : Finset E) : (B.image some).card = B.card :=
    Finset.card_image_of_injective B (Option.some_injective E)
  rw [new_star sub,old_star,Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp),count,count,Finset.card_sdiff_of_subset sub]
  refine ⟨rfl,rfl,fun t ne => ?_⟩
  rw [intact_star G v A ne,count]

end

end Multiplicidad.KWW
