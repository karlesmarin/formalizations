/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuotaPar
public import Mathlib.Data.Finset.Powerset

/-!
# Cada cambio par se realiza al alcanzar la cota de Betti

Una familia de conjuntos de aristas con cuotas iguales, inyectiva y
de cardinal al menos 2^b para b el rango de su grafo variable, realiza toda
diferencia par desde cualquier fila fija. Se acota primero el cardinal de
todos los subconjuntos pares del grafo variable por el núcleo de incidencia.
La conclusión concierne a la estructura de la igualdad en la cota de Betti,
sin usar aún una cota de cintura.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Intersección de las condiciones de incidencia binaria y de las cuotas enteras.

## Main results

* `even_card_le`: Número de subconjuntos pares acotado por dos elevado al rango.
* `saturated`: Todos los cambios pares se obtienen como diferencias con una fila fija.
* `preserves`: Toda alternancia par preserva las cuotas si se alcanza la cota.
-/

@[expose] public section

namespace Multiplicidad.Saturacion

open SimpleGraph Multiplicidad.Betti Multiplicidad.Cuota Multiplicidad.Paridad
open scoped symmDiff Classical
noncomputable section

variable {V ι : Type} [DecidableEq V] {G : SimpleGraph V}

def evens (E : Finset (Sym2 V)) := E.powerset.filter EvenEdges

theorem mem_evens {E A : Finset (Sym2 V)} :
    A ∈ evens E ↔ A ⊆ E ∧ EvenEdges A := by
  simp only [evens,Finset.mem_filter,Finset.mem_powerset]

variable [Fintype V]

theorem even_card_le (H : SimpleGraph V) : (evens (edges H)).card ≤ 2 ^ betti H := by
  let _ : Fintype H.support := Fintype.ofFinite _
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  let _ : Fintype (H.induce H.support).ConnectedComponent := Fintype.ofFinite _
  let F (A : evens (edges H)) (e : H.edgeSet) := flag A.val e.val
  rw [← Fintype.card_coe]
  apply incidence_bound H F
  · intro A B eq
    apply Subtype.ext
    ext e
    by_cases he : e ∈ H.edgeSet
    · exact flag_eq.mp (congrFun eq ⟨e,he⟩)
    · have a : e ∉ A.val := fun ha => he (mem_edges.mp ((mem_evens.mp A.property).1 ha))
      have b : e ∉ B.val := fun hb => he (mem_edges.mp ((mem_evens.mp B.property).1 hb))
      simp [a,b]
  · intro A
    funext x
    change (∑ e : H.edgeSet, pulse x.val e.val * flag A.val e.val) = 0
    let d (e : Sym2 V) := pulse x.val e * flag A.val e
    have hzero (e : Sym2 V) (ne : e ∉ Set.range (Subtype.val : H.edgeSet → Sym2 V)) :
        d e = 0 := by
      have off : e ∉ A.val := by
        intro he
        have h := mem_edges.mp ((mem_evens.mp A.property).1 he)
        exact ne ⟨⟨e,h⟩,rfl⟩
      simp [d,flag,off]
    rw [Fintype.sum_of_injective Subtype.val Subtype.val_injective _ d hzero (fun _ => rfl)]
    exact (sum_flags A.val x.val).trans ((mem_evens.mp A.property).2 x.val)

variable (S : ι → Finset (Sym2 V))

theorem changes (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet)
    (same : Same S) (t i : ι) : S t ∆ S i ∈ evens (edges (variableGraph S)) := by
  apply mem_evens.mpr
  constructor
  · intro e he
    rw [mem_edges,variableGraph,edgeSet_fromEdgeSet]
    rcases Finset.mem_symmDiff.mp he with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨⟨t,i,a,b⟩,G.not_isDiag_of_mem_edgeSet (hs t e a)⟩
    · exact ⟨⟨i,t,a,b⟩,G.not_isDiag_of_mem_edgeSet (hs i e a)⟩
  · intro x
    rw [pulse_add,pulse_hits,pulse_hits,(same t i x).1,ZModModule.add_self]

variable [Fintype ι]

theorem count_changes (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet)
    (same : Same S) (inj : Function.Injective S) (t : ι) :
    let E := evens (edges (variableGraph S))
    let diff := fun i => S t ∆ S i
    Finset.univ.image diff ⊆ E ∧ (Finset.univ.image diff).card = Fintype.card ι := by
  refine ⟨?_,?_⟩
  · intro A h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact changes S hs same t i
  · apply (Finset.card_image_of_injective _ _).trans Finset.card_univ
    intro i j h
    apply inj
    have q := congrArg (fun x => S t ∆ x) h
    simpa only [symmDiff_symmDiff_cancel_left] using q

theorem saturated (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet)
    (same : Same S) (inj : Function.Injective S)
    (full : 2 ^ betti (variableGraph S) ≤ Fintype.card ι) (t : ι) :
    Finset.univ.image (fun i => S t ∆ S i) = evens (edges (variableGraph S)) := by
  obtain ⟨sub,card⟩ := count_changes S hs same inj t
  exact Finset.eq_of_subset_of_card_le sub ((even_card_le _).trans (full.trans card.ge))

theorem preserves (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet)
    (same : Same S) (inj : Function.Injective S)
    (full : 2 ^ betti (variableGraph S) ≤ Fintype.card ι) (t : ι) :
    AllToggles (edges (variableGraph S)) (S t) := by
  intro A hA even x
  have h := mem_evens.mpr ⟨hA,even⟩
  rw [← saturated S hs same inj full t] at h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  rw [symmDiff_symmDiff_cancel_left,(same i t x).1]

end

end Multiplicidad.Saturacion
