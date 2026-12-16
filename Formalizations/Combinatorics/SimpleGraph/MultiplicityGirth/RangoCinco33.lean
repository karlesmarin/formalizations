/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Rectangulos33
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Tablero33

/-!
# Una subdivisión de K₃,₃ en rango cinco deja a lo sumo doce caminos

Para una familia de selecciones de aristas con cuotas iguales se toma
su grafo variable. Si en él se exhibe una subdivisión de K₃,₃, se obtienen
dieciséis subconjuntos pares distintos por cada patrón exterior. En rango
cinco esto deja a lo sumo dos patrones exteriores. Las cuotas en los polos
y el transporte de la firma sobre cada cadena dan seis opciones por
patrón. La conclusión para familias hamiltonianas se deduce sin asumir
un número previo de patrones. Se requiere dar la subdivisión, no se
prueba aquí el teorema topológico que la produce.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Cierre del recuento en rango cinco cuando se dan los nueve caminos de la subdivisión.

## Main results

* `exterior_image`: Dieciséis veces el número de exteriores no supera dos elevado al rango.
* `rank_five`: A lo sumo doce selecciones en rango cinco con la subdivisión indicada.
* `exclude_grid`: Dieciséis caminos o más impiden esa subdivisión cuando el rango es cinco.
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open SimpleGraph Multiplicidad.Betti Multiplicidad.Cuota
open Multiplicidad.Saturacion Multiplicidad.Paridad
open scoped symmDiff Classical
noncomputable section

variable {V ι : Type} [DecidableEq V] {G H : SimpleGraph V}

theorem detect_outside {E A B U W P : Finset (Sym2 V)}
    (su : U ⊆ E) (sw : W ⊆ E) (h : (P ∆ A) ∆ U = (P ∆ B) ∆ W) :
    A \ E = B \ E := by
  ext e
  by_cases mem : e ∈ E
  · simp [mem]
  have hu : e ∉ U := fun q => mem (su q)
  have hw : e ∉ W := fun q => mem (sw q)
  have eq := Finset.ext_iff.mp h e
  simp only [Finset.mem_symmDiff,hu,hw] at eq
  simp only [Finset.mem_sdiff,mem]
  tauto

variable [Fintype V] [Fintype ι]

omit [Fintype ι] in
theorem Grid.used_sub (D : Grid H) : D.used ⊆ edges H := by
  intro e he
  obtain ⟨i,j,h⟩ := (D.mem_used e).mp he
  exact mem_edges.mpr ((D.way i j).edges_subset_edgeSet (List.mem_toFinset.mp h))

variable {S : ι → Finset (Sym2 V)}

theorem exterior_image (D : Grid (variableGraph S))
    (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) (same : Same S) (t : ι) :
    (D.exteriors S).card * 16 ≤ 2 ^ betti (variableGraph S) := by
  let T := evens (edges (variableGraph S))
  have reps : ∀ A : D.exteriors S, ∃ i, S i \ D.used = A.val := by
    intro A
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp A.property
    exact ⟨i,h⟩
  let rep (A : D.exteriors S) := (reps A).choose
  have rep_eq (A : D.exteriors S) : S (rep A) \ D.used = A.val := (reps A).choose_spec
  let shift (A : D.exteriors S) := S t ∆ S (rep A)
  have inside (A : D.exteriors S) (c : Four) : shift A ∆ D.flip c ∈ T := by
    obtain ⟨lean,even⟩ := mem_evens.mp (changes S hs same t (rep A))
    obtain ⟨sub,ev⟩ := mem_evens.mp (D.flip_even c)
    exact mem_evens.mpr ⟨Finset.symmDiff_subset_union.trans
      (Finset.union_subset lean (sub.trans D.used_sub)),even_diff even ev⟩
  let f (z : (D.exteriors S) × Four) : T := ⟨_,inside z.1 z.2⟩
  have inj : Function.Injective f := by
    rintro ⟨A,u⟩ ⟨B,v⟩ eq
    have q : shift A ∆ D.flip u = shift B ∆ D.flip v := congrArg Subtype.val eq
    have same_out := detect_outside (mem_evens.mp (D.flip_even u)).1
      (mem_evens.mp (D.flip_even v)).1 q
    rw [rep_eq,rep_eq] at same_out
    have same_rep : A = B := Subtype.ext same_out
    subst B
    have same_flip := congrArg (fun z => shift A ∆ z) q
    simp only [symmDiff_symmDiff_cancel_left] at same_flip
    exact Prod.ext rfl (D.flip_inj same_flip)
  have le := Fintype.card_le_of_injective f inj
  have count : Fintype.card Four = 16 := by simp [Four]
  rw [Fintype.card_prod,count,Fintype.card_coe,Fintype.card_coe] at le
  exact le.trans (even_card_le _)

theorem rank_five (D : Grid (variableGraph S))
    (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) (same : Same S) (inj : Function.Injective S)
    (rank : betti (variableGraph S) = 5) : Fintype.card ι ≤ 12 := by
  cases isEmpty_or_nonempty ι with
  | inl empty => simp
  | inr ne =>
    obtain ⟨t⟩ := ne
    have two := exterior_image D hs same t
    rw [rank] at two
    have six := D.six_per_outside same inj
    omega

theorem exclude_grid {u v : V} (p : ι → G.Walk u v)
    (hp : ∀ i, (p i).IsHamiltonian)
    (inj : Function.Injective (fun i => (p i).edges.toFinset))
    (many : 16 ≤ Fintype.card ι)
    (rank : betti (variableGraph (fun i => (p i).edges.toFinset)) = 5) :
    IsEmpty (Grid (variableGraph (fun i => (p i).edges.toFinset))) := by
  have hs : ∀ i e, e ∈ (p i).edges.toFinset → e ∈ G.edgeSet :=
    fun i _ h => (p i).edges_subset_edgeSet (List.mem_toFinset.mp h)
  refine ⟨fun D => ?_⟩
  have bad := rank_five D hs (path_rule p hp) inj rank
  omega

end

end Multiplicidad.Subdivision
