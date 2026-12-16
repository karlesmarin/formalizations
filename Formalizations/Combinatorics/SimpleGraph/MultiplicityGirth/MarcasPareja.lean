/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DiferenciasPareja
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TramosFamilia
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RayosArista

/-!
# Recuento de tramos comunes de longitud positiva en una pareja

Para una pareja de caminos o ciclos hamiltonianos se elige un
camino hamiltoniano dentro de la primera fila que conserva todas las
aristas comunes. En el caso cíclico se abre por una arista del primer
color. Con H la diferencia simétrica y r el número de aristas por
color, los tramos comunes entre marcas sucesivas son exactamente
|soporte H|−r−p. Los tramos de longitud cero no entran en esta cuenta.
También se comprueba que H no tiene puentes.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Interfaz con el recuento de tramos de los módulos del término asintótico.

## Main results

* `Duo.open_left`: Apertura que conserva todas las aristas comunes.
* `Duo.free_count`: Número exacto de tramos positivos entre marcas.
* `Duo.bridgeless`: H no tiene puentes.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Cuota Multiplicidad.Paridad Multiplicidad.Tramos
open scoped symmDiff Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p : Nat}
variable (D : Duo G p)

theorem Duo.open_left :
    ∃ (u v : V) (P : G.Walk u v), P.IsHamiltonian ∧
      P.edges.toFinset ⊆ D.left ∧ D.left ∩ D.right ⊆ P.edges.toFinset := by
  rcases D.blue with ⟨_,u,v,P,hp,a⟩|⟨_,u,P,hp,a⟩
  · rw [a]
    exact ⟨u,v,P,hp,Finset.Subset.refl _,Finset.inter_subset_left⟩
  obtain ⟨e,he⟩ := D.changed
  obtain ⟨h,ne⟩ := Finset.mem_sdiff.mp he
  rw [a] at h
  obtain ⟨x,y,W,hw,eq⟩ := open_cycle hp h
  refine ⟨x,y,W,hw,?_,?_⟩
  · rw [a,eq]
    exact Finset.erase_subset _ _
  · rw [a,eq]
    intro f hf
    obtain ⟨s,t⟩ := Finset.mem_inter.mp hf
    exact Finset.mem_erase.mpr ⟨fun q => ne (q ▸ t),s⟩

theorem Duo.used_count {u v : V} {P : G.Walk u v} (hp : P.IsHamiltonian)
    (sub : P.edges.toFinset ⊆ D.left) (keep : D.left ∩ D.right ⊆ P.edges.toFinset) :
    (used P D.H).card + 1 = D.r+p := by
  rw [Tramos.used_count D.H hp.isPath,D.edge_delta]
  have complement : P.edges.toFinset \ D.delta = D.left ∩ D.right := by
    ext e
    simp only [Duo.delta,Finset.mem_sdiff,Finset.mem_symmDiff,Finset.mem_inter]
    constructor
    · rintro ⟨h,c⟩
      exact ⟨sub h,by by_contra n; exact c (Or.inl ⟨sub h,n⟩)⟩
    · rintro ⟨s,t⟩
      exact ⟨keep (Finset.mem_inter.mpr ⟨s,t⟩),by tauto⟩
  have a := Finset.card_sdiff_add_card_inter P.edges.toFinset D.delta
  rw [complement] at a
  have b := Finset.card_sdiff_add_card_inter D.left D.right
  have f : Full G 1 P.edges.toFinset := Or.inl ⟨rfl,u,v,P,hp,rfl⟩
  have c := f.length
  have d := D.blue.length
  unfold Duo.r
  omega

theorem Duo.support_pos : 0 < Nat.card D.H.support := by
  obtain ⟨e,h⟩ := D.changed
  have hit : e ∈ D.delta := Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp h))
  rw [← D.edge_delta,mem_edges] at hit
  induction e using Sym2.ind with
  | _ x y =>
    have adj : D.H.Adj x y := hit
    exact Nat.card_pos_iff.mpr ⟨⟨⟨x,adj.mem_support_left⟩⟩,inferInstance⟩

theorem Duo.free_count {u v : V} {P : G.Walk u v} (hp : P.IsHamiltonian)
    (sub : P.edges.toFinset ⊆ D.left) (keep : D.left ∩ D.right ⊆ P.edges.toFinset) :
    (free P D.H).card + (D.r+p) = Nat.card D.H.support := by
  have k := partition_count P D.H
  rw [mark_count D.H hp] at k
  have a := D.used_count hp sub keep
  have b := D.support_pos
  omega

theorem Duo.bridgeless : Bridgeless D.H := by
  intro e he
  have eq := D.edge_delta
  have hit : e ∈ edges D.H := mem_edges.mpr he
  rw [eq] at hit
  exact no_bridge (fun _ h => mem_edges.mp (by rw [eq]; exact h)) D.even hit

end Multiplicidad.Pareja
