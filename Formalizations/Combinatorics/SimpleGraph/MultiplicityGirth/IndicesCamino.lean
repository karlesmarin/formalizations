/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MarcasCamino
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuotaVariable

/-!
# Los pasos variables dentro de un camino hamiltoniano

Se marcan las posiciones que visitan el soporte de un segundo grafo H
sobre los mismos vértices. Cada arista de H recorrida corresponde a un
único inicio entre dos marcas consecutivas. Los demás inicios son los
tramos que se quieren empaquetar. Se cuenta su número y se acota su
longitud total dejando libres los dos posibles extremos exteriores. No
se necesita conexión de H.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Recuento de tramos del argumento de empaquetamiento para varios caminos, con la condición hamiltoniana explícita.

## Main results

* `mark_count`: El número de marcas coincide con el tamaño del soporte.
* `used_count`: El número de inicios descartados es el de las aristas de H en el camino.
* `free_count`: Recuento de los inicios restantes.
* `free_length`: Estimación de la suma de las longitudes de los tramos restantes.
-/

@[expose] public section

namespace Multiplicidad.Tramos

open SimpleGraph Multiplicidad.Cuota
open scoped Classical
noncomputable section

variable {V : Type} {G H : SimpleGraph V} {u v : V} {p : G.Walk u v}
variable {i j : Nat}

def stepEdge (p : G.Walk u v) (i : Nat) := s(p.getVert i,p.getVert (i+1))

theorem step_inj (hp : p.IsPath) (hi : i < p.length) (hj : j < p.length)
    (eq : stepEdge p i = stepEdge p j) : i = j := by
  rcases Sym2.eq_iff.mp eq with ⟨a,_⟩|⟨a,b⟩
  · exact hp.getVert_injOn hi.le hj.le a
  · have s : i = j+1 := hp.getVert_injOn hi.le hj a
    have t : i+1 = j := hp.getVert_injOn hi hj.le b
    omega

def marks (p : G.Walk u v) (H : SimpleGraph V) :=
  (Finset.range (p.length+1)).filter (fun i => p.getVert i ∈ H.support)

theorem mem_marks : i ∈ marks p H ↔ i ≤ p.length ∧ p.getVert i ∈ H.support := by
  simp [marks]

theorem start_lt (hi : i ∈ starts (marks p H)) : i < p.length :=
  (next_bounds hi).1.trans_le (mem_marks.mp (next_bounds hi).2.1).1

def free (p : G.Walk u v) (H : SimpleGraph V) :=
  (starts (marks p H)).filter (fun i => stepEdge p i ∉ H.edgeSet)

def used (p : G.Walk u v) (H : SimpleGraph V) :=
  (starts (marks p H)).filter (fun i => stepEdge p i ∈ H.edgeSet)

variable [Fintype V] [DecidableEq V]

theorem mark_count (H : SimpleGraph V) (hp : p.IsHamiltonian) :
    (marks p H).card = Nat.card H.support := by
  let L : Finset V := H.support.toFinite.toFinset
  have eq : (marks p H).image p.getVert = L := by
    ext x
    rw [Finset.mem_image,show L = H.support.toFinite.toFinset from rfl,Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact (mem_marks.mp hk).2
    · intro hx
      obtain ⟨k,h,le⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support x)
      exact ⟨k,mem_marks.mpr ⟨le,h.symm ▸ hx⟩,h⟩
  have inj : Set.InjOn p.getVert (↑(marks p H)) :=
    fun _ hi _ hj h => hp.isPath.getVert_injOn (mem_marks.mp hi).1 (mem_marks.mp hj).1 h
  rw [← Finset.card_image_of_injOn inj,eq]
  simp [L]

theorem used_count (H : SimpleGraph V) (hp : p.IsPath) :
    (used p H).card = (p.edges.toFinset ∩ edges H).card := by
  have eq : (used p H).image (stepEdge p) = p.edges.toFinset ∩ edges H := by
    ext e
    rw [Finset.mem_image,Finset.mem_inter,List.mem_toFinset,mem_edges]
    constructor
    · rintro ⟨k,hk,rfl⟩
      obtain ⟨hi,h⟩ := Finset.mem_filter.mp hk
      exact ⟨p.mk_mem_edges_iff_exists.mpr ⟨k,start_lt hi,rfl⟩,h⟩
    · induction e using Sym2.ind with
      | _ x y =>
        rintro ⟨he,h⟩
        obtain ⟨k,hk,eq⟩ := p.mk_mem_edges_iff_exists.mp he
        have hmem : stepEdge p k ∈ H.edgeSet := by rw [stepEdge,eq]; exact h
        have adj : H.Adj (p.getVert k) (p.getVert (k+1)) := hmem
        have ini : k ∈ starts (marks p H) :=
          mem_starts.mpr ⟨mem_marks.mpr ⟨hk.le,adj.mem_support_left⟩,k+1,
            mem_marks.mpr ⟨hk,adj.mem_support_right⟩,by omega⟩
        exact ⟨k,Finset.mem_filter.mpr ⟨ini,hmem⟩,eq⟩
  have inj : Set.InjOn (stepEdge p) (↑(used p H)) :=
    fun _ hi _ hj h => step_inj hp (start_lt (Finset.mem_filter.mp hi).1)
      (start_lt (Finset.mem_filter.mp hj).1) h
  rw [← Finset.card_image_of_injOn inj,eq]

omit [Fintype V] [DecidableEq V] in
theorem partition_count (p : G.Walk u v) (H : SimpleGraph V) :
    (free p H).card + (used p H).card = (marks p H).card - 1 := by
  rw [← start_count,add_comm]
  exact Finset.card_filter_add_card_filter_not ..

theorem free_count (H : SimpleGraph V) (hp : p.IsHamiltonian) :
    (free p H).card = Nat.card H.support - (p.edges.toFinset ∩ edges H).card - 1 := by
  have c := partition_count p H
  rw [mark_count H hp,used_count H hp.isPath] at c
  omega

theorem free_length (H : SimpleGraph V) (hp : p.IsHamiltonian) :
    Nat.card H.support + (∑ i ∈ free p H, (following (marks p H) i - i)) ≤
      Nat.card V + (free p H).card := by
  let f (i : Nat) := following (marks p H) i - i
  have low : (used p H).card ≤ ∑ i ∈ used p H, f i := by
    calc
      _ = ∑ _ ∈ used p H, (1 : Nat) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have := (next_bounds (Finset.mem_filter.mp hi).1).1
        unfold f
        omega
  have total : (∑ i ∈ used p H, f i) + (∑ i ∈ free p H, f i) ≤ p.length := by
    unfold used free
    rw [Finset.sum_filter_add_sum_filter_not]
    exact gap_total (fun _ h => (mem_marks.mp h).1)
  have c := partition_count p H
  rw [mark_count H hp] at c
  have n : p.length+1 = Nat.card V := by
    rw [← Walk.length_support,hp.length_support,Nat.card_eq_fintype_card]
  change Nat.card H.support + (∑ i ∈ free p H, f i) ≤ Nat.card V + (free p H).card
  omega

end

end Multiplicidad.Tramos
