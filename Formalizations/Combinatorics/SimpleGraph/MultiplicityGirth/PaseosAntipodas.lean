/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RecorridoAntipodas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.OrdenHamilton

/-!
# Dos caminos hamiltonianos en la tabla de enlaces antipodales

Para r impar o r=2, longitudes positivas y p=0 o p=1, el grafo
finito de las columnas contiene dos caminos hamiltonianos entre los
vértices (0,0) y (0,1). Si p=1 la primera columna tiene longitud
contable uno y se excluye su arista. Si p=0 se abrirá el ciclo en
dicha arista. Las dos listas determinan conjuntos de aristas distintos.
Aquí no se ha supuesto ni obtenido una cota sobre la cintura.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Realización en SimpleGraph mediante OrdenHamilton y el testigo de la pareja.

## Main results

* `board_size`: Número de vértices en función de las longitudes.
* `rows_distinct`: Los dos órdenes usan conjuntos de pares distintos.
* `open_rows`: Dos caminos hamiltonianos con los mismos extremos en el grafo finito.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Traza

abbrev NodesOf (r : Nat) (L : Nat → Nat) := Nodes (board r L)

def lattice (r p : Nat) (L : Nat → Nat) : SimpleGraph (NodesOf r L) :=
  SimpleGraph.fromRel (fun x y => Wire r p L x.val y.val)

variable {r p : Nat} {L : Nat → Nat}

theorem finite_board (r : Nat) (L : Nat → Nat) : Finite (NodesOf r L) := by
  let l : List (NodesOf r L) := (board r L).attach
  let _ : Fintype (NodesOf r L) := Fintype.ofList l (by intro x; simp [l])
  infer_instance

theorem board_size (r : Nat) (L : Nat → Nat) :
    Nat.card (NodesOf r L) = ∑ i ∈ Finset.range r, (L i+1) :=
  (order_card _ (board_nodup r L)).trans (board_length r L)

theorem lattice_edge {x y : NodesOf r L} (h : (lattice r p L).Adj x y) :
    Wire r p L x.val y.val := by
  rcases h with ⟨_,h|h⟩
  · exact h
  · exact h.symm

theorem rows_distinct (hr : 2 ≤ r) (odd : r=2 ∨ r%2=1) (hp : p ≤ 1) (hz : 0 < L 0)
    (term : p = 0 ∨ L 0 = 1) (hl : 0 < L (r-1)) :
    Function.Injective (fun c : Bool => fun x y => Uses x y (row r L c)) := by
  intro c d h
  have nd (b) := (row_perm hr L b).nodup_iff.mpr (board_nodup r L)
  have eq := unique_order (nd c) (nd d) rfl
    (fun x y => Iff.of_eq (congrFun (congrFun h x) y))
  have eq' := congrArg List.head? (List.cons.inj eq).2
  have first := fun b => (row_chain hr odd hp hz term b).2.2.2
  rw [first c,first d] at eq'
  have one := port_first L (show 1 < r by omega)
  have other : port r L (2*r-1) = (r-1,L (r-1)) := by
    rw [show 2*r-1 = r+(r-1) by omega,port_second]
  cases c <;> cases d <;> simp only [Bool.false_eq_true,↓reduceIte,one,other,
    Option.some.injEq,Prod.mk.injEq] at eq' <;> first | rfl | omega

theorem rows_inside (hr : 2 ≤ r) (odd : r=2 ∨ r%2=1) (hp : p ≤ 1)
    (hz : 0 < L 0) (term : p = 0 ∨ L 0 = 1) :
    unionGraph (board r L) (row r L) ≤ lattice r p L := by
  intro x y h
  have one (red : Bool) := (row_chain hr odd hp hz term red).1
  rcases h with ⟨ne,⟨b,t⟩|⟨b,t⟩⟩
  · exact ⟨ne,Or.inl (uses_chain Wire.symm (one b) t)⟩
  · exact ⟨ne,Or.inr (uses_chain Wire.symm (one b) t)⟩

theorem open_rows (hr : 2 ≤ r) (odd : r=2 ∨ r%2=1) (hp : p ≤ 1) (pos : ∀ i, 0 < L i)
    (term : p = 0 ∨ L 0 = 1) :
    ∃ (a b : NodesOf r L) (W : Bool → (lattice r p L).Walk a b),
      a.val = (0,0) ∧ b.val = (0,1) ∧ (∀ c, (W c).IsHamiltonian) ∧
      Function.Injective (fun c => (W c).edges.toFinset) := by
  have belongs (j) (hj : j ≤ L 0) : (0,j) ∈ board r L :=
    List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩
  let a : NodesOf r L := ⟨(0,0),belongs 0 (Nat.zero_le _)⟩
  let b : NodesOf r L := ⟨(0,1),belongs 1 (pos 0)⟩
  have ends (c) := (row_chain hr odd hp (pos 0) term c).2
  obtain ⟨W,hw,inj⟩ := realise (board r L) (row r L) (board_nodup _ _) (row_perm hr L)
    a b (fun c => ⟨(ends c).1,(ends c).2.1⟩) (rows_distinct hr odd hp (pos 0) term (pos _))
  have sub := rows_inside hr odd hp (pos 0) term
  refine ⟨a,b,fun c => (W c).mapLe sub,rfl,rfl,?_,?_⟩
  · exact fun c => (Walk.isHamiltonian_mapLe sub).mpr (hw c)
  · simpa only [Walk.edges_mapLe_eq_edges] using inj

end Multiplicidad.Pareja
