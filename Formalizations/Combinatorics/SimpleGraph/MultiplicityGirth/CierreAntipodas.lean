/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PaseosAntipodas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Cierre de dos caminos hamiltonianos por la misma arista

En un grafo simple de al menos tres vértices, si los extremos
de una familia de caminos hamiltonianos son adyacentes, cerrar por
esa arista da ciclos hamiltonianos. La arista de cierre es nueva
en cada fila, de modo que se preserva la distinción de conjuntos
de aristas. La aplicación a las columnas con p=0 da dos ciclos
hamiltonianos distintos. La cota de cintura se trata por separado.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Cierre común y verificación del testigo cíclico en SimpleGraph.

## Main results

* `close_rows`: Se conserva la distinción al añadir una arista común de cierre.
* `closed_rows`: Los dos ciclos hamiltonianos del testigo antipodal.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}

theorem close_rows [Finite V] (size : 3 ≤ Nat.card V) (ab : G.Adj b a)
    (W : I → G.Walk a b) (hw : ∀ i, (W i).IsHamiltonian)
    (inj : Function.Injective (fun i => (W i).edges.toFinset)) :
    ∃ U : I → G.Walk b b, (∀ i, (U i).IsHamiltonianCycle) ∧
      Function.Injective (fun i => (U i).edges.toFinset) := by
  let _ : Fintype V := Fintype.ofFinite V
  have fresh (i : I) : s(b,a) ∉ (W i).edges := by
    intro h
    rw [Sym2.eq_swap] at h
    have d := (hw i).isPath.length_eq_one_of_mem_edges h
    have e := (hw i).length_eq
    rw [Nat.card_eq_fintype_card] at size
    omega
  refine ⟨fun i => Walk.cons ab (W i),?_,?_⟩
  · intro i
    apply Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    refine ⟨(Walk.cons_isCycle_iff (W i) ab).mpr ⟨(hw i).isPath,fresh i⟩,?_⟩
    intro x
    rw [Walk.support_cons]
    exact List.mem_cons_of_mem _ ((hw i).mem_support x)
  · intro i j h
    apply inj
    have eq := congrArg (fun s : Finset (Sym2 V) => s.erase s(b,a)) h
    simpa [fresh] using eq

theorem board_large {r : Nat} {L : Nat → Nat} (hr : 2 ≤ r) (pos : ∀ i, 0 < L i) :
    4 ≤ Nat.card (NodesOf r L) := by
  rw [board_size]
  calc
    4 ≤ ∑ _ ∈ Finset.range r, (2 : Nat) := by
      rw [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]
      omega
    _ ≤ _ := Finset.sum_le_sum (fun i _ => Nat.succ_le_succ (pos i))

theorem closed_rows {r : Nat} {L : Nat → Nat} (hr : 2 ≤ r) (odd : r=2 ∨ r%2=1)
    (pos : ∀ i, 0 < L i) :
    ∃ (b : NodesOf r L) (U : Bool → (lattice r 0 L).Walk b b),
      (∀ i, (U i).IsHamiltonianCycle) ∧
      Function.Injective (fun i => (U i).edges.toFinset) := by
  obtain ⟨a,b,W,ha,hb,hw,inj⟩ := open_rows hr odd (show 0 ≤ 1 by decide) pos (Or.inl rfl)
  let _ : Finite (NodesOf r L) := finite_board r L
  have size := board_large hr pos
  have step : (lattice r 0 L).Adj b a := by
    refine ⟨?_,Or.inr ?_⟩
    · intro h
      rw [h,ha] at hb
      contradiction
    change Wire r 0 L a.val b.val
    rw [ha,hb]
    exact vertical (Nat.zero_le _) (by omega) (pos 0)
  exact ⟨b,close_rows (by omega) step W hw inj⟩

end Multiplicidad.Pareja
