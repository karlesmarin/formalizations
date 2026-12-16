/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Incidencia
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Recorridos hamiltonianos y grafo variable

Se cuentan familias finitas no vacías en un grafo simple finito. Los caminos
tienen extremos comunes y los ciclos pueden estar basados en vértices distintos.
La distinción se hace por conjuntos de aristas sin orientación, como en el artículo.
Se obtiene la paridad de la lista de aristas sin repetición por inducción en el recorrido.
El grafo variable se construye a partir de las diferencias. El cálculo de componentes
y vértices descarta los aislados. No hace falta suponer conexidad, cintura ni un rango dado.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Proposición prop:betti, con la incidencia demostrada en Incidencia.

## Main results

* `trail_parity`: Frontera de un recorrido sin aristas repetidas.
* `hamilton_paths`: Cota k ≤ 2^b para caminos hamiltonianos.
* `hamilton_cycles`: La misma cota para ciclos hamiltonianos.
-/

@[expose] public section

namespace Multiplicidad.Betti

open SimpleGraph
noncomputable section

variable {V ι : Type} [DecidableEq V] {G : SimpleGraph V}

def flag (S : Finset (Sym2 V)) (e : Sym2 V) : ZMod 2 := if e ∈ S then 1 else 0

def variableGraph (S : ι → Finset (Sym2 V)) : SimpleGraph V :=
  fromEdgeSet {e | ∃ i j, e ∈ S i ∧ e ∉ S j}

theorem trail_parity {u v : V} (p : G.Walk u v) (hp : p.edges.Nodup) (x : V) :
    (∑ e ∈ p.edges.toFinset, pulse x e) = point x u + point x v := by
  induction p with
  | nil => simp [ZModModule.add_self]
  | @cons u w v a p ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hp
    have nf : s(u,w) ∉ p.edges.toFinset := by simpa using hp.1
    rw [Walk.edges_cons, List.toFinset_cons, Finset.sum_insert nf, pulse_pair x a.ne,
        ih hp.2, add_assoc, ← add_assoc (point x w), ZModModule.add_self, zero_add]

theorem flag_eq {S T : Finset (Sym2 V)} {e : Sym2 V} :
    flag S e = flag T e ↔ (e ∈ S ↔ e ∈ T) := by
  by_cases hs : e ∈ S <;> by_cases ht : e ∈ T <;> simp [flag, hs, ht]

theorem fixed_off (S : ι → Finset (Sym2 V)) (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet)
    {e : Sym2 V} (he : e ∉ (variableGraph S).edgeSet) (i j : ι) :
    flag (S i) e = flag (S j) e := by
  have one (a b : ι) (h : e ∈ S a) : e ∈ S b := by
    by_contra hb
    apply he
    rw [variableGraph, edgeSet_fromEdgeSet]
    exact ⟨⟨a,b,h,hb⟩, G.not_isDiag_of_mem_edgeSet (hs a e h)⟩
  exact flag_eq.mpr ⟨one i j, one j i⟩

variable [Fintype V] [Fintype ι] [Nonempty ι]

theorem sum_flags (S : Finset (Sym2 V)) (x : V) :
    (∑ e : Sym2 V, pulse x e * flag S e) = ∑ e ∈ S, pulse x e := by
  have hu : Finset.univ.filter (fun e => e ∈ S) = S := by ext; simp
  simp only [flag, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hu]

/-- Todas las familias de conjuntos con la misma frontera satisfacen la cota. -/
theorem equal_boundary (S : ι → Finset (Sym2 V)) (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet)
    (inj : Function.Injective S)
    (par : ∀ i j x, (∑ e ∈ S i, pulse x e) = ∑ e ∈ S j, pulse x e) :
    Fintype.card ι ≤ 2 ^ betti (variableGraph S) := by
  classical
  let H := variableGraph S
  let _ : Fintype H.support := Fintype.ofFinite _
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  let _ : Fintype (H.induce H.support).ConnectedComponent := Fintype.ofFinite _
  obtain ⟨t⟩ := ‹Nonempty ι›
  let F (i : ι) (e : H.edgeSet) := flag (S i) e.val - flag (S t) e.val
  apply incidence_bound H F
  · intro i j ij
    apply inj
    ext e
    apply flag_eq.mp
    by_cases h : e ∈ H.edgeSet
    · have eq : flag (S i) e - flag (S t) e = flag (S j) e - flag (S t) e := congrFun ij ⟨e,h⟩
      exact (sub_add_cancel _ (flag (S t) e)).symm.trans
        ((congrArg (· + flag (S t) e) eq).trans (sub_add_cancel _ _))
    · exact fixed_off S hs h i j
  · intro i
    funext x
    change (∑ e : H.edgeSet, pulse x.val e.val * F i e) = 0
    let d (e : Sym2 V) := pulse x.val e * (flag (S i) e - flag (S t) e)
    have hzero (e : Sym2 V) (ne : e ∉ Set.range (Subtype.val : H.edgeSet → Sym2 V)) : d e = 0 := by
      have off : e ∉ H.edgeSet := fun h => ne ⟨⟨e,h⟩,rfl⟩
      simp only [d, fixed_off S hs off i t, sub_self, mul_zero]
    rw [Fintype.sum_of_injective Subtype.val Subtype.val_injective _ d hzero (fun _ => rfl)]
    simp only [d, mul_sub, Finset.sum_sub_distrib, sum_flags, par i t, sub_self]

theorem hamilton_paths {u v : V} (p : ι → G.Walk u v)
    (ham : ∀ i, (p i).IsHamiltonian)
    (inj : Function.Injective (fun i => (p i).edges.toFinset)) :
    Fintype.card ι ≤ 2 ^ betti (variableGraph (fun i => (p i).edges.toFinset)) := by
  apply equal_boundary (G := G) _ _ inj
  · intro i j x
    exact (trail_parity _ (ham i).isPath.isTrail.edges_nodup x).trans
      (trail_parity _ (ham j).isPath.isTrail.edges_nodup x).symm
  · intro i e he
    exact (p i).edges_subset_edgeSet (List.mem_toFinset.mp he)

theorem hamilton_cycles (v : ι → V) (p : ∀ i, G.Walk (v i) (v i))
    (ham : ∀ i, (p i).IsHamiltonianCycle)
    (inj : Function.Injective (fun i => (p i).edges.toFinset)) :
    Fintype.card ι ≤ 2 ^ betti (variableGraph (fun i => (p i).edges.toFinset)) := by
  apply equal_boundary (G := G) _ _ inj
  · intro i j x
    rw [trail_parity _ (ham i).isCycle.isCircuit.isTrail.edges_nodup,
        trail_parity _ (ham j).isCycle.isCircuit.isTrail.edges_nodup,
        ZModModule.add_self, ZModModule.add_self]
  · intro i e he
    exact (p i).edges_subset_edgeSet (List.mem_toFinset.mp he)

end

end Multiplicidad.Betti
