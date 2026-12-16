/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.BettiVariable

/-!
# Cuotas enteras en el grafo variable y aristas omitidas

En un grafo simple finito se toman conjuntos de aristas de caminos de
Hamilton con extremos comunes o de ciclos de Hamilton. Primero se cuentan
las aristas incidentes en cualquier recorrido sin repeticiones de aristas.
Para las familias indicadas, las aristas exteriores al grafo variable están
fijas. Por tanto cada vértice de su soporte lleva una cuota constante, uno
o dos, estrictamente menor que su grado. Se acota también el tamaño del
grafo variable por el número total de omisiones. Los enlaces comunes y la
estimación métrica se tratan por separado.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Primer paso de la estimación de orden para varias selecciones. Las incidencias se cuentan sobre los naturales, antes de reducirlas módulo dos.

## Main results

* `trail_degree`: Fórmula exacta de incidencias por vértice en un recorrido sin aristas repetidas.
* `path_rule`: Cuotas totales constantes para los caminos de Hamilton de extremos dados.
* `cycle_rule`: Cuotas totales constantes para los ciclos de Hamilton.
* `quota`: Cuota variable entre uno y dos y menor que el grado variable.
* `missing`: Cota por las omisiones respecto de la unión.
-/

@[expose] public section

namespace Multiplicidad.Cuota

open SimpleGraph Multiplicidad.Betti
open scoped Classical
noncomputable section

variable {V ι : Type} [DecidableEq V] {G : SimpleGraph V}

def star (s : Finset (Sym2 V)) (x : V) := s.filter (fun e => x ∈ e)
def hits (s : Finset (Sym2 V)) (x : V) := (star s x).card
def mark (x y : V) : Nat := if x = y then 1 else 0

theorem hit_insert (x u v : V) (hne : u ≠ v) (s : Finset (Sym2 V)) (h : s(u,v) ∉ s) :
    hits (insert s(u,v) s) x = hits s x + mark x u + mark x v := by
  have hno : s(u,v) ∉ star s x := fun e => h (Finset.mem_filter.mp e).1
  unfold hits
  rw [star, Finset.filter_insert]
  change (if x ∈ s(u,v) then insert s(u,v) (star s x) else star s x).card = _
  by_cases hu : x = u
  · subst x
    simp [mark, hne, hno, Sym2.mem_iff]
  · by_cases hv : x = v
    · subst x
      simp [mark, hu, hno, Sym2.mem_iff]
    · simp [mark, hu, hv, Sym2.mem_iff]

theorem trail_degree {u v : V} (p : G.Walk u v) (hp : p.edges.Nodup) (x : V) :
    hits p.edges.toFinset x + mark x u + mark x v = 2 * p.support.count x := by
  induction p with
  | nil =>
    by_cases h : x = u <;> simp [hits, star, mark, h] <;> grind
  | @cons u w v h p ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hp
    have nf : s(u,w) ∉ p.edges.toFinset := by simpa using hp.1
    rw [Walk.edges_cons, List.toFinset_cons, hit_insert x u w h.ne _ nf,
      Walk.support_cons, List.count_cons]
    have hi := ih hp.2
    have hm : (if (u == x) then 1 else 0) = mark x u := by
      simp only [mark, beq_iff_eq]
      split <;> split <;> grind
    rw [hm]
    omega

def Same (S : ι → Finset (Sym2 V)) : Prop :=
  ∀ i j x, hits (S i) x = hits (S j) x ∧ hits (S i) x ≤ 2

theorem path_rule {u v : V} (p : ι → G.Walk u v) (hp : ∀ i, (p i).IsHamiltonian) :
    Same (fun i => (p i).edges.toFinset) := by
  intro i j x
  have local_rule (k : ι) := trail_degree _ (hp k).isPath.isTrail.edges_nodup x
  have hk (k : ι) : hits (p k).edges.toFinset x + mark x u + mark x v = 2 := by
    simpa only [hp k x, Nat.mul_one] using local_rule k
  have hi := hk i
  have hj := hk j
  change hits (p i).edges.toFinset x = hits (p j).edges.toFinset x ∧ hits (p i).edges.toFinset x ≤ 2
  omega

theorem closed_rule {v : V} (p : G.Walk v v) (hp : p.IsHamiltonianCycle) (x : V) :
    hits p.edges.toFinset x = 2 := by
  have all := trail_degree p hp.isCycle.isCircuit.isTrail.edges_nodup x
  have tail := hp.isHamiltonian_tail x
  cases p with
  | nil => exact False.elim (hp.ne_nil rfl)
  | @cons u w v h p =>
    rw [Walk.support_tail_of_not_nil _ (by simp), Walk.support_cons, List.tail_cons] at tail
    rw [Walk.support_cons, List.count_cons, tail] at all
    simp only [mark, beq_iff_eq] at all
    by_cases e : v = x
    · subst x
      simp only [↓reduceIte] at all
      omega
    · simp only [ite_eq_right e, ite_eq_right (Ne.symm e)] at all
      omega

theorem cycle_rule (v : ι → V) (p : ∀ i, G.Walk (v i) (v i))
    (hp : ∀ i, (p i).IsHamiltonianCycle) : Same (fun i => (p i).edges.toFinset) := by
  intro i j x
  simp only [closed_rule _ (hp i) x, closed_rule _ (hp j) x, le_refl, and_self]

variable [Fintype V]

def edges (H : SimpleGraph V) : Finset (Sym2 V) := H.edgeSet.toFinite.toFinset

omit [DecidableEq V] in
@[simp] theorem mem_edges {H : SimpleGraph V} {e : Sym2 V} :
    e ∈ edges H ↔ e ∈ H.edgeSet := Set.Finite.mem_toFinset _

omit [DecidableEq V] in
theorem size (H : SimpleGraph V) : (edges H).card = Nat.card H.edgeSet :=
  (Set.ncard_eq_toFinset_card H.edgeSet).symm.trans (Nat.card_coe_set_eq _).symm

variable (S : ι → Finset (Sym2 V))

theorem common (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) (i j : ι) :
    S i \ edges (variableGraph S) = S j \ edges (variableGraph S) := by
  ext e
  by_cases h : e ∈ (variableGraph S).edgeSet
  · simp [h]
  · simp [h, flag_eq.mp (fixed_off S hs h i j)]

omit [Fintype V] in
theorem divide (s E : Finset (Sym2 V)) (x : V) :
    hits (s \ E) x + hits (s ∩ E) x = hits s x := by
  have a : star (s \ E) x = star s x \ E := by ext; simp [star]; tauto
  have b : star (s ∩ E) x = star s x ∩ E := by ext; simp [star]; tauto
  unfold hits
  rw [a, b, Finset.card_sdiff_add_card_inter]

theorem quota (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) (hr : Same S)
    (x : V) (hx : x ∈ (variableGraph S).support) (i : ι) :
    let E := edges (variableGraph S)
    let q := hits (S i ∩ E) x
    1 ≤ q ∧ q ≤ 2 ∧ q < hits E x ∧ ∀ j, hits (S j ∩ E) x = q := by
  let E := edges (variableGraph S)
  have heq (j : ι) : hits (S j ∩ E) x = hits (S i ∩ E) x := by
    have d := divide (S j) E x
    rw [show S j \ E = S i \ E from common S hs j i, (hr j i x).1] at d
    exact Nat.add_left_cancel (d.trans (divide (S i) E x).symm)
  obtain ⟨y,hxy⟩ := (variableGraph S).mem_support.mp hx
  have ev : s(x,y) ∈ (variableGraph S).edgeSet := hxy
  have eh : s(x,y) ∈ E := mem_edges.mpr ev
  rw [variableGraph, edgeSet_fromEdgeSet] at ev
  obtain ⟨⟨j,k,hj,hk⟩,_⟩ := ev
  change 1 ≤ hits (S i ∩ E) x ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, heq⟩
  · rw [← heq j]
    exact Finset.card_pos.mpr ⟨s(x,y), by simp [star, hj, eh]⟩
  · have := divide (S i) E x
    change hits (S i ∩ E) x ≤ 2
    have := (hr i i x).2
    omega
  · change hits (S i ∩ E) x < hits E x
    rw [← heq k]
    apply Finset.card_lt_card
    have hs' : star (S k ∩ E) x ⊆ star E x := by
      intro e he
      simp [star] at he ⊢
      exact ⟨he.1.2,he.2⟩
    exact (Finset.ssubset_iff_of_subset hs').mpr
      ⟨s(x,y), by simp [star, eh], by simp [star, hk]⟩

/-- El conjunto ambiente puede contener aristas además de las de la unión. -/
theorem missing [Fintype ι] (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet)
    (r : Nat) (hr : ∀ i, (S i).card = r) :
    Nat.card (variableGraph S).edgeSet ≤ Fintype.card ι * (Nat.card G.edgeSet - r) := by
  let O := fun i => edges G \ S i
  have sub : edges (variableGraph S) ⊆ Finset.univ.biUnion O := by
    intro e he
    rw [mem_edges, variableGraph, edgeSet_fromEdgeSet] at he
    obtain ⟨⟨i,j,hi,hj⟩,_⟩ := he
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
      Finset.mem_sdiff.mpr ⟨mem_edges.mpr (hs i e hi),hj⟩⟩
  have cnt (i : ι) : (O i).card = Nat.card G.edgeSet - r := by
    have subset : S i ⊆ edges G := fun e he => mem_edges.mpr (hs i e he)
    unfold O
    rw [Finset.card_sdiff_of_subset subset, hr, size]
  rw [← size]
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  simp [cnt]

end

end Multiplicidad.Cuota
