/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.OrdenDeCamino
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.List.Count
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# De listas de vértices a caminos de Hamilton de su unión

Se parte de una lista sin repeticiones y de una familia de sus permutaciones
con extremos comunes. Se toma como vértices el subtipo de las etiquetas que
aparecen y como adyacencia la unión de los pasos sin orientación. Se obtiene
una familia de verdaderos caminos de Hamilton en un grafo simple de ese orden.
La inyectividad por pasos se transfiere a los conjuntos de aristas de Mathlib.
No se asume ni se concluye una cota para la cintura.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Transporte de recorridos sobre tipos de etiquetas que pueden ser infinitos a un subtipo finito, para la construcción de caminos.

## Main results

* `walk_edges`: Correspondencia entre pasos no orientados y aristas de Mathlib.
* `order_card`: El orden de la unión coincide con la longitud enumerada.
* `realise`: Realización con los mismos extremos, sin identificar dos conjuntos de aristas.
-/

@[expose] public section

namespace Multiplicidad.Traza

open SimpleGraph
variable {A V ι : Type}

theorem uses_flip {x y : A} {l : List A} (h : Uses x y l) : Uses y x l := by
  induction l with
  | nil => exact False.elim h
  | cons u us ih =>
    cases us with
    | nil => exact False.elim h
    | cons v vs =>
      rcases h with q|q|q
      · exact Or.inr (Or.inl q.symm)
      · exact Or.inl q.symm
      · exact Or.inr (Or.inr (ih q))

theorem uses_chain {R : A → A → Prop} (sym : ∀ {x y}, R x y → R y x)
    {x y : A} {l : List A} (hl : l.IsChain R) (h : Uses x y l) : R x y := by
  induction l with
  | nil => exact False.elim h
  | cons u us ih =>
    cases us with
    | nil => exact False.elim h
    | cons v vs =>
      obtain ⟨step,rest⟩ := List.isChain_cons_cons.mp hl
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|q
      · exact step
      · exact sym step
      · exact ih rest q

theorem chain_uses (l : List A) {R : A → A → Prop}
    (h : ∀ x y, Uses x y l → R x y) : l.IsChain R := by
  induction l with
  | nil => simp
  | cons u us ih =>
    cases us with
    | nil => simp
    | cons v vs =>
      exact List.isChain_cons_cons.mpr ⟨h u v (Or.inl ⟨rfl,rfl⟩),
        ih (fun x y q => h x y (Or.inr (Or.inr q)))⟩

theorem use_self (l : List A) (hn : l.Nodup) (x : A) : ¬ Uses x x l := by
  have rel : l.IsChain (· ≠ ·) := hn.isChain
  exact fun h => (uses_chain (fun h => Ne.symm h) rel h) rfl

theorem map_use (f : A → V) {l : List A} {x y : A} (h : Uses x y l) :
    Uses (f x) (f y) (l.map f) := by
  induction l with
  | nil => exact False.elim h
  | cons u us ih =>
    cases us with
    | nil => exact False.elim h
    | cons v vs =>
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|q
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
      · exact Or.inr (Or.inr (ih q))

theorem walk_edges {G : SimpleGraph A} (f : A → V) {a b : A} (p : G.Walk a b) (x y : V) :
    Uses x y (p.support.map f) ↔ s(x,y) ∈ p.edges.map (Sym2.map f) := by
  induction p with
  | nil => simp [Uses]
  | @cons u w v h p ih =>
    have ex : ∃ t, p.support = w::t := List.head?_eq_some_iff.mp (by
      rw [List.head?_eq_some_head p.support_ne_nil, p.head_support])
    obtain ⟨t,ht⟩ := ex
    rw [Walk.support_cons, Walk.edges_cons, ht, List.map_cons, List.map_cons,
      Uses, List.map_cons (l := p.edges), List.mem_cons]
    rw [ht, List.map_cons] at ih
    simp only [Sym2.map_mk, Sym2.eq_iff, ih]
    tauto

abbrev Nodes (l : List V) := {v : V // v ∈ l}

def unionGraph (l : List V) (path : ι → List V) : SimpleGraph (Nodes l) :=
  SimpleGraph.fromRel (fun x y => ∃ c, Uses x.val y.val (path c))

theorem order_card (l : List V) (hn : l.Nodup) : Nat.card (Nodes l) = l.length := by
  let f : Fin l.length → Nodes l := fun j => ⟨l.get j, List.get_mem l j⟩
  have inj : Function.Injective f := fun _ _ h =>
    List.nodup_iff_injective_get.mp hn (congrArg Subtype.val h)
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp x.property
    exact ⟨i,Subtype.ext hi⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩), Nat.card_fin]

variable [DecidableEq V] (l : List V) (path : ι → List V)

theorem realise (hn : l.Nodup) (perm : ∀ c, (path c).Perm l) (a b : Nodes l)
    (ends : ∀ c, (path c).head? = some a.val ∧ (path c).getLast? = some b.val)
    (inj : Function.Injective (fun c : ι => fun x y => Uses x y (path c))) :
    ∃ p : ι → (unionGraph l path).Walk a b,
      (∀ c, (p c).IsHamiltonian) ∧ Function.Injective (fun c => (p c).edges.toFinset) := by
  let G := unionGraph l path
  have one (c : ι) : ∃ p : G.Walk a b, p.support.map Subtype.val = path c := by
    let row : List (Nodes l) := (path c).attachWith (· ∈ l)
      (fun x hx => (perm c).mem_iff.mp hx)
    have proj : row.map Subtype.val = path c := List.attachWith_map_subtype_val _
    have nd : row.Nodup := List.Nodup.of_map Subtype.val (by
      rw [proj]
      exact (perm c).nodup_iff.mpr hn)
    have chain : row.IsChain G.Adj := by
      apply chain_uses
      intro x y h
      have ne : x ≠ y := by
        intro he
        subst y
        exact use_self row nd x h
      have u := map_use Subtype.val h
      rw [proj] at u
      exact ⟨ne,Or.inl ⟨c,u⟩⟩
    obtain ⟨h₁,h₂⟩ := ends c
    rw [← proj, List.head?_map] at h₁
    rw [← proj, List.getLast?_map] at h₂
    have ne : row ≠ [] := by intro h; rw [h] at h₁; contradiction
    rw [List.head?_eq_some_head ne, Option.map_some] at h₁
    rw [List.getLast?_eq_some_getLast ne, Option.map_some] at h₂
    refine ⟨(Walk.ofSupport row ne chain).copy (Subtype.ext (Option.some.inj h₁))
      (Subtype.ext (Option.some.inj h₂)),?_⟩
    rw [Walk.support_copy, Walk.support_ofSupport]
    exact proj
  choose p hp using one
  refine ⟨p,?_,?_⟩
  · intro c
    have q : ((p c).support.map Subtype.val).Perm l := by rw [hp]; exact perm c
    refine Walk.isHamiltonian_iff_isPath_and_forall_mem_support.mpr ⟨Walk.IsPath.mk'
      (List.Nodup.of_map Subtype.val (q.nodup_iff.mpr hn)), ?_⟩
    intro v
    have mem := q.mem_iff.mpr v.property
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
    exact (Subtype.ext eq : y = v) ▸ hy
  · intro c d h
    apply inj
    funext x y
    apply propext
    change Uses x y (path c) ↔ Uses x y (path d)
    rw [← hp, ← hp d, walk_edges, walk_edges, List.mem_map, List.mem_map]
    have he (e : Sym2 (Nodes l)) : e ∈ (p c).edges ↔ e ∈ (p d).edges := by
      change (p c).edges.toFinset = (p d).edges.toFinset at h
      rw [← List.mem_toFinset, ← List.mem_toFinset, h]
    simp only [he]

end Multiplicidad.Traza
