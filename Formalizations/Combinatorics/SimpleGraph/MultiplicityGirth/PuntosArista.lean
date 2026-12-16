/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.BolasOctavos

/-!
# Posiciones de cuarto y de octavo a lo largo de un sendero

Una arista orientada y una distancia interior desde su origen
codifican un punto. Se prueba que una posición a dos o seis octavos se
representa como cuarto y que cualquier posición impar se representa como
primero o tercer octavo según una orientación adecuada. Cada posición
se alcanza desde todo vértice precedente con el coste correspondiente.
En un sendero un punto representado con el mismo código no puede aparecer
en dos posiciones distintas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Coordenadas finitas del producto de aristas y control de inyectividad sobre senderos sin aristas repetidas.

## Main results

* `find_quarter`: Representación de posiciones pares a distancia dos módulo cuatro.
* `find_eighth`: Representación de posiciones impares.
* `OnArc.unique`: Unicidad de la posición en un sendero.
* `OnArc.near`: Certificado de aproximación desde cualquier vértice anterior.
-/

@[expose] public section

namespace Multiplicidad.Tramos

open SimpleGraph

variable {V : Type} {H : SimpleGraph V} {x y : V}
variable {p : H.Walk x y} {d : H.Dart} {n m r : Nat}

def OnArc (p : H.Walk x y) (n : Nat) (d : H.Dart) (r : Nat) : Prop :=
  ∃ k < p.length,
    (d.fst = p.getVert k ∧ d.snd = p.getVert (k+1) ∧ n = 8*k+r) ∨
    (d.snd = p.getVert k ∧ d.fst = p.getVert (k+1) ∧ n+r = 8*(k+1))

theorem find_position (p : H.Walk x y) (hn : n < 8*p.length)
    (h : n%8 = r ∨ n%8+r = 8) : ∃ d : H.Dart, OnArc p n d r := by
  let k := n/8
  have bound : k < p.length := by omega
  let t : H.Dart := ⟨⟨p.getVert k,p.getVert (k+1)⟩,p.adj_getVert_succ bound⟩
  rcases h with l|u
  · exact ⟨t,k,bound,Or.inl ⟨rfl,rfl,by omega⟩⟩
  · exact ⟨t.symm,k,bound,Or.inr ⟨rfl,rfl,by omega⟩⟩

theorem find_quarter (p : H.Walk x y) (hn : n < 8*p.length) (h : n%4 = 2) :
    ∃ d : H.Dart, OnArc p n d 2 :=
  find_position p hn (by omega)

theorem find_eighth (p : H.Walk x y) (hn : n < 8*p.length) (h : n%2 = 1) :
    ∃ e : Eighth H, OnArc p n e.1 (offset e.2) := by
  by_cases small : n%8 = 1 ∨ n%8 + 1 = 8
  · obtain ⟨d,q⟩ := find_position p hn small
    exact ⟨(d,false),q⟩
  · obtain ⟨d,q⟩ := find_position (r := 3) p hn (by omega)
    exact ⟨(d,true),q⟩

theorem trail_index (h : p.IsTrail) {i j : Nat} (hi : i < p.length) (hj : j < p.length)
    (same : stepEdge p i = stepEdge p j) : i = j := by
  have a : i < p.edges.length := by simpa
  have b : j < p.edges.length := by simpa
  have eq : p.edges.get ⟨i,a⟩ = p.edges.get ⟨j,b⟩ := by
    change p.edges[i] = p.edges[j]
    rw [Walk.getElem_edges a,Walk.getElem_edges b]
    exact same
  exact congrArg Fin.val (h.edges_nodup.injective_get eq)

theorem OnArc.unique (ht : p.IsTrail) (a : OnArc p n d r) (b : OnArc p m d r) : n = m := by
  obtain ⟨i,hi,pa⟩ := a
  obtain ⟨j,hj,pb⟩ := b
  have eq : i = j := by
    apply trail_index ht hi hj
    unfold stepEdge
    rcases pa with ⟨u,v,_⟩|⟨u,v,_⟩ <;> rcases pb with ⟨s,t,_⟩|⟨s,t,_⟩ <;>
      rw [← u,← v,← s,← t] <;> exact Sym2.eq_swap
  subst j
  have ne := d.fst_ne_snd
  rcases pa with ⟨u,v,e⟩|⟨u,v,e⟩ <;> rcases pb with ⟨s,t,f⟩|⟨s,t,f⟩ <;>
    first | omega | grind

variable [DecidableEq V]

theorem reach_between (p : H.Walk x y) {i j : Nat} (h : i ≤ j) :
    Reach H (p.getVert i) (p.getVert j) (8*(j-i)) := by
  have r := Reach.walk ((p.drop i).take (j-i))
  rw [Walk.take_length,Walk.drop_getVert,Nat.add_sub_of_le h] at r
  exact r.grow (Nat.mul_le_mul_left 8 inf_le_left)

theorem OnArc.near (h : OnArc p n d r) (hr : 0 < r) (hu : r < 8)
    {i : Nat} (hi : 8*i ≤ n) : Near (p.getVert i) d r (n-8*i) := by
  obtain ⟨k,_,atK⟩ := h
  rcases atK with ⟨u,_,e⟩|⟨u,_,e⟩
  · left
    rw [u]
    exact ⟨_,reach_between p (show i ≤ k by omega),by omega⟩
  · right
    rw [u]
    exact ⟨_,reach_between p (show i ≤ k by omega),by omega⟩

theorem OnArc.from_start (h : OnArc p n d r) (hr : 0 < r) (hu : r < 8) :
    Near x d r n := by
  simpa using h.near hr hu (i := 0) (by omega)

end Multiplicidad.Tramos
