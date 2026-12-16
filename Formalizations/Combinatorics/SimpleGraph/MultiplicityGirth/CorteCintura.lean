/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CorteTramos
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Los potenciales de corte certifican la cintura extendida

Si toda subrelación simétrica no vacía permite separar una de sus
aristas por un potencial con salto de al menos g−1, y variación a lo sumo
uno en todas las otras, toda trayectoria cerrada sin aristas repetidas
y no vacía tiene longitud al menos g. En particular g acota inferiormente
la cintura extendida de todo grafo simple incluido de forma inyectiva.
No se requieren finitud ni hipótesis de conexión.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Puente del certificado de 0079 a SimpleGraph.egirth. Se trabaja con las aristas no orientadas del recorrido de Mathlib.

## Main results

* `Safe.pull`: Transporte del certificado a través de una aplicación inyectiva.
* `Safe.closed`: Longitud mínima de un recorrido cerrado no vacío sin aristas repetidas.
* `Safe.egirth`: El criterio implica la cota de cintura extendida.
-/

@[expose] public section

namespace Multiplicidad.Corte

open SimpleGraph
open scoped ENat

variable {V A : Type} {g : Nat} {E : V → V → Prop} {G : SimpleGraph A}

theorem Safe.pull (h : Safe g E) {R : A → A → Prop} (p : A → V) (hp : Function.Injective p)
    (sub : ∀ {x y}, R x y → E (p x) (p y)) : Safe g R := by
  intro S sym little nonempty
  let T : V → V → Prop := fun u v => ∃ x y, S x y ∧ p x = u ∧ p y = v
  have ts : ∀ {u v}, T u v → T v u := by
    rintro u v ⟨x,y,s,rfl,rfl⟩
    exact ⟨y,x,sym s,rfl,rfl⟩
  have tl : ∀ {u v}, T u v → E u v := by
    rintro u v ⟨x,y,s,rfl,rfl⟩
    exact sub (little s)
  obtain ⟨a,b,ab⟩ := nonempty
  obtain ⟨_,_,⟨x,y,s,rfl,rfl⟩,f,jump,rest⟩ := h T ts tl ⟨_,_,a,b,ab,rfl,rfl⟩
  refine ⟨_,_,s,fun v => f (p v),jump,?_⟩
  intro u v uv
  rcases rest (p u) (p v) ⟨u,v,uv,rfl,rfl⟩ with (⟨e,d⟩|⟨e,d⟩)|lip
  · exact Or.inl (Or.inl ⟨hp e,hp d⟩)
  · exact Or.inl (Or.inr ⟨hp e,hp d⟩)
  · exact Or.inr lip

theorem along_walk (f : A → Nat) {a b : A} (p : G.Walk a b)
    (h : ∀ x y, s(x,y) ∈ p.edges → UnitGap (f x) (f y)) :
    f a ≤ f b + p.length ∧ f b ≤ f a + p.length := by
  induction p with
  | nil => simp
  | @cons u w v e p ih =>
    rw [Walk.edges_cons] at h
    obtain ⟨s,t⟩ := h u w (List.mem_cons_self ..)
    obtain ⟨m,n⟩ := ih (fun x y h' => h x y (List.mem_cons_of_mem _ h'))
    rw [Walk.length_cons]
    omega

theorem bypass (f : A → Nat) {a b x y : A} (p : G.Walk a b)
    (nd : p.edges.Nodup) (seen : s(x,y) ∈ p.edges)
    (lip : ∀ u v, s(u,v) ∈ p.edges → s(x,y) ≠ s(u,v) → UnitGap (f u) (f v)) :
    f y + f a + 1 ≤ f x + f b + p.length ∨ f y + f b + 1 ≤ f x + f a + p.length := by
  induction p with
  | nil => simp at seen
  | @cons u w v e p ih =>
    rw [Walk.edges_cons] at nd seen lip
    rw [Walk.length_cons]
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp seen with here | later
    · have h := along_walk f p (fun a b hab => lip a b (List.mem_cons_of_mem _ hab)
        (fun eq => fresh ((here.symm.trans eq).symm ▸ hab)))
      rcases Sym2.eq_iff.mp here with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    · have ne : s(x,y) ≠ s(u,w) := fun eq => fresh (eq ▸ later)
      obtain ⟨s,t⟩ := lip u w (List.mem_cons_self ..) ne
      have hh := ih tail later (fun a b hab => lip a b (List.mem_cons_of_mem _ hab))
      omega

theorem Safe.closed (h : Safe g G.Adj) {a : A} (p : G.Walk a a)
    (nd : p.edges.Nodup) (pos : 0 < p.length) : g ≤ p.length := by
  let S : A → A → Prop := fun x y => s(x,y) ∈ p.edges
  have sym : ∀ {x y}, S x y → S y x := by
    intro x y he
    simpa only [S, Sym2.eq_swap] using he
  have sub : ∀ {x y}, S x y → G.Adj x y := fun he => p.adj_of_mem_edges he
  have hit : ∃ x y, S x y := by
    obtain ⟨e,he⟩ := List.exists_mem_of_length_pos (by rw [Walk.length_edges]; exact pos :
      0 < p.edges.length)
    induction e using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,he⟩
  obtain ⟨x,y,xy,f,jump,rest⟩ := h S sym sub hit
  have q := bypass f p nd xy (by
    intro u v huv ne
    rcases rest u v huv with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|d
    · exact False.elim (ne rfl)
    · exact False.elim (ne (Sym2.eq_swap ..))
    · exact d)
  omega

theorem Safe.egirth (h : Safe g G.Adj) : (g : ℕ∞) ≤ G.egirth := by
  apply le_egirth.mpr
  intro x w hw
  exact ENat.natCast_le_natCast.mpr (h.closed w hw.isCircuit.isTrail.edges_nodup
    (lt_of_lt_of_le (by decide : 0 < 3) hw.isCircuit.three_le_length))

end Multiplicidad.Corte
