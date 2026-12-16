/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.VecinosCubica
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AccesoCobertura

/-!
# Corrección universal de una bifurcación de la tabla cúbica

Se fija un grafo cúbico simple sin triángulos, con n ≤ 16 vértices activos. Una fila es válida para un objetivo si toda realización de sus incidencias en ese grafo implica el objetivo. Si las filas del nivel siguiente son válidas y el comprobador booleano acepta una bifurcación, su fila también es válida. La prueba cubre tanto vecinos antiguos como nuevos, pudiendo iniciar otra componente. Se recupera el objetivo de una fila vacía.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Corrección matemática independiente de cómo se generen las tablas y de las decisiones de isomorfismo del programa externo.

## Main results

* `branch_sound`: La validez se conserva al remontar una bifurcación.
* `lift_table`: Ascenso de una tabla completa.
* `root_table`: Extracción del objetivo desde el patrón vacío.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

open Multiplicidad.Subdivision Multiplicidad.KWW
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E}
variable {n t a u v z : Nat} {s r : Sheet} {target : Prop}

def Solved (G : Multi V E) (target : Prop) (z : Nat) : Prop :=
  used z ≤ (active G).card → ∀ f, Picture G (used z) (matrix z) f → target

def Complete (G : Multi V E) (target : Prop) (s : Sheet) : Prop :=
  ∀ i, Solved G target (item s i)

theorem Picture.space {f : Nat → V} (h : Picture G t a f) {x : V} (hx : x ∈ active G)
    (fresh : ∀ i < t, f i ≠ x) : t < (active G).card := by
  let I := Finset.range t
  have inj : Set.InjOn f (↑I : Set Nat) :=
    fun i hi j hj eq => h.inj _ (Finset.mem_range.mp hi) _ (Finset.mem_range.mp hj) eq
  have sub : I.image f ⊂ active G := by
    refine ⟨?_,fun le => ?_⟩
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      exact h.activeAt _ (Finset.mem_range.mp hi)
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (le hx)
    exact fresh i (Finset.mem_range.mp hi) e
  have lt := Finset.card_lt_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_range] at lt
  exact lt

theorem child_solved (size : (active G).card = n) (small : n ≤ 16)
    (done : Complete G target s) (ht : t ≤ n) {count steps : Nat}
    (pass : visit n t a u s count steps 0 = true) (next : Next n t a u v)
    {f : Nat → V} (h : Picture G (freshSize t v) (attach a u v) f) : target := by
  have lt : freshSize t v ≤ n := by
    unfold freshSize
    rcases next with h|h <;> omega
  rcases visit_hit pass next with miss|⟨i,p,e,ok⟩
  · simp at miss
  obtain ⟨g,hg⟩ := relabel_picture h (lt.trans small) ok
  have applyRow := done i
  rw [Solved,e,size] at applyRow
  exact applyRow lt g hg

theorem branch_sound (hs : Simple G) (cub : Cubic G) (tri : TriangleFree G)
    (size : (active G).card = n) (small : n ≤ 16)
    (done : Complete G target s) (pass : branch n s z = true) : Solved G target z := by
  intro hk f h
  let u := script z &&& 15
  let t := freshSize (used z) u
  simp only [branch,Bool.and_eq_true,decide_eq_true_eq] at pass
  have hu : u < n := pass.1.1.1
  have ht : t ≤ n := by unfold t freshSize; omega
  have ut : u < t := by unfold t freshSize; omega
  obtain ⟨g,p⟩ := h.pivot (u := u) (by omega) pass.1.1.2
  have openRow : three (row (matrix z) u) = false := by
    have ok : (!three (row (matrix z) u)) = true := pass.1.2
    simpa using ok
  obtain ⟨x,hx,miss⟩ := p.missing hs cub (ht.trans small) ut openRow
  obtain ⟨activeX,adj⟩ := Finset.mem_filter.mp hx
  by_cases old : ∃ v < t, g v = x
  · obtain ⟨v,hv,rfl⟩ := old
    have next : Next n t (matrix z) u v :=
      Or.inl ⟨hv,p.openIndex hs cub tri (ht.trans small) ut hv adj miss⟩
    apply child_solved size small done ht pass.2 next (f := g)
    rw [freshSize,max_eq_left hv]
    exact p.addEdge (ht.trans small) ut hv adj
  push Not at old
  have room := p.space activeX old
  obtain ⟨l,q,keep,last⟩ := p.newLabel activeX old
  have next : Next n t (matrix z) u t := Or.inr ⟨rfl,by omega⟩
  apply child_solved size small done ht pass.2 next (f := l)
  rw [freshSize,max_eq_right (Nat.le_succ t)]
  apply q.addEdge (by omega) (by omega : u < t+1) (by omega : t < t+1)
  rwa [keep _ ut,last]

theorem lift_table (hs : Simple G) (cub : Cubic G) (tri : TriangleFree G)
    (size : (active G).card = n) (small : n ≤ 16)
    (done : Complete G target s) (pass : scan (branch n s) r = true) : Complete G target r :=
  fun i => branch_sound hs cub tri size small done (scan_item pass i)

theorem root_table (pos : 0 < (active G).card) (done : Complete G target s)
    (i : Nat) (empty : used (item s i) = 0) (zero : matrix (item s i) = 0) : target := by
  obtain ⟨x,_⟩ := Finset.card_pos.mp pos
  have start := done i
  rw [Solved,empty,zero] at start
  apply start (Nat.zero_le _) (fun _ => x)
  exact ⟨by simp,by simp,by simp,by simp⟩

end

end Multiplicidad.TablaCubica
