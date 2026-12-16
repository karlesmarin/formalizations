/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CierreAntipodas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Cintura18

/-!
# Orden y recorridos de los testigos para N y C

Para g≥3 se realizan en los órdenes del teorema dos caminos
hamiltonianos con extremos comunes o dos ciclos hamiltonianos con
conjuntos de aristas distintos. Se usa N=T₂. Para C se permiten
orígenes arbitrarios, sin equiparar el origen con la identidad del
ciclo. La admisibilidad queda condicionada aquí a la cota de cintura
del testigo correspondiente. No se supone optimalidad.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Interfaz de órdenes admisibles de grafos simples finitos y sus dos testigos canónicos.

## Main results

* `exact_order`: Número exacto de vértices de cada testigo.
* `path_case`: Admisibilidad para N bajo la cota de cintura.
* `cycle_case`: Admisibilidad para C bajo la cota de cintura.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Montaje
open scoped ENat

def cyclic (g : Nat) : Set Nat := { n | ∃ (V : Type) (_ : Finite V) (_ : DecidableEq V)
    (G : SimpleGraph V) (a b : V) (P : G.Walk a a) (Q : G.Walk b b),
    Nat.card V = n ∧ (g : ℕ∞) ≤ G.egirth ∧ P.IsHamiltonianCycle ∧
    Q.IsHamiltonianCycle ∧ P.edges.toFinset ≠ Q.edges.toFinset }

noncomputable def C (g : Nat) := sInf (cyclic g)

noncomputable def N (g : Nat) := T 2 g

abbrev witness (g p : Nat) := lattice (pairs g) p (width g p)

variable {g p : Nat}

theorem exact_order (hg : 3 ≤ g) (hp : p ≤ 1) :
    Nat.card (NodesOf (pairs g) (width g p)) = value g p :=
  (board_size _ _).trans (column_sum hg hp)

theorem path_case (hg : 3 ≤ g) (gir : (g : ℕ∞) ≤ (witness g 1).egirth) :
    value g 1 ∈ feasible 2 g := by
  obtain ⟨hr,_,_,odd⟩ := pairs_spec hg
  have term : width g 1 0 = 1 := by simp [width]
  obtain ⟨a,b,W,ha,hb,hw,inj⟩ := open_rows hr odd (show 1 ≤ 1 by decide)
    (width_pos hg 1) (Or.inr term)
  let e : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq (by decide)
  refine ⟨_,finite_board _ _,inferInstance,witness g 1,a,b,W ∘ e.symm,
    exact_order hg (by decide),?_,gir,fun i => hw (e.symm i),inj.comp e.symm.injective⟩
  intro eq
  rw [eq,hb] at ha
  contradiction

theorem cycle_case (hg : 3 ≤ g) (gir : (g : ℕ∞) ≤ (witness g 0).egirth) :
    value g 0 ∈ cyclic g := by
  obtain ⟨hr,_,_,odd⟩ := pairs_spec hg
  obtain ⟨b,U,hu,inj⟩ := closed_rows hr odd (width_pos hg 0)
  exact ⟨_,finite_board _ _,inferInstance,witness g 0,b,b,U false,U true,
    exact_order hg (by decide),gir,hu false,hu true,inj.ne (by decide : false ≠ true)⟩

end Multiplicidad.Pareja
