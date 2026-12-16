/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Marco18
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CorteCintura
public import Mathlib.Order.Lattice.Nat

/-!
# Cota superior para dieciocho caminos de Hamilton de extremos comunes

Para cada g≥3 se da un grafo simple finito de cintura extendida al menos g
con dieciocho caminos hamiltonianos de extremos comunes distintos, todos
diferentes por sus conjuntos de aristas. Con d el menor entero positivo
congruente con 2 módulo 6 y 4d≥g, su orden es exactamente
4 + 12d + 11(g−1) + 6(d−2)(⌈g/2⌉+2). Por tanto, para todo k≤18,
el mínimo T_k(g) existe y satisface 4T_k(g) ≤ 3g² + 172g.
Esta es la cota superior del Teorema 9. La cota inferior para 16≤k≤18
no forma parte de este módulo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba de cintura usa potenciales de corte y la proyección circular de la construcción del artículo. El criterio no se deja como hipótesis.

## Main results

* `girth_net`: Cintura de la unión explícita para todos los alargamientos admisibles.
* `witness_order`: El orden calculado admite k caminos para todo k ≤ 18.
* `upper_eighteen`: Mínimo alcanzado y cota superior con error lineal.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open SimpleGraph Multiplicidad.Corte
open scoped ENat

theorem girth_net {g t : Nat} (hg : 3 ≤ g) (lo : g ≤ 4*(6*t+2)) :
    (g : ℕ∞) ≤ (net t g).egirth := by
  have h : Safe g (net t g).Adj :=
    (network_safe hg lo).pull (fun v : Vert t g => v.val) Subtype.val_injective
      (fun he => net_covered hg he)
  exact h.egirth

/-- Órdenes realizables por grafos simples de cintura al menos g que llevan
k caminos hamiltonianos diferentes, con los mismos dos extremos. -/
def feasible (k g : Nat) : Set Nat := { n | ∃ (V : Type) (_ : Finite V)
    (_ : DecidableEq V) (G : SimpleGraph V)
    (a b : V) (p : Fin k → G.Walk a b), Nat.card V = n ∧ a ≠ b ∧
    (g : ℕ∞) ≤ G.egirth ∧ (∀ c, (p c).IsHamiltonian) ∧
    Function.Injective (fun c => (p c).edges.toFinset) }

/-- Se usa el ínfimo natural. Bajo las hipótesis de upper_eighteen la familia es no vacía. -/
noncomputable def T (k g : Nat) : Nat := sInf (feasible k g)

theorem witness_order {g k : Nat} (hg : 3 ≤ g) (hk : k ≤ 18) :
    Orden.vertices g ∈ feasible k g := by
  let t := (g+15)/24
  have lo : g ≤ 4*(6*t+2) := by
    have d := (Orden.least g).2.2.1
    change g ≤ 4*(2+6*t) at d
    omega
  obtain ⟨p,hp,inj⟩ := take_paths t g hk
  refine ⟨Vert t g,finite_net t g,inferInstance,net t g,startNode t g,endNode t g,p,
    (size_bound hg).1,?_,girth_net hg lo,hp,inj⟩
  intro eq
  have h : Point.old 4 = Point.old 7 := congrArg Subtype.val eq
  exact (by decide : (4 : Nat) ≠ 7) (Point.old.inj h)

theorem upper_eighteen {g k : Nat} (hg : 3 ≤ g) (hk : k ≤ 18) :
    T k g ∈ feasible k g ∧ T k g ≤ Orden.vertices g ∧ 4 * T k g ≤ 3*g*g + 172*g := by
  have w := witness_order hg hk
  have m : T k g ≤ Orden.vertices g := Nat.sInf_le w
  exact ⟨Nat.sInf_mem ⟨_,w⟩,m,(Nat.mul_le_mul_left 4 m).trans (Orden.order_bounds hg).2⟩

end Multiplicidad.Montaje
