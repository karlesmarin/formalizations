/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MargenLargos18
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Cintura18

/-!
# Cintura garantizada u+2 y nuevo orden para dieciocho caminos

La unión efectiva de los dieciocho caminos tiene cintura al menos u+2
para 3 ≤ u ≤ 4(6t+2). Por tanto, para g ≥ 5 se puede construir con
u=g−2 y el menor t permitido. La mejora ahorra al menos 22 vértices
frente a usar u=g y reduce el orden de 440 a 94 para g=9. Para k ≤ 18
se obtiene 4Tₖ(g) ≤ 3g² + 104g + 253. En la clase 11 módulo 24 ese
polinomio da exactamente cuatro veces el orden del testigo. No se
afirma que el testigo sea mínimo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Refinamiento del testigo del Teorema 9 y control del primer cambio de tamaño.

## Main results

* `girth_net_plus_two`: Cintura de la unión efectiva al menos u+2.
* `saving_two`: El nuevo orden ahorra al menos 22 vértices.
* `upper_two`: Admisibilidad y cota superior para el orden mínimo.
* `first_jump`: El caso g=9 pasa de 440 a 94 vértices.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open SimpleGraph Multiplicidad.Corte Multiplicidad.Orden
open scoped ENat

theorem girth_net_plus_two {t u : Nat} (hu : 3 ≤ u) (lo : u ≤ 4*(6*t+2)) :
    ((u+2 : Nat) : ℕ∞) ≤ (net t u).egirth := by
  have h : Safe (u+2) (net t u).Adj :=
    (network_safe_two hu lo).pull (fun v : Vert t u => v.val) Subtype.val_injective
      (fun he => net_covered hu he)
  exact h.egirth

theorem witness_two {u k : Nat} (hu : 3 ≤ u) (hk : k ≤ 18) :
    vertices u ∈ feasible k (u+2) := by
  let t := (u+15)/24
  have lo : u ≤ 4*(6*t+2) := by
    have d := (least u).2.2.1
    change u ≤ 4*(2+6*t) at d
    omega
  obtain ⟨p,hp,inj⟩ := take_paths t u hk
  refine ⟨Vert t u,finite_net t u,inferInstance,net t u,startNode t u,endNode t u,p,
    (size_bound hu).1,?_,girth_net_plus_two hu lo,hp,inj⟩
  intro eq
  have h : Point.old 4 = Point.old 7 := congrArg Subtype.val eq
  exact (by decide : (4 : Nat) ≠ 7) (Point.old.inj h)

theorem saving_two {g : Nat} (hg : 5 ≤ g) : vertices (g-2) + 22 ≤ vertices g := by
  have db : blocks (g-2) ≤ blocks g := by unfold blocks; omega
  have hb : halfUp (g-2) ≤ halfUp g := by unfold halfUp; omega
  have a := Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.sub_le_sub_right db 2))
    (Nat.add_le_add_right hb 2)
  unfold vertices
  omega

theorem order_two {g : Nat} (hg : 5 ≤ g) :
    4 * vertices (g-2) ≤ 3*g*g + 104*g + 253 ∧
    (g % 24 = 11 → 4 * vertices (g-2) = 3*g*g + 104*g + 253) := by
  let u := g-2
  have eq : g = u+2 := by omega
  have dg : 4*blocks u ≤ u+23 := (least u).2.2.2.1
  have du : 4*(blocks u-2) ≤ u+15 := by omega
  have hu : 2*halfUp u ≤ u+1 := by unfold halfUp; omega
  have upper := Nat.mul_le_mul du hu
  have sharp (h : g%24 = 11) :
      4*blocks u = u+23 ∧ 4*(blocks u-2) * (2*halfUp u) = (u+15)*(u+1) := by
    have a : 4*blocks u = u+23 := by unfold blocks; omega
    have b : 2*halfUp u = u+1 := by unfold halfUp; omega
    exact ⟨a,congrArg₂ Nat.mul (by omega) b⟩
  change 4 * vertices u ≤ 3*g*g + 104*g + 253 ∧
    (g % 24 = 11 → 4 * vertices u = 3*g*g + 104*g + 253)
  rw [eq] at sharp ⊢
  unfold vertices
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_left_comm (blocks u-2) 2] at upper sharp ⊢
  constructor
  · omega
  · intro h
    obtain ⟨a,b⟩ := sharp h
    omega

theorem upper_two {g k : Nat} (hg : 5 ≤ g) (hk : k ≤ 18) :
    T k g ∈ feasible k g ∧ T k g ≤ vertices (g-2) ∧
      4 * T k g ≤ 3*g*g + 104*g + 253 := by
  have w := witness_two (by omega : 3 ≤ g-2) hk
  rw [Nat.sub_add_cancel (by omega : 2 ≤ g)] at w
  have m : T k g ≤ vertices (g-2) := Nat.sInf_le w
  exact ⟨Nat.sInf_mem ⟨_,w⟩,m,(Nat.mul_le_mul_left 4 m).trans (order_two hg).1⟩

theorem first_jump : vertices 9 = 440 ∧ vertices 7 = 94 ∧ 94 ∈ feasible 18 9 :=
  ⟨rfl,rfl,witness_two (by decide : 3 ≤ 7) (by decide : 18 ≤ 18)⟩

end Multiplicidad.Montaje
