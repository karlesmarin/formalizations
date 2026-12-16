/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CeroUnoTablero
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CubrirPuertos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CosteTablero
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.OrdenesPareja

/-!
# Cintura de la construcción de dos filas hamiltonianas

Para g≥3 la construcción tiene cintura al menos g. Sin enlace activo se usa el círculo, con uno se usa un semicírculo y con dos o más se cuenta una arista del círculo por enlace. Si g es impar y hay corrección, o se paga una unidad en un enlace de índice par o se requiere otra arista circular por la separación de los índices impares.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La cota de cintura vale para cualquier umbral de omisión p. Las dos realizaciones hamiltonianas y sus órdenes se utilizan después con p=0 y p=1.

## Main results

* `Frame.order_bound`: Cota para cualquier subconjunto no vacío sin extremos libres
* `witness_girth`: Cintura al menos g del testigo
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph
open scoped ENat Classical

variable {g p : Nat} (A : Frame (pairs g) p (width g p))

theorem Frame.total_price :
    A.ring.card + A.used.card*(g-pairs g) + (∑ i ∈ A.used, extendAt g i) ≤ A.E.card := by
  have sum : (∑ i ∈ A.used, width g p i) =
      ∑ i ∈ A.used, (g-pairs g + extendAt g i) :=
    Finset.sum_congr rfl fun _ hi => width_live g (A.live hi).1
  have cost := A.weight
  rw [sum,Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,← Nat.add_assoc] at cost
  exact cost

theorem Frame.save (special : exceptional g) :
    A.used.card+1 ≤ A.ring.card + (∑ i ∈ A.used, extendAt g i) := by
  by_cases short : ∀ i ∈ A.used, i%2 = 1
  · have odd : pairs g % 2 = 1 := by
      have flag := special.2
      unfold correction at flag
      split at flag
      · rename_i h
        rw [pairs,special.2]
        omega
      contradiction
    have := A.extra_rim odd short
    omega
  · push Not at short
    obtain ⟨i,hi,even⟩ := short
    have ge : extendAt g i ≤ ∑ j ∈ A.used, extendAt g j :=
      Finset.single_le_sum (f := extendAt g) (fun _ _ => Nat.zero_le _) hi
    have d : extendAt g i = 1 := ite_eq_left ⟨special,by omega⟩
    have := A.min_rim
    omega

theorem Frame.order_bound (hg : 3 ≤ g) : g ≤ A.E.card := by
  have pay := A.total_price
  obtain ⟨low,hi,enough,_⟩ := pairs_spec hg
  by_cases none : A.used.card = 0
  · have := A.no_links none
    omega
  by_cases one : A.used.card = 1
  · have := A.one_link one
    rw [one,one_mul] at pay
    omega
  have many : 2 ≤ A.used.card := by omega
  have two := Nat.mul_le_mul_right (g-pairs g) many
  have min := A.min_rim
  obtain ⟨_,eq,rest⟩ := params hg
  by_cases special : exceptional g
  · have extra := A.save special
    have t : pairs g = half g+1 := by rw [pairs,special.2]
    have := special.1
    omega
  · have small : 2*pairs g ≤ g+2 := by
      unfold exceptional correction at special
      unfold pairs correction
      split_ifs at * <;> omega
    omega

theorem witness_girth (hg : 3 ≤ g) (p : Nat) :
    (g : ℕ∞) ≤ (witness g p).egirth :=
  frame_girth (pairs_spec hg).1 (width_pos hg p) (fun B => B.order_bound hg)

end Multiplicidad.Pareja
