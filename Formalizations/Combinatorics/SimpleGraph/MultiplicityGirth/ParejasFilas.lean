/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Sum

/-!
# Recuento de incidencias sin rectángulos

Una colección finita de incidencias entre dos copias de un conjunto
de cardinal N tiene a lo sumo una incidencia en cada celda. Si dos
columnas distintas coinciden en una fila, no pueden hacerlo de nuevo en
otra. Se prueba que el cuadrado del número de incidencias es a lo sumo
2N³. La argumentación distingue las parejas con repetición para que se
incluyan filas vacías y tamaños cero.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Estimación elemental del número de acordes entre bloques de un camino en un grafo de cintura grande.

## Main results

* `pair_square`: Cota de la suma de los cuadrados de los tamaños de las filas.
* `incidence_square`: Cota cuadrática para el número total de incidencias.
-/

@[expose] public section

namespace Multiplicidad.Dispersion

open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem pair_square (row col : X → Y)
    (pair : ∀ a b c d, row a = row b → row c = row d → a ≠ b → c ≠ d →
      col a = col c → col b = col d → a = c ∧ b = d) :
    (∑ y : Y, (Fintype.card {x // row x = y})^2) ≤ Fintype.card X + (Fintype.card Y)^2 := by
  let F (y : Y) := {x // row x = y}
  let T := Σ y : Y, F y × F y
  let f (z : T) : X ⊕ (Y × Y) :=
    if z.2.1.val = z.2.2.val then Sum.inl z.2.1.val
    else Sum.inr (col z.2.1.val,col z.2.2.val)
  have inj : Function.Injective f := by
    rintro ⟨i,⟨a,ha⟩,⟨b,hb⟩⟩ ⟨j,⟨c,hc⟩,⟨d,hd⟩⟩ h
    change row a = i at ha
    change row b = i at hb
    change row c = j at hc
    change row d = j at hd
    subst i
    subst j
    simp only [f] at h
    split_ifs at h with e e' e'
    · have eq := Sum.inl.inj h
      subst c
      subst b
      subst d
      rfl
    · obtain ⟨x,y⟩ := Prod.mk.inj (Sum.inr.inj h)
      obtain ⟨rfl,rfl⟩ := pair a b c d hb.symm hd.symm e e' x y
      rfl
  have count := Fintype.card_le_of_injective f inj
  simpa only [T,F,Fintype.card_sigma,Fintype.card_prod,Fintype.card_sum,sq] using count

theorem incidence_square (row col : X → Y)
    (single : Function.Injective fun x => (row x,col x))
    (pair : ∀ a b c d, row a = row b → row c = row d → a ≠ b → c ≠ d →
      col a = col c → col b = col d → a = c ∧ b = d) :
    (Fintype.card X)^2 ≤ 2*(Fintype.card Y)^3 := by
  let n (y : Y) := Fintype.card {x // row x = y}
  have sum : (∑ y, n y) = Fintype.card X := by
    simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv row)
  have size := Fintype.card_le_of_injective _ single
  rw [Fintype.card_prod] at size
  have bound : (∑ y, (n y)^2) ≤ 2*(Fintype.card Y)^2 := by
    have low := pair_square row col pair
    unfold n
    rw [sq] at low ⊢
    omega
  have cs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := n)
  rw [sum,Finset.card_univ] at cs
  exact cs.trans ((Nat.mul_le_mul_left _ bound).trans (by
    simp [pow_succ,Nat.mul_assoc,Nat.mul_comm]))

end Multiplicidad.Dispersion
