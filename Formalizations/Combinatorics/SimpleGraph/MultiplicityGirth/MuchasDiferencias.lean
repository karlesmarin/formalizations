/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.UmbralesPareja
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PocasDiferencias
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Del área discreta y el recuento de Moore al orden de la pareja

Para r≥g y grado medio inferior a tres se usa la desigualdad
entera de área con m=2r y r−p enlaces, incluidas las longitudes
cero si existen. La cota cuadrática se multiplica por 8g para
conservar aritmética natural. Para grado medio al menos tres se toma
como premisa la cota elemental no estricta de Moore. Se combinan ambas
con el caso r<g sujeto al recuento de vecinos y enlaces rectos.
Este archivo no construye los puertos de un grafo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Forma entera del argumento del artículo para r≥g y unión de las ramas inferiores.

## Main results

* `packed_polynomial`: El área discreta implica la cota F multiplicada por 8g.
* `many_sparse`: Resolución de la rama r≥g con grado medio menor que tres.
* `order_lower`: Unión aritmética de las tres ramas de la cota inferior.
-/

@[expose] public section

namespace Multiplicidad.Pareja

variable {I : Type} [Fintype I] {g r p n x : Nat}

theorem pointwise_square (g l : Nat) :
    3*g*g ≤ (8*g)*l + 4*(g-2*l)^2 := by
  let d := g-2*l
  have a : g ≤ d + 2*l := by unfold d; omega
  have b : 4*g*d ≤ g*g+4*d^2 := by
    have z : 4*(g : ℤ)*d ≤ (g : ℤ)*g+4*(d : ℤ)^2 :=
      by linarith only [sq_nonneg ((g : ℤ)-2*(d : ℤ))]
    exact_mod_cast z
  change 3*g*g ≤ (8*g)*l+4*d^2
  linarith only [b,Nat.mul_le_mul_right g a]

theorem packed_polynomial (l : I → Nat) (count : Fintype.card I+p = r)
    (len : r+p+(∑ i, l i) ≤ n)
    (pack : (∑ i, (g-2*l i)^2) + 2*r*g ≤ 2*r*(2*r)) :
    16*r*g + 8*p*g + 3*g*g*r ≤ 8*n*g + 16*r*r + 3*g*g*p := by
  have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pointwise_square g (l i))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum] at t
  linarith only [t,pack,Nat.mul_le_mul_right g len,congrArg (fun z => z*g*g) count]

theorem many_sparse (hg : 3 ≤ g) (hp : p ≤ 1) (gr : g ≤ r)
    (sparse : 2*r < n+2*p)
    (bound : 16*r*g + 8*p*g + 3*g*g*r ≤ 8*n*g + 16*r*r + 3*g*g*p) :
    value g p ≤ n := by
  by_contra! h
  have large : 7 ≤ g := by
    by_contra! hs
    have := small_value hg hp (by omega)
    omega
  obtain ⟨m,l⟩ := sparse_thresholds large hp
  have y : 16*r ≤ 3*g*g := by omega
  have z := Nat.mul_le_mul_right (r-g) y
  have d := Nat.sub_add_cancel gr
  have cost : 3*g*g + 8*p ≤ 8*n + 3*g*p := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < g by omega)
    linarith only [bound,z,congrArg (fun a => a*r) d,congrArg (fun a => a*g*g) d]
  omega

theorem order_lower (hg : 3 ≤ g) (hp : p ≤ 1) (hr : half g ≤ r)
    (few : r < g → r+p+(r-p)*(g-r)+x ≤ n ∧ (r-2*p)*toll g r ≤ 2*x ∧
      (r = half g → 4 ≤ r → r%2 = 0 → r/2 ≤ x))
    (pack : g ≤ r → 2*r < n+2*p →
      16*r*g + 8*p*g + 3*g*g*r ≤ 8*n*g + 16*r*r + 3*g*g*p)
    (moore : g ≤ r → n+2*p ≤ 2*r →
      (g%2 = 0 → half g*(half g+1) ≤ n) ∧ (g%2 = 1 → 2+3*half g*(half g-1) ≤ 2*n)) :
    value g p ≤ n := by
  rcases Nat.lt_or_ge r g with a|a
  · obtain ⟨l,c,b⟩ := few a
    exact few_differences hg hp hr a l c b
  rcases Nat.lt_or_ge (2*r) (n+2*p) with b|b
  · exact many_sparse hg hp a b (pack a b)
  exact moore_value hg hp (moore a b).1 (moore a b).2

end Multiplicidad.Pareja
