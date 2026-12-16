/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.OrdenPareja
public import Mathlib.Tactic.IntervalCases

/-!
# Comparaciones de orden en la rama de muchas diferencias

Para los órdenes de dos caminos o ciclos y g≥3, la cota elemental
de Moore que se enuncia como premisa basta para alcanzar el objetivo.
Para la otra rama se prueban los umbrales en la escala 8g, incluyendo
g=7. Se admite igualdad del orden con el objetivo. Por ello no se pide
ni se establece la mejora estricta en el recuento de recorridos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Forma no estricta suficiente para la minimalidad. Aritmética de los casos g pequeño y del intervalo de la cuadrática.

## Main results

* `moore_value`: El recuento no estricto de Moore basta para acotar el orden objetivo.
* `sparse_thresholds`: Umbrales aritméticos para r≥g y grado medio menor que tres.
-/

@[expose] public section

namespace Multiplicidad.Pareja

variable {g p h n : Nat}

theorem small_value (hg : 3 ≤ g) (hp : p ≤ 1) (hs : g ≤ 6) :
    value g p + 2*p ≤ 2*g := by
  interval_cases g <;> interval_cases p <;> decide

theorem moore_value (hg : 3 ≤ g) (hp : p ≤ 1)
    (even : g%2 = 0 → half g * (half g+1) ≤ n)
    (odd : g%2 = 1 → 2+3*half g*(half g-1) ≤ 2*n) : value g p ≤ n := by
  generalize he : half g = h at even odd
  obtain ⟨a,b,c⟩ := params hg
  rw [he] at a b
  have q : correction h ≤ 1 := by unfold correction; split <;> decide
  rcases show g%2 = 0 ∨ g%2 = 1 by omega with i|i
  · have u := even i
    have d := value_add hg hp (show 0 ≤ 1 by decide) (h := h) (by omega)
    simp only [↓reduceIte] at d
    rcases show p=0 ∨ p=1 by omega with rfl|rfl <;> linarith only [a,d,u,q]
  · have u := odd i
    have d := value_add hg hp (show 1 ≤ 1 by decide) (h := h) (by omega)
    simp only [Nat.one_ne_zero,↓reduceIte] at d
    have t : 2*(correction h * (h/2))+3*h ≤ 2+h*h := by
      by_cases hh : 4 ≤ h
      · have d' := Nat.mul_le_mul_right (h/2) q
        have j : 2*(h/2) ≤ h := by omega
        linarith only [d',j,Nat.mul_le_mul_right h hh]
      · have z : correction h = 0 := by simp [correction,hh]
        rw [z]
        interval_cases h <;> decide
    have v := congrArg (fun z => z*h) (Nat.sub_add_cancel (show 1 ≤ h by omega))
    rcases show p=0 ∨ p=1 by omega with rfl|rfl <;> linarith only [a,d,u,t,v]

theorem sparse_thresholds (hg : 7 ≤ g) (hp : p ≤ 1) :
    8*(value g p + 2*p) ≤ 3*g*g ∧ 8*value g p + 3*g*p ≤ 3*g*g + 8*p := by
  generalize he : half g = h
  obtain ⟨a,b,c⟩ := params (show 3 ≤ g by omega)
  rw [he] at a b
  have hh : 4 ≤ h := by omega
  have q : correction h ≤ 1 := by unfold correction; split <;> decide
  have mul := Nat.mul_le_mul_right h hh
  have sq : 8*h ≤ h*h+16 := by nlinarith
  rcases show g%2 = 0 ∨ g%2 = 1 by omega with i|i
  · have l : g = 2*h := by omega
    have d := value_add (show 3 ≤ g by omega) hp (show 0 ≤ 1 by decide)
      (h := h) (by omega)
    simp only [↓reduceIte] at d
    have q' := congrArg (fun z => z*z) l
    rcases show p=0 ∨ p=1 by omega with rfl|rfl <;> constructor <;>
      linarith only [q,q',l,d,mul,hh,sq]
  · have l : g+1 = 2*h := by omega
    have d := value_add (show 3 ≤ g by omega) hp (show 1 ≤ 1 by decide)
      (h := h) (by omega)
    simp only [Nat.one_ne_zero,↓reduceIte] at d
    have q' := congrArg (fun z => z*z) l
    have t := Nat.mul_le_mul_right (h/2) q
    have j : 2*(h/2) ≤ h := by omega
    rcases show p=0 ∨ p=1 by omega with rfl|rfl <;> constructor <;>
      linarith only [t,j,q',l,d,mul,hh,sq]

end Multiplicidad.Pareja
