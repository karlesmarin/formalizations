/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Cobertura18

/-!
# Cada enlace común de la pareja de brazos se atraviesa exactamente una vez

Se asigna un peso natural arbitrario a cada enlace largo L₀–L₁ y a cada
enlace corto desde Rⱼ hasta Lⱼ₊₂ del otro brazo. La suma de los pesos de
los pasos de ambos recorridos contiene exactamente dos enlaces largos y
los dos enlaces cortos de cada nivel anterior. Cada peso aparece una vez,
para los cuatro pares de bits. Tomar pesos indicadores cuenta un enlace
concreto y tomar longitudes cuenta los vértices insertados. Se consideran
aquí solo los enlaces interiores a una pareja, no los cinco del núcleo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Inducción sobre el alargamiento de las dos rutas y uso de la permutación de los cuatro puertos.

## Main results

* `sum_iterates`: Suma de los pesos recorridos para cualquier número de alargamientos.
* `route_tolls`: Recuento exacto con los extremos en su pareja inicial.
-/

@[expose] public section

namespace Multiplicidad.Pares

open Site Port
variable {A : Type}

def toll (f : A → A → Nat) : List A → Nat
  | [] | [_] => 0
  | x :: y :: xs => f x y + toll f (y :: xs)

theorem toll_push (f : A → A → Nat) {xs : List A} {x : A}
    (h : xs.getLast? = some x) (y z : A) :
    toll f (xs ++ [y,z]) = toll f xs + f x y + f y z := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    cases xs with
    | nil =>
      have : a = x := by simpa using h
      simp only [this, List.cons_append, List.nil_append, toll, Nat.zero_add, Nat.add_zero]
    | cons b ys =>
      have hy : (b::ys).getLast? = some x := h
      have step := ih hy
      simp only [List.cons_append] at step ⊢
      rw [toll, step, toll]
      omega

/-- El lado de cada enlace corto se lee siempre en su extremo R. -/
def fee (cap : Bool → Nat) (cross : Bool → Nat → Nat) : Site → Site → Nat
  | left i _, left _ _ => cap i
  | left i _, right k j | right k j, left i _ => if i = k then 0 else cross k j
  | _, _ => 0

def feePort (cross : Bool → Nat → Nat) (n : Nat) : Port → Nat
  | w i => cross i n
  | other _ => 0

variable (cap : Bool → Nat) (cross : Bool → Nat → Nat) (a b : Bool)

theorem pay_left {l : List Site} {n : Nat} {e : Port}
    (h : l.head? = some (terminal a b n e)) :
    toll (fee cap cross) ((extra a b n e).reverse ++ l) =
      feePort cross n e + toll (fee cap cross) l := by
  cases e with
  | other i => simp [extra, feePort]
  | w i =>
    obtain ⟨ys,rfl⟩ := List.head?_eq_some_iff.mp h
    cases i <;> simp [extra, terminal, feePort, toll, fee]

theorem pay_right {l : List Site} {n : Nat} {e : Port}
    (h : l.getLast? = some (terminal a b n e)) :
    toll (fee cap cross) (l ++ extra a b n e) =
      toll (fee cap cross) l + feePort cross n e := by
  cases e with
  | other i => simp [extra, feePort]
  | w i =>
    rw [extra, toll_push _ h]
    cases i <;> simp [terminal, feePort, fee]

theorem next_fee (n : Nat) (i : Bool) :
    toll (fee cap cross) (walkList a b (n+1) i) =
      toll (fee cap cross) (walkList a b n i) +
      feePort cross n (advance a b n (w i)) +
      feePort cross n (advance a b n (other i)) := by
  have P := walk a b n i
  let front := (extra a b n (advance a b n (w i))).reverse
  have last : (front ++ walkList a b n i).getLast? =
      some (terminal a b n (advance a b n (other i))) := by
    simp [List.getLast?_append, P.last]
  rw [walkList, pay_right cap cross a b last, pay_left cap cross a b P.hd]
  omega

def through (cross : Bool → Nat → Nat) (n : Nat) :=
  ((List.range n).map (fun j => cross false j + cross true j)).sum

theorem sum_iterates (n : Nat) :
    toll (fee cap cross) (walkList a b n false) +
      toll (fee cap cross) (walkList a b n true) = cap false + cap true + through cross n := by
  induction n with
  | zero =>
    cases a <;> cases b <;> simp [walkList, start, bit, toll, fee, through]
  | succ n ih =>
    have step := sum_advance a b n (feePort cross n)
    have plus : through cross (n+1) = through cross n + (cross false n + cross true n) := by
      simp [through, List.range_succ]
    simp only [sumPorts] at step
    change _ = cross false n + 0 + cross true n + 0 at step
    rw [next_fee, next_fee, plus]
    omega

theorem route_tolls (t : Nat) :
    toll (fee cap cross) (routes a b t false) +
      toll (fee cap cross) (routes a b t true) = cap false + cap true + through cross (6*t) := by
  have h := endpoints_differ a b t
  rw [← sum_iterates cap cross a b (6*t), routes, routes]
  cases h₀ : armIndex a b t false <;> cases h₁ : armIndex a b t true <;>
    simp [h₀,h₁,Nat.add_comm] at h ⊢

end Multiplicidad.Pares
