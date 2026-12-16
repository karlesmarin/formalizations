/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Init

/-!
# Los periodos seis y doce del alargamiento de los brazos

Se leen dos brazos en sentidos opuestos y se dejan cuatro salidas. En cada
brazo la primera es w y la segunda es z o el primer polo, según el bit. Una
unidad de alargamiento prolonga cada w al brazo opuesto y desplaza o conserva
la otra salida. Se determina en qué pasos se restituye simultáneamente la
pareja de cada brazo para las cuatro combinaciones de bits. Las salidas pueden
cambiar de brazo en bloque. Se distingue este hecho del retorno individual.
El control de los recorridos interiores se hace en otro módulo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. La transición y sus cuatro casos son explícitos. El resultado vale para cualquier número natural de pasos desde d = 2.

## Main results

* `periods`: Exactamente los múltiplos de seis restituyen todos los emparejamientos.
* `labels`: Exactamente los múltiplos de doce restituyen individualmente todas las salidas.
* `restore`: Identificación del nuevo brazo, sin invertir el orden de las dos salidas.
* `sum_advance`: La transición conserva la suma de cuatro contribuciones arbitrarias.
-/

@[expose] public section

namespace Multiplicidad.Pares

/-- El lado falso es A y el verdadero es B. -/
inductive Port where
  | w (i : Bool)
  | other (i : Bool)
deriving DecidableEq

open Port

def side : Port → Bool
  | w i | other i => i

def bit (a b i : Bool) : Bool := if i then b else a

def step (a b : Bool) : Port → Port
  | w i => if bit a b (!i) then w (!i) else other (!i)
  | other i => if bit a b i then other i else w i

def advance (a b : Bool) : Nat → Port → Port
  | 0, x => x
  | n+1, x => step a b (advance a b n x)

theorem advance_add (a b : Bool) (m n : Nat) (x : Port) :
    advance a b (m+n) x = advance a b n (advance a b m x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, advance, ih, advance]

def turn (a b : Bool) (i : Bool) : Bool :=
  if a || b then i else !i

def armIndex (a b : Bool) : Nat → Bool → Bool
  | 0, i => i
  | t+1, i => turn a b (armIndex a b t i)

theorem involutive (a b : Bool) (t : Nat) (i : Bool) :
    armIndex a b t (armIndex a b t i) = i := by
  have neg : ∀ t : Nat, ∀ j : Bool, armIndex a b t (!j) = !(armIndex a b t j) := by
    intro n j
    induction n with
    | zero => rfl
    | succ n ih => simp only [armIndex, ih]; cases a <;> cases b <;> rfl
  induction t with
  | zero => rfl
  | succ n ih =>
    simp only [armIndex]
    cases a <;> cases b <;> simp [turn, neg, ih]

theorem six : ∀ a b i : Bool,
    advance a b 6 (w i) = w (turn a b i) ∧
    advance a b 6 (other i) = other (turn a b i) := by decide +kernel

theorem restore (a b : Bool) (t : Nat) (i : Bool) :
    advance a b (6*t) (w i) = w (armIndex a b t i) ∧
    advance a b (6*t) (other i) = other (armIndex a b t i) := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [Nat.mul_succ, advance_add, advance_add a b _ _ (other i), ih.1, ih.2]
    exact six a b (armIndex a b t i)

def together (n : Nat) : Prop :=
  ∀ a b i : Bool, side (advance a b n (w i)) = side (advance a b n (other i))

def same (n : Nat) : Prop :=
  ∀ a b i : Bool, advance a b n (w i) = w i ∧ advance a b n (other i) = other i

theorem twelve (a b : Bool) (x : Port) : advance a b 12 x = x := by
  cases a <;> cases b <;> cases x with
  | w i | other i => cases i <;> rfl

theorem reduce (a b : Bool) (n : Nat) (x : Port) :
    advance a b n x = advance a b (n%12) x := by
  have rep (t : Nat) : advance a b (12*t) x = x := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ, advance_add, ih, twelve]
  conv => lhs; arg 3; rw [← Nat.div_add_mod n 12]
  rw [advance_add, rep]

theorem periods (n : Nat) : together n ↔ 6 ∣ n := by
  have check : ∀ j : Fin 12, together j.val ↔ 6 ∣ j.val := by
    unfold together
    decide +kernel
  have mod : together n ↔ together (n%12) := by
    unfold together
    simp only [reduce _ _ n]
  rw [mod, check ⟨n%12, by omega⟩]
  exact Nat.dvd_mod_iff (n := 12) (by decide)

theorem labels (n : Nat) : same n ↔ 12 ∣ n := by
  have check : ∀ j : Fin 12, same j.val ↔ 12 ∣ j.val := by
    unfold same
    decide +kernel
  have mod : same n ↔ same (n%12) := by
    unfold same
    simp only [reduce _ _ n]
  rw [mod, check ⟨n%12, by omega⟩]
  exact Nat.dvd_mod_iff (n := 12) (by decide)

def sumPorts (f : Port → Nat) : Nat :=
  f (w false) + f (other false) + f (w true) + f (other true)

theorem sum_step (a b : Bool) (f : Port → Nat) :
    sumPorts (fun x => f (step a b x)) = sumPorts f := by
  cases a <;> cases b <;> simp [sumPorts, step, bit] <;> omega

theorem sum_advance (a b : Bool) (n : Nat) (f : Port → Nat) :
    sumPorts (fun x => f (advance a b n x)) = sumPorts f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    exact (ih (fun x => f (step a b x))).trans (sum_step a b f)

end Multiplicidad.Pares
