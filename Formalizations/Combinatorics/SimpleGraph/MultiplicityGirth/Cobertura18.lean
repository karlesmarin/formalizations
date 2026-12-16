/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Recorridos18
public import Mathlib.Data.List.Nodup

/-!
# Cobertura por las dos trayectorias y los extremos reservados

Se prueban multiplicidades exactas para los recorridos alargados. Los dos
órdenes contienen una vez cada vértice interior de sus brazos, salvo los z
que pertenecen a la arista final reservada cuando el bit vale uno. Se añaden
esos extremos en una lista aparte. El primer polo solo interviene si es
elegido. En consecuencia la prolongación no deja ningún ciclo interior ni
repite vértices. Este recuento local trata una pareja de brazos y emplea
conexiones comunes contraídas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. La prueba es por inducción en el número de pasos. La suma sobre cuatro salidas evita enumerar todos los alargamientos.

## Main results

* `walk_count`: Recuento exacto en todos los pasos intermedios.
* `cover`: Recuento de sitios en las dos trayectorias con los z reservados.
* `no_repeat`: Ausencia de repeticiones entre las dos rutas y los extremos reservados.
-/

@[expose] public section

namespace Multiplicidad.Pares

open Site Port

def useCount (a b : Bool) (n : Nat) : Site → Nat
  | first i => if bit a b i then 1 else 0
  | left _ j => if j < n+2 then 1 else 0
  | right i j => if bit a b i then (if j < n+1 then 1 else 0)
                   else (if j < n+2 then 1 else 0)

def both (a b : Bool) (n : Nat) : List Site :=
  walkList a b n false ++ walkList a b n true

theorem initial_count (a b : Bool) (x : Site) :
    (both a b 0).count x = useCount a b 0 x := by
  cases x with
  | first i => cases i <;> cases a <;> cases b <;> decide +kernel
  | left i j | right i j =>
    cases i <;> cases a <;> cases b <;>
      simp [both, walkList, start, bit, useCount, List.count_cons, beq_iff_eq] <;>
      split_ifs <;> omega

theorem more_count (a b : Bool) (n : Nat) (x : Site) :
    useCount a b (n+1) x = useCount a b n x +
      sumPorts (fun e => (extra a b n e).count x) := by
  cases x with
  | first i =>
    simp [useCount, sumPorts, extra]
  | left i j | right i j =>
    cases i <;> cases a <;> cases b <;>
      simp [useCount, bit, sumPorts, extra, List.count_cons, beq_iff_eq] <;>
      split_ifs <;> omega

theorem walk_count (a b : Bool) (n : Nat) (x : Site) :
    (both a b n).count x = useCount a b n x := by
  induction n with
  | zero => exact initial_count a b x
  | succ n ih =>
    rw [more_count, ← ih, ← sum_advance a b n]
    simp only [both, walkList, sumPorts, List.count_append, List.count_reverse]
    omega

theorem endpoints_differ (a b : Bool) (t : Nat) :
    armIndex a b t false ≠ armIndex a b t true := by
  intro h
  have hh := congrArg (armIndex a b t) h
  simp only [involutive] at hh
  contradiction

theorem reordered (a b : Bool) (t : Nat) (x : Site) :
    (routes a b t false ++ routes a b t true).count x = useCount a b (6*t) x := by
  have h := endpoints_differ a b t
  rw [← walk_count, both, routes, routes]
  cases h₀ : armIndex a b t false <;> cases h₁ : armIndex a b t true <;>
    simp [h₀, h₁, List.count_append, Nat.add_comm] at h ⊢

def reserved (a b : Bool) (t : Nat) (i : Bool) : List Site :=
  if bit a b i then [right i (6*t+1)] else []

def inventory (a b : Bool) (t : Nat) : List Site :=
  (routes a b t false ++ routes a b t true) ++
    (reserved a b t false ++ reserved a b t true)

def desired (a b : Bool) (t : Nat) : Site → Nat
  | first i => if bit a b i then 1 else 0
  | left _ j | right _ j => if j < 6*t+2 then 1 else 0

theorem cover (a b : Bool) (t : Nat) (x : Site) :
    (inventory a b t).count x = desired a b t x := by
  rw [inventory, List.count_append, reordered, List.count_append]
  cases x with
  | first i | left i _ | right i _ =>
    cases i <;> cases a <;> cases b <;>
      simp [reserved, desired, useCount, bit, List.count_cons, beq_iff_eq] <;>
      split_ifs <;> omega

theorem no_repeat (a b : Bool) (t : Nat) : (inventory a b t).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro x
  rw [cover]
  cases x <;> simp only [desired] <;> split <;> decide

end Multiplicidad.Pares
