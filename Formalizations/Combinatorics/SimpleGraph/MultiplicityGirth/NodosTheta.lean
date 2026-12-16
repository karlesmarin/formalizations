/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Nodos y aristas de la theta subdividida

El grafo con dos polos y b+1 brazos de d+2 aristas tiene d+1 vértices interiores propios por brazo. Se definen los vértices de cada nivel y se prueba que las parejas no orientadas de vértices consecutivos no se repiten ni forman lazos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La parametrización admite d=0 y evita aristas paralelas aun con solo dos aristas por brazo.

## Main results

* `pin_level`: Recuperación del nivel en un brazo
* `step_ne`: Cada paso une vértices distintos
* `step_eq`: Arista determinada por el brazo y su nivel
-/

@[expose] public section

namespace Multiplicidad.Planar.Theta

open SimpleGraph

abbrev Node (b d : Nat) := Bool ⊕ Fin (b+1) × Fin (d+1)

variable {b d j k : Nat} {i a : Fin (b+1)}

def pin (d : Nat) (i : Fin (b+1)) (j : Nat) : Node b d :=
  if j = 0 then .inl false else
  if h : j < d+2 then .inr (i,⟨j-1,by omega⟩) else .inl true

def level : Node b d → Nat
  | .inl false => 0
  | .inl true => d+2
  | .inr (_,x) => x.val+1

def step (d : Nat) (i : Fin (b+1)) (j : Nat) := s(pin d i j,pin d i (j+1))

theorem first_pin (d : Nat) (i : Fin (b+1)) : pin d i 0 = .inl false := rfl

theorem last_pin (d : Nat) (i : Fin (b+1)) : pin d i (d+2) = .inl true := by
  simp [pin]

theorem mid_pin (i : Fin (b+1)) (j : Fin (d+1)) :
    pin d i (j.val+1) = .inr (i,j) := by
  have t : j.val+1 < d+2 := by omega
  simp [pin,t]

theorem pin_level (i : Fin (b+1)) (hj : j ≤ d+2) : level (pin d i j) = j := by
  by_cases z : j=0
  · subst j
    rfl
  by_cases endp : j=d+2
  · subst j
    rw [last_pin]
    rfl
  rw [pin,ite_eq_right z,dite_eq_left (show j < d+2 by omega)]
  exact Nat.sub_add_cancel (by omega)

theorem inner_inj (pos : 0 < j) (small : j < d+2)
    (eq : pin d i j = pin d a j) : i = a := by
  simp only [pin,ite_eq_right pos.ne',dite_eq_left small,Sum.inr.injEq,Prod.mk.injEq] at eq
  exact eq.1

theorem step_ne (i : Fin (b+1)) (hj : j < d+2) : pin d i j ≠ pin d i (j+1) := by
  intro eq
  have q := congrArg level eq
  rw [pin_level i hj.le,pin_level i hj] at q
  omega

theorem step_eq (hj : j < d+2) (hk : k < d+2)
    (eq : step d i j = step d a k) : i = a ∧ j = k := by
  rcases Sym2.eq_iff.mp eq with ⟨x,y⟩|⟨x,y⟩
  · have u := congrArg level x
    rw [pin_level i hj.le,pin_level a hk.le] at u
    subst k
    refine ⟨?_,rfl⟩
    by_cases h : j=0
    · exact inner_inj (by omega) (by omega) y
    exact inner_inj (by omega) hj x
  · have u := congrArg level x
    have v := congrArg level y
    rw [pin_level i hj.le,pin_level a hk] at u
    rw [pin_level i hj,pin_level a hk.le] at v
    omega

end Multiplicidad.Planar.Theta
