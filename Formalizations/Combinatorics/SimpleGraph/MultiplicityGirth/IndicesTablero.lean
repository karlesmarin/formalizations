/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PuertosAntipodas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DistanciaCircular
public import Mathlib.Data.Sym.Sym2

/-!
# Numeración sin repeticiones de las aristas del tablero

Las aristas del círculo están indexadas por su primer puerto y las de cada enlace por su columna y altura. Para r≥2, puertos consecutivos tienen distinta columna, y por ello una arista del círculo y una vertical no pueden coincidir. La inyectividad de la numeración del círculo requiere longitudes positivas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La orientación solo determina el índice de una arista. Las igualdades de aristas se comprueban en Sym2.

## Main results

* `rim_inj`: Inyectividad de la numeración circular
* `rail_inj`: Inyectividad de los dos índices de una arista vertical
* `rim_rail`: Disjunción del círculo y los enlaces
-/

@[expose] public section

namespace Multiplicidad.Pareja

def portCol (r a : Nat) := if a < r then a else a-r

def rim (r : Nat) (L : Nat → Nat) (a : Nat) : Sym2 Site :=
  s(port r L a,port r L (succAt r a))

def rail (i j : Nat) : Sym2 Site := s((i,j),(i,j+1))

variable {r i j a b k : Nat} {L : Nat → Nat}

theorem port_column (r a : Nat) (L : Nat → Nat) : (port r L a).1 = portCol r a := by
  unfold port portCol
  split <;> rfl

theorem port_inj (pos : ∀ i, 0 < L i) (h : port r L a = port r L b) : a = b := by
  have ha := pos (a-r)
  have hb := pos (b-r)
  unfold port at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem port_level (h : port r L a = (i,j)) : j = 0 ∨ j = L i := by
  unfold port at h
  split at h
  · exact Or.inl (congrArg Prod.snd h).symm
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact Or.inr rfl

theorem Next.columns (hr : 2 ≤ r) (h : Next r a b) : portCol r a ≠ portCol r b := by
  unfold Next at h
  unfold portCol
  split_ifs <;> omega

theorem Next.forward (h : Next r a b) : succAt r a = b ∨ succAt r b = a := by
  unfold Next at h
  unfold succAt
  split_ifs <;> omega

theorem next_succ (ha : a < 2*r) : Next r a (succAt r a) := by
  unfold Next succAt
  split <;> omega

theorem rim_inj (hr : 2 ≤ r) (pos : ∀ i, 0 < L i) (ha : a < 2*r) (hb : b < 2*r)
    (eq : rim r L a = rim r L b) : a = b := by
  rcases Sym2.eq_iff.mp eq with h|h
  · exact port_inj pos h.1
  · have x := port_inj pos h.1
    have y := port_inj pos h.2
    unfold succAt at x y
    split_ifs at x y <;> omega

theorem rail_inj (eq : rail i j = rail a b) : i = a ∧ j = b := by
  simp only [rail,Sym2.eq_iff,Prod.mk.injEq] at eq
  omega

theorem rim_rail (hr : 2 ≤ r) (ha : a < 2*r) (L : Nat → Nat) (i j : Nat) :
    rim r L a ≠ rail i j := by
  intro eq
  have h := (next_succ ha).columns hr
  rw [← port_column _ _ L,← port_column _ _ L] at h
  rcases Sym2.eq_iff.mp eq with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] at h <;> exact h rfl

end Multiplicidad.Pareja
