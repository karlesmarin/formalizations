/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ProductosCinco

/-!
# Una proyección binaria plena sigue siendo independiente módulo tres

Si una familia de al menos dieciséis vectores de cinco bits no está
contenida en un hiperplano binario, ninguna forma lineal ternaria no
nula desaparece en ella. Se comprueba que la máscara de ceros de cada
forma tiene menos de dieciséis puntos o está contenida en un hiperplano
binario propio. La prueba no se extiende aquí a otras dimensiones.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Independencia de las cinco columnas elegidas, previa a la lectura de las diferencias sobre el cuerpo de tres elementos.

## Main results

* `unblocked`: Una máscara activa de una familia plena escapa a las dos podas.
* `ternary_independent`: Independencia simultánea en característica tres.
-/

@[expose] public section

namespace Multiplicidad.Mascaras

def Full (S : Finset (Fin 32)) : Prop :=
  ∀ a : Fin 32, a ≠ 0 → ∃ x ∈ S, binary x a = 1

def blocked (m : Nat) : Bool :=
  decide (population m < 16) ||
  (List.range 31).any (fun b => (m &&& rowMask (b+1)) == 0)

variable {S : Finset (Fin 32)} {m : Nat}

theorem unblocked (card : 16 ≤ S.card) (full : Full S) (live : Inside S m) :
    blocked m = false := by
  have large := card.trans (population_bound live)
  have no : (List.range 31).any (fun b => (m &&& rowMask (b+1)) == 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨b,hb,h⟩ := List.any_eq_true.mp yes
    have low := List.mem_range.mp hb
    let a : Fin 32 := ⟨b+1,by omega⟩
    have nz : a ≠ 0 := by simp [a,Fin.ext_iff]
    obtain ⟨x,hx,odd⟩ := full a nz
    have eq : m &&& rowMask a.val = 0 := beq_iff_eq.mp h
    have atx := congrArg (fun z => Nat.testBit z x.val) eq
    change (m &&& rowMask a.val).testBit x.val = (0 : Nat).testBit x.val at atx
    rw [Nat.testBit_and,live x hx,row_formula] at atx
    simp [odd] at atx
  rw [blocked,no]
  simp [Nat.not_lt.mpr large]

theorem zero_table (c : Fin 243) : c = 0 ∨ blocked (zeros c.val) = true := by
  revert c
  decide +kernel

theorem ternary_independent (card : 16 ≤ S.card) (full : Full S)
    {c : Fin 243} (h : ∀ x ∈ S, ternary x c = 0) : c = 0 := by
  refine (zero_table c).resolve_right ?_
  have onz : Inside S (zeros c.val) := by
    intro x hx
    rw [(ternary_formula c x).1]
    exact decide_eq_true (h x hx)
  rw [unblocked card full onz]
  decide

end Multiplicidad.Mascaras
