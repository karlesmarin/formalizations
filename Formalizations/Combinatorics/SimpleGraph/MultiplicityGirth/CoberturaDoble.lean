/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CeldasCompletas
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Seis palabras de cobertura doble para las paridades admisibles

Para toda familia de al menos dieciséis puntos del cubo de cinco bits
que genere el espacio binario, se producen seis palabras no nulas,
permitiendo repeticiones. Toda forma lineal binaria que sobre esa
familia sea también una forma lineal módulo tres vale uno en a lo
sumo dos de ellas. Se verifica el significado de cada índice permitido
contra los productos escalares, sin postular la clasificación de las
familias ni su origen gráfico.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Conclusión finita del argumento de rango cinco. Queda separada de su aplicación a matrices y grafos.

## Main results

* `nonzero`: Cada palabra elegida es no nula.
* `coverage_table`: Cada permiso garantiza la desigualdad de cobertura.
* `cover_six`: Seis palabras que usan cada columna admisible como máximo dos veces.
-/

@[expose] public section

namespace Multiplicidad.Mascaras

def word (i : Fin 32) (j : Fin 6) : Fin 32 :=
  ⟨(0x8416810791418414a48410b3441841ce48410ad062821949080871839041941a820f1831821d4105289a820841b590808630628839cd082139241821ec10510a10628e1a514a08738210628412931a91420e2c51040863163042949082961021042841ce0875249081b450820f1449442841e83058a20821 >>>
    (5*(6*i.val+j.val))) % 32, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
theorem nonzero (i : Fin 32) (j : Fin 6) : word i j ≠ 0 := by
  revert i j
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem coverage_table (i a : Fin 32) :
    (allowed a).testBit i.val = true →
    binary (word i 0) a +
    binary (word i 1) a +
    binary (word i 2) a +
    binary (word i 3) a +
    binary (word i 4) a +
    binary (word i 5) a ≤ 2 := by
  revert i a
  decide +kernel

theorem cover_six {S : Finset (Fin 32)} (card : 16 ≤ S.card) (full : Full S) :
    ∃ w : Fin 6 → Fin 32, (∀ j, w j ≠ 0) ∧ ∀ (a : Fin 32) (c : Fin 243),
      (∀ x ∈ S, binary x a = ternary x c) → (∑ j, binary (w j) a) ≤ 2 := by
  obtain ⟨i,hi⟩ := active_allowed card full
  refine ⟨word i,nonzero i,fun a c same => ?_⟩
  have bound := coverage_table i a (hi a c same)
  simp only [Fin.sum_univ_succ,Fintype.sum_empty,Nat.add_zero,← Nat.add_assoc]
  exact bound

end Multiplicidad.Mascaras
