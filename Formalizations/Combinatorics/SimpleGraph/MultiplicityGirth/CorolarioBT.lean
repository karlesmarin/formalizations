/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MinimosPareja

/-!
# Corolario de Bollobás y Thomason a partir del mínimo de ciclos

Para todo g≥3 se obtiene la cota entera (g+1)²/4 redondeada hacia abajo. Se caracteriza la igualdad, incluida la excepción g=3. Si g≡3 módulo cuatro y g≥7, el exceso es (g+1)/4 y coincide con la corrección de paridad del teorema principal. Para g=4k+3 y k≥1 se verifica además la identidad aritmética del punto medio.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La demostración usa la prueba completa de C en MinimosPareja. La identidad del punto medio compara números y no presupone una formalización de la familia geométrica G(a,b).

## Main results

* `cycle_excess`: Valor de C como cota entera más la corrección
* `bollobas_thomason`: Cota, criterio de igualdad, fórmula excepcional y término de paridad
* `midpoint`: Las dos diferencias tienen tamaño k+1 para g=4k+3 y k positivo
-/

@[expose] public section

namespace Multiplicidad.Pareja

variable {g h k : Nat}

def floorBT (g : Nat) := (g+1)^2/4

theorem floor_even (h : Nat) : floorBT (2*h) = h*(h+1) := by
  have t : (2*h+1)^2 = 4*(h*(h+1))+1 := by ring
  unfold floorBT
  rw [t]
  omega

theorem floor_odd (hh : 2 ≤ h) : floorBT (2*h-1) = h^2 := by
  have t : (2*h)^2 = 4*h^2 := by ring
  unfold floorBT
  rw [Nat.sub_add_cancel (by omega),t]
  omega

theorem cycle_excess (hg : 3 ≤ g) :
    C g = floorBT g + (if g%4 = 3 ∧ 7 ≤ g then (g+1)/4 else 0) := by
  obtain ⟨hh,d,o⟩ := params hg
  generalize e : half g = h at hh d
  obtain ⟨_,_,a,b⟩ := pair_main hh
  rcases show g=2*h ∨ g=2*h-1 by omega with rfl|rfl
  · rw [a,floor_even]
    split <;> omega
  · rw [b,floor_odd hh]
    unfold correction
    split_ifs <;> omega

theorem bollobas_thomason (hg : 3 ≤ g) :
    (g+1)^2/4 ≤ C g ∧
    (C g = (g+1)^2/4 ↔ g%4 ≠ 3 ∨ g = 3) ∧
    (g%4 = 3 → 7 ≤ g →
      C g = (g+1)^2/4 + (g+1)/4 ∧ (g+1)/4 = correction (half g) * (half g/2)) := by
  rw [cycle_excess hg]
  unfold floorBT correction half
  split_ifs <;> omega

theorem midpoint (hk : 1 ≤ k) :
    C (4*k+3) = (2*k+2)^2 + (k+1) ∧
    (2*k+3)*(2*k+2) = C (4*k+3) + (k+1) := by
  have h := (bollobas_thomason (g := 4*k+3) (by omega)).2.2 (by omega) (by omega)
  have f : (4*k+3+1)^2/4 = (2*k+2)^2 := by
    have d : 4*k+3+1 = 2*(2*k+2) := by omega
    rw [d,show (2*(2*k+2))^2 = 4*(2*k+2)^2 by ring]
    omega
  have e : C (4*k+3) = (2*k+2)^2 + (k+1) := by omega
  rw [e]
  exact ⟨rfl,by ring⟩

end Multiplicidad.Pareja
