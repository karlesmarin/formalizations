/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DatosInferiores
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Cintura18
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Término principal y error de T_k bajo las entradas de la cota inferior

Para k entre 16 y 18 se aplica la cota superior ya construida y se
controla el error con constantes explícitas. Bajo la estimación de rangos,
la desigualdad m≥3g y el empaquetamiento de las familias de orden a lo sumo
g² se demuestra la formulación con O(g^(3/2)) en el filtro de naturales.
Las tres hipótesis son proposiciones sobre grafos finitos o familias
concretas. No se toma como hipótesis una cota para T_k. No se demuestra en
esta fuente que todas las familias cumplan las tres entradas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Cierre condicional del Teorema 9 con los cuantificadores de la estimación asintótica de Mathlib.

## Main results

* `explicit_error`: Para cada g≥10¹² la cota uniforme es 13g√g bajo los datos de entrada.
* `asymptotic_eighteen`: Error O(g^(3/2)) en el límite de naturales bajo las entradas eventuales.
-/

@[expose] public section

namespace Multiplicidad.Inferior

open SimpleGraph Multiplicidad.Betti Multiplicidad.Montaje Filter Asymptotics
open scoped ENat Classical
noncomputable section

/-- Hipótesis gráficas de la cota inferior. La familia puede pertenecer a
un grafo ambiente mayor que la unión de sus recorridos. -/
def LowerInputs (k g : Nat) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u v : V)
    (p : Fin k → G.Walk u v), Nat.card V ≤ g^2 → u ≠ v → (g : ℕ∞) ≤ G.egirth →
      (∀ i, (p i).IsHamiltonian) → Function.Injective (routeSets p) →
        3*g ≤ Nat.card (variableGraph (routeSets p)).edgeSet ∧
        ∃ i, Packed (routeSets p) g i

variable {g k : Nat}

theorem explicit_error (hk : k ≤ 18) (lg : 10^12 ≤ g) (sp : SparseLaw g)
    (data : LowerInputs k g) :
    |(T k g : ℝ) - 3*(g : ℝ)^2/4| ≤ 13 * g * Real.sqrt g := by
  obtain ⟨hit,_,high⟩ := upper_eighteen (by omega : 3 ≤ g) hk
  obtain ⟨V,fin,de,G,u,v,p,ord,ne,gir,ham,inj⟩ := hit
  let _ : Finite V := fin
  let _ : DecidableEq V := de
  let _ : Fintype V := Fintype.ofFinite V
  have cap : Nat.card V ≤ g^2 := by
    rw [ord]
    have aux := Nat.mul_le_mul_right g (show 172 ≤ g by omega)
    rw [Nat.mul_assoc] at high
    rw [sq]
    omega
  obtain ⟨enough,i,pack⟩ := data V G u v p cap ne gir ham inj
  have small : Fintype.card (Fin k) ≤ 18 := by simpa using hk
  have c := family_counts (by omega : 3 ≤ g) small cap sp gir p ham enough i pack
  rw [← ord] at high ⊢
  apply two_sided (by exact_mod_cast lg) c
  rw [Nat.mul_assoc] at high
  simp only [sq]
  exact_mod_cast high

theorem asymptotic_eighteen (hk : 16 ≤ k ∧ k ≤ 18)
    (sp : ∀ᶠ g : Nat in atTop, SparseLaw g)
    (data : ∀ᶠ g : Nat in atTop, LowerInputs k g) :
    (fun g : Nat => (T k g : ℝ) - 3*(g : ℝ)^2/4) =O[atTop]
      (fun g : Nat => (g : ℝ)^((3:ℝ)/2)) := by
  apply isBigO_iff.mpr
  refine ⟨13,?_⟩
  filter_upwards [eventually_ge_atTop (10^12 : Nat),sp,data] with g lg sparse inputs
  have h := explicit_error hk.2 lg sparse inputs
  have pos : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos (Real.rpow_pos_of_pos pos _),show (3:ℝ)/2 = 1+1/2 by norm_num,
    Real.rpow_add pos,Real.rpow_one,← Real.sqrt_eq_rpow,← mul_assoc]
  exact h

end

end Multiplicidad.Inferior
