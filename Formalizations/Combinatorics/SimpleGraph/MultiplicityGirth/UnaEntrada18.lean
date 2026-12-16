/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CosteCinco
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EntradasConexas

/-!
# Teorema 9 con una única entrada de rango seis

Para 16 ≤ k ≤ 18 se obtiene el término principal 3g²/4, un error
O(g^(3/2)) y, para g ≥ 10¹², un error absoluto a lo sumo 13g√g.
La única premisa externa es la cota 3g ≤ m para grafos simples finitos
conexos de rango seis y cintura al menos g, especialización de la
tabla sistólica. En la forma asintótica se pide para todo g finalmente
grande. El rango cinco se prueba mediante las cuotas y las combinaciones
de filas de CosteCinco, sin hipótesis de planitud. No se presupone la
cota de dispersión ni el empaquetamiento.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Enlace del argumento del Teorema 9 con el cierre matricial de rango cinco. La especialización de KWW Teorema B para rango seis sigue siendo una hipótesis.

## Main results

* `min_edges_connected`: Cota para las aristas variables con una única entrada conexa.
* `error_one_input`: Cota cuantitativa del error con la sola premisa de rango seis.
* `asymptotic_one_input`: Teorema 9 con una única premisa sistólica eventual.
-/

@[expose] public section

namespace Multiplicidad.Inferior

open SimpleGraph Multiplicidad.Betti Multiplicidad.Cuota
open Multiplicidad.Saturacion Multiplicidad.FilasGrafo
open scoped ENat Classical

section

variable {V ι : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {u v : V} {g : Nat}

theorem min_edges_connected [Fintype ι] (sys : ConnectedSixLaw g)
    (p : ι → G.Walk u v) (hp : ∀ i, (p i).IsHamiltonian)
    (inj : Function.Injective (routeSets p)) (many : 16 ≤ Fintype.card ι)
    (hg : (g : ℕ∞) ≤ G.egirth) :
    3*g ≤ Nat.card (variableGraph (routeSets p)).edgeSet := by
  let H := variableGraph (routeSets p)
  let _ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have low : 4 ≤ betti H := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact many.trans (hamilton_paths p hp inj)
  by_cases r4 : betti H = 4
  · exact (Nat.mul_le_mul_right g (by decide : 3 ≤ 4)).trans (rank_four p hp inj many r4 hg)
  by_cases r5 : betti H = 5
  · exact rank_five (routeSets p) (route_sets_le p) (path_rule p hp) inj many r5
      (join_girth _ (route_sets_le p) hg).2
  exact six_or_more (six_of_connected sys) H (by omega) (join_girth _ (route_sets_le p) hg).2

end

open Multiplicidad.Montaje Multiplicidad.Dispersion Filter Asymptotics
noncomputable section

variable {g k : Nat}

theorem error_one_input (hk : 16 ≤ k ∧ k ≤ 18) (lg : 10^12 ≤ g)
    (sys : ConnectedSixLaw g) :
    |(T k g : ℝ) - 3*(g : ℝ)^2/4| ≤ 13 * g * Real.sqrt g := by
  obtain ⟨hit,_,high⟩ := upper_eighteen (by omega : 3 ≤ g) hk.2
  obtain ⟨V,fin,de,G,u,v,p,ord,_,gir,ham,inj⟩ := hit
  let _ : Finite V := fin
  let _ : DecidableEq V := de
  let _ : Fintype V := Fintype.ofFinite V
  have cap : Nat.card V ≤ g^2 := by
    rw [ord]
    have aux := Nat.mul_le_mul_right g (show 172 ≤ g by omega)
    rw [Nat.mul_assoc] at high
    rw [sq]
    omega
  have enough := min_edges_connected sys p ham inj (by simpa using hk.1) gir
  let i : Fin k := ⟨0,by omega⟩
  have low := (order_from_paths p ham i (by simpa using hk.2) gir lg cap enough).2.2
  rw [ord] at low
  have up : 4*(T k g : ℝ) ≤ 3*(g : ℝ)^2 + 172*g := by
    rw [sq]
    rw [Nat.mul_assoc] at high
    exact_mod_cast high
  have h : 0 ≤ (g : ℝ) := by positivity
  have lin := large_sqrt (by exact_mod_cast lg : 10^12 ≤ (g : ℝ))
  apply abs_le.mpr
  constructor
  · linarith only [low,mul_nonneg h (Real.sqrt_nonneg g)]
  · linarith only [up,mul_le_mul_of_nonneg_left lin h,h]

theorem asymptotic_one_input (hk : 16 ≤ k ∧ k ≤ 18)
    (sys : ∀ᶠ g : Nat in atTop, ConnectedSixLaw g) :
    (fun g : Nat => (T k g : ℝ) - 3*(g : ℝ)^2/4) =O[atTop]
      (fun g : Nat => (g : ℝ)^((3:ℝ)/2)) := by
  apply isBigO_iff.mpr
  refine ⟨13,?_⟩
  filter_upwards [eventually_ge_atTop (10^12 : Nat),sys] with g lg six
  have h := error_one_input hk lg six
  have pos : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos (Real.rpow_pos_of_pos pos _),show (3:ℝ)/2 = 1+1/2 by norm_num,
    Real.rpow_add pos,Real.rpow_one,← Real.sqrt_eq_rpow,← mul_assoc]
  exact h

end

end Multiplicidad.Inferior
