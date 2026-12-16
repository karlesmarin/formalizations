/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CosteRestante
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TechoCodigo

/-!
# Lazos y pares paralelos en la reducción sistólica

Un lazo o un par de aristas paralelas da una palabra no nula con a lo sumo dos coordenadas. Al borrar esas aristas el rango desciende a lo sumo dos y el peso borrado es al menos d. Se obtiene la cota 2d en rango tres y, a partir de c₃≥2, la cota 3d en rango seis.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Variante autorizada del caso de ciclo corto de Kennard, Wiemeler y Wilking, lema 2.3. La cota usa rango y nulidad, sin suponer que la eliminación de un ciclo deje un grafo conexo. Los pesos enteros admiten ceros y d≥3.

## Main results

* `short_cycle`: Una o dos etiquetas pesan al menos la distancia si falla la simplicidad
* `short_bound`: El ciclo corto y el código residual proporcionan una cota aditiva
* `short_three`: Cota de 2d en rango tres si hay lazos o paralelas
* `short_six`: Cota de 3d en rango seis si hay lazos o paralelas y c₃≥2
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Sistole
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Multi V E}
variable {w : E → Nat} {b d m : Nat}

theorem short_cycle (bad : ¬ Simple G) (state : Distance G d w) :
    ∃ T : Finset E, T.card ≤ 2 ∧ d ≤ ∑ e ∈ T, w e := by
  by_cases free : ∀ i, G.src i ≠ G.dst i
  · have ne : ¬ Function.Injective (edge G) := fun h => bad ⟨free,h⟩
    unfold Function.Injective at ne
    push Not at ne
    obtain ⟨i,j,eq,diff⟩ := ne
    refine ⟨{i,j},by rw [Finset.card_pair diff],?_⟩
    rw [Finset.sum_pair diff]
    exact Nat.le_of_not_gt (fun low => diff (no_light_pair state low eq))
  push Not at free
  obtain ⟨i,hi⟩ := free
  refine ⟨{i},by simp,?_⟩
  rw [Finset.sum_singleton]
  exact Nat.le_of_not_gt (fun low => no_light_loop state low hi)

variable [Fintype V] {a A : Nat}

theorem short_bound (bad : ¬ Simple G) (state : Realizes G b d m w) (hd : 3 ≤ d)
    (room : 2+a ≤ b) (ha : 0 < a) (hc : (A : ℝ) ≤ c a) : (A+1)*d ≤ m := by
  obtain ⟨T,small,high⟩ := short_cycle bad state.2.1
  have forces : Forces G T T := fun _ _ z => z
  have low := mass_left state hd forces (by omega : T.card + a ≤ b) ha hc
  rw [Nat.succ_mul]
  omega

theorem short_three (bad : ¬ Simple G) (state : Realizes G 3 d m w) (hd : 3 ≤ d) :
    2*d ≤ m :=
  short_bound (A := 1) (a := 1) bad state hd (by decide) (by decide) (by simp [one_c])

theorem short_six (h : 2 ≤ c 3) (bad : ¬ Simple G) (state : Realizes G 6 d m w)
    (hd : 3 ≤ d) : 3*d ≤ m :=
  short_bound (A := 2) (a := 3) bad state hd (by decide) (by decide) (by simpa using h)

end

end Multiplicidad.KWW
