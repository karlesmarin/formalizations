/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# Agudeza del coste planar sobre el grafo theta

Dos polos unidos por b+1 brazos, b ≥ 1. Los ciclos simples del multigrafo
de brazos son pares de brazos distintos. Se suma la restricción a lo largo
de una permutación cíclica, se acota el coste de todas las longitudes no
negativas y se prueba que los brazos iguales dan el mínimo. Para cintura 2d
se usan longitudes enteras d en cada brazo, con d ≥ 2 para subdividir sin
aristas paralelas. El enunciado no exige realizabilidad hamiltoniana simultánea.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Caso de igualdad en prop:planar, tratado como multigrafo de dos polos.

## Main results

* `theta_weight`: Cota para todas las longitudes factibles.
* `theta_optimum`: El mínimo se alcanza en la longitud 1/2 para cada brazo.
* `theta_even`: Realización con subdivisiones de longitud entera para cintura par.
-/

@[expose] public section

namespace Multiplicidad.Planar

noncomputable section

variable {b : ℕ}

def Arms (t : ℝ) (w : Fin (b+1) → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ i j, i ≠ j → t ≤ w i + w j

theorem next_distinct (hb : 1 ≤ b) (i : Fin (b+1)) : i ≠ finRotate (b+1) i := by
  intro hi
  have he := congrArg Fin.val hi
  rw [coe_finRotate] at he
  split at he
  · next het =>
      rw [het, Fin.val_last] at he
      omega
  · omega

theorem theta_weight (hb : 1 ≤ b) {w : Fin (b+1) → ℝ} {t : ℝ} (hw : Arms t w) :
    ((b : ℝ) + 1) * t ≤ 2 * ∑ i, w i := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    hw.2 i _ (next_distinct hb i))
  rw [Finset.sum_add_distrib, Equiv.sum_comp, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  linarith

theorem theta_optimum (hb : 1 ≤ b) :
    IsLeast {x : ℝ | ∃ w : Fin (b+1) → ℝ, Arms 1 w ∧ x = ∑ i, w i} (((b : ℝ) + 1)/2) := by
  constructor
  · refine ⟨fun _ => 1/2, ⟨fun _ => by norm_num, fun _ _ _ => by norm_num⟩, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  · rintro x ⟨w, hw, rfl⟩
    linarith [theta_weight hb hw]

theorem theta_even (hb : 1 ≤ b) {d : ℕ} (hd : 2 ≤ d) :
    ∃ w : Fin (b+1) → ℕ, (∀ i, 2 ≤ w i) ∧
      (∀ i j, i ≠ j → w i + w j = 2*d) ∧
      (∃ i j, i ≠ j ∧ w i + w j = 2*d) ∧
      2 * (∑ i, w i) = (b+1)*(2*d) := by
  refine ⟨fun _ => d, fun _ => hd, fun _ _ _ => by exact (two_mul d).symm,
    ⟨0, _, next_distinct hb 0, by exact (two_mul d).symm⟩, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end

end Multiplicidad.Planar
