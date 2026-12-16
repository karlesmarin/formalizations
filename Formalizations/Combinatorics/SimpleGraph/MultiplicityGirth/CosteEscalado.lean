/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MinimoNucleos

/-!
# Certificados de coste escalado y exclusión de núcleos

Un vector x factible a distancia q positiva con coste mínimo por
unidad de distancia equivale aquí a una cota por productos cruzados
para todas las longitudes enteras. Una familia de esos certificados
fija una fracción mínima s/p. Solo se pide una realización entera de
coste s a distancia p en cada núcleo de pendiente mínima. Si un núcleo
de pendiente mayor alcanza un exceso escalado a lo sumo B a distancia d,
entonces d ≤ Bq. Este paso es aritmético y no afirma la existencia del
óptimo racional de un programa lineal arbitrario.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Discretización de la brecha de costes de la demostración del artículo.

## Main results

* `scaled_lower`: Cota inferior de coste por productos cruzados.
* `gap_limit`: Exclusión cuantitativa a partir del exceso escalado.
* `ceiling_bounds`: Desigualdades de techo con divisor positivo.
* `ceiling_le`: Criterio de cota entera por techo.
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open Multiplicidad.CodigosEnteros

variable {E : Type} [Fintype E] {A : Core E}
variable {p s q d B : Nat} {x y : E → Nat}

def Optimal (A : Core E) (q : Nat) (x : E → Nat) : Prop :=
  0 < q ∧ Fits A q x ∧ ∀ d y, Fits A d y → cost x * d ≤ q * cost y

structure Prices {ι : Type} {F : ι → Type} [∀ i, Fintype (F i)]
    (K : ∀ i, Core (F i)) (p s : Nat) where
  q : ι → Nat
  w : ∀ i, F i → Nat
  pos : 0 < p
  opt : ∀ i, Optimal (K i) (q i) (w i)
  lower : ∀ i, s*q i ≤ p*cost (w i)
  active : ∃ i, s*q i = p*cost (w i)
  clear : ∀ i, s*q i = p*cost (w i) → ∃ z, Fits (K i) p z ∧ cost z = s

theorem scaled_lower (hx : Optimal A q x) (h : s*q ≤ p*cost x) (hy : Fits A d y) :
    s*d ≤ p*cost y := by
  apply Nat.le_of_mul_le_mul_right _ hx.1
  calc
    s*d*q = s*q*d := Nat.mul_right_comm _ _ _
    _ ≤ p*cost x*d := Nat.mul_le_mul_right _ h
    _ = p*(cost x*d) := Nat.mul_assoc _ _ _
    _ ≤ p*(q*cost y) := Nat.mul_le_mul_left _ (hx.2.2 _ _ hy)
    _ = p*cost y*q := by rw [Nat.mul_comm q, Nat.mul_assoc]

theorem gap_limit (hx : Optimal A q x) (h : s*q < p*cost x)
    (hy : Fits A d y) (bound : p*cost y ≤ s*d+B) : d ≤ B*q := by
  have step : s*d*q+d ≤ s*d*q+B*q := by
    calc
      s*d*q+d = (s*q+1)*d := by rw [Nat.succ_mul,Nat.mul_right_comm]
      _ ≤ p*cost x*d := Nat.mul_le_mul_right d h
      _ = p*(cost x*d) := Nat.mul_assoc _ _ _
      _ ≤ p*(q*cost y) := Nat.mul_le_mul_left _ (hx.2.2 _ _ hy)
      _ = p*cost y*q := by rw [Nat.mul_comm q,Nat.mul_assoc]
      _ ≤ (s*d+B)*q := Nat.mul_le_mul_right q bound
      _ = s*d*q+B*q := Nat.add_mul _ _ _
  exact Nat.le_of_add_le_add_left step

theorem ceiling_bounds (d : Nat) (hp : 0 < p) :
    d ≤ p*ceiling d p ∧ p*ceiling d p ≤ d+(p-1) := by
  unfold ceiling
  have div := Nat.mod_add_div (d+p-1) p
  have rem := Nat.mod_lt (d+p-1) hp
  omega

theorem ceiling_le {k : Nat} (hp : 0 < p) : ceiling d p ≤ k ↔ d ≤ p*k := by
  constructor
  · intro h
    exact (ceiling_bounds d hp).1.trans (Nat.mul_le_mul_left p h)
  · intro h
    apply Nat.le_of_lt_succ
    unfold ceiling
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.succ_mul,Nat.mul_comm k]
    omega

end Multiplicidad.Nucleos
