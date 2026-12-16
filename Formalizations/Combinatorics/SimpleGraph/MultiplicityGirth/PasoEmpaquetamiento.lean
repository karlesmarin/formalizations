/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DatosInferiores
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Empaquetamiento

/-!
# De las cotas geométricas de los tramos al dato de empaquetamiento

Para una familia hamiltoniana se deduce la entrada Packed incluida
en la cota inferior a partir de los datos geométricos de los tramos.
Se da el paso tanto desde la suma de déficits como desde las desigualdades
locales de separación, medida de las bolas y área de la banda. Las
desigualdades locales y el recuento de tramos son hipótesis. No se asume
una cota de orden para el mínimo ni la desigualdad asintótica de salida.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Interfaz entre los módulos de área y el cierre con constantes del Teorema 9.

## Main results

* `packed_deficits`: La cota cuadrática de déficits implica Packed.
* `packed_measure`: Paso desde las hipótesis locales de los tramos y las bolas de producto.
-/

@[expose] public section

namespace Multiplicidad.Inferior

open SimpleGraph Multiplicidad.Betti Multiplicidad.Empaquetamiento MeasureTheory
open scoped Classical
noncomputable section

variable {V ι I X : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {u v : V} {p : ι → G.Walk u v}
variable [Fintype I]

theorem packed_scale {q m n v g : ℝ} (hg : 0 ≤ g) (hq : 0 ≤ q) (qv : q ≤ v) (vm : v ≤ m)
    (bound : v - q + q*g/2 - Real.sqrt (q*m*(m-g))/2 ≤ n) :
    q*g ≤ 2*n + m*Real.sqrt m := by
  have qm := qv.trans vm
  have hm := hq.trans qm
  have raw : q*m*(m-g) ≤ (m*Real.sqrt m)^2 := by
    have swap : (m*Real.sqrt m)^2 = m*m*m := by rw [mul_pow,Real.sq_sqrt hm,sq]
    rw [swap]
    linarith only [mul_le_mul_of_nonneg_right qm (mul_nonneg hm hm),
      mul_nonneg (mul_nonneg hq hm) hg]
  have h := Real.sqrt_le_iff.mpr ⟨mul_nonneg hm (Real.sqrt_nonneg m),raw⟩
  linarith

theorem packed_deficits {g : Nat} (hp : ∀ i, (p i).IsHamiltonian) (i : ι) (l : I → ℝ)
    (idx : Fintype.card I = stretches (routeSets p) i)
    (count : (Nat.card (variableGraph (routeSets p)).support : ℝ) -
      (Fintype.card I : ℝ) + ∑ j, l j ≤ (Nat.card V : ℝ))
    (area : let m := (Nat.card (variableGraph (routeSets p)).edgeSet : ℝ)
            4 * (∑ j, deficit g (l j)^2) ≤ m*(m-g)) :
    Packed (routeSets p) g i := by
  have raw := order_bound g (Nat.card (variableGraph (routeSets p)).edgeSet)
    (Nat.card V) (Nat.card (variableGraph (routeSets p)).support) l count area
  obtain ⟨first,second,_⟩ := quota_count (routeSets p) (route_sets_le p) (Cuota.path_rule p hp) i
  have qv : Fintype.card I ≤ Nat.card (variableGraph (routeSets p)).support := by omega
  unfold Packed
  rw [← idx]
  exact packed_scale (by positivity) (by positivity) (by exact_mod_cast qv)
    (by exact_mod_cast second) raw

theorem packed_measure {g : Nat} (hp : ∀ i, (p i).IsHamiltonian) (i : ι) (l : I → ℝ)
    (idx : Fintype.card I = stretches (routeSets p) i)
    (count : (Nat.card (variableGraph (routeSets p)).support : ℝ) -
      (Fintype.card I : ℝ) + ∑ j, l j ≤ (Nat.card V : ℝ))
    [MeasurableSpace (X × X)] (μ : Measure (X × X)) [IsFiniteMeasure μ]
    (D : MetricData X) (x y : I → X)
    (one : ∀ j, (g : ℝ) ≤ l j + D.d (x j) (y j))
    (two : ∀ a b : I × Bool, a.1 ≠ b.1 → (g : ℝ) ≤ l a.1 + l b.1 +
      D.d (source x y a) (source x y b) + D.d (source y x a) (source y x b))
    (meas : ∀ a, MeasurableSet (disc D g x y l a))
    (vol : ∀ a, 2 * deficit g (l a.1)^2 ≤ μ.real (disc D g x y l a))
    (total : let m := (Nat.card (variableGraph (routeSets p)).edgeSet : ℝ)
             μ.real Set.univ = m*m)
    (band_meas : MeasurableSet (band D g))
    (band_area : (Nat.card (variableGraph (routeSets p)).edgeSet : ℝ) * g ≤ μ.real (band D g)) :
    Packed (routeSets p) g i := by
  have areas := exterior_area μ D g x y l (Nat.cast_nonneg _) one two meas vol
  exact packed_deficits hp i l idx count
    (packing μ D g _ l total band_meas band_area areas)

end

end Multiplicidad.Inferior
