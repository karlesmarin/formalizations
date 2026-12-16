/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.OptimoRacional

/-!
# El incremento periódico coincide con el menor precio real

En cualquier familia finita no vacía de núcleos se obtienen enteros positivos p y s que dan la traslación eventual y las cotas enteras. La razón s/p es exactamente el mínimo de los precios de los programas reales de la familia. El exceso multiplicado por p cumple una cota uniforme y es eventualmente periódico.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La periodicidad se demuestra en el modelo finito a partir del óptimo racional de cada núcleo, sin aportar certificados como hipótesis ni exigir un único núcleo ganador.

## Main results

* `price_witness`: Los datos escalados dan un mínimo real exacto de la familia
* `finite_price`: Razón mínima, cotas enteras y periodicidad del exceso sin premisas de precios
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open scoped Classical
noncomputable section

variable {ι : Type} {E : ι → Type} [∀ i, Fintype (E i)]
variable {K : ∀ i, Core (E i)} {p s : Nat}

theorem price_witness (P : Prices K p s) :
    IsLeast (Set.range fun i => price (K i)) ((s : ℝ) / p) := by
  have pos : (0 : ℝ) < p := by exact_mod_cast P.pos
  have posq (i) : (0 : ℝ) < P.q i := by exact_mod_cast (P.opt i).1
  constructor
  · obtain ⟨i,hi⟩ := P.active
    refine ⟨i,?_⟩
    change price (K i) = (s : ℝ) / p
    rw [eq_comm,scaled_price (P.opt i),div_eq_div_iff pos.ne' (posq i).ne',mul_comm _ (p : ℝ)]
    exact_mod_cast hi
  · rintro z ⟨i,rfl⟩
    change (s : ℝ) / p ≤ price (K i)
    rw [scaled_price (P.opt i),div_le_div_iff₀ pos (posq i),mul_comm _ (p : ℝ)]
    exact_mod_cast P.lower i

variable [Fintype ι] [Nonempty ι]

theorem finite_price (K : ∀ i, Core (E i)) : ∃ p s : Nat, Period (optimum K) p s ∧
    IsLeast (Set.range fun i => price (K i)) ((s : ℝ) / p) ∧
    (∀ d, excess (optimum K) p s d + s*d = p*optimum K d ∧
      excess (optimum K) p s d ≤ s*(p-1)) ∧
    ∃ D, 3 ≤ D ∧ ∀ d, D ≤ d →
      excess (optimum K) p s (d+p) = excess (optimum K) p s d := by
  obtain ⟨p,s,⟨P⟩⟩ := prices_exist K
  exact ⟨p,s,periodic P,price_witness P,scaled_period P⟩

end

end Multiplicidad.Nucleos
