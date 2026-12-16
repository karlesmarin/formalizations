/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TraslacionGrafica
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LongitudCodigo

/-!
# Periodicidad eventual de la longitud mínima de los códigos de ciclos

Para cada dimensión entera b≥1 existen un periodo p≥1 y un umbral D≥3. Para toda distancia d≥3, la longitud mínima satisface ambas cotas con techos, coincide con c_b d en los múltiplos de p y su exceso pertenece al intervalo entre cero y c_b(p−1). Desde D la longitud aumenta en p c_b y el exceso se repite al sumar p.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Las palabras son del código de ciclos binario de un grafo simple finito. Los techos son naturales y los argumentos reales no negativos. No se suponen precios, núcleos o modelos prefijados. Los parámetros no se presentan como mínimos ni se calculan.

## Main results

* `ceiling_real`: Equivalencia del redondeo por división entera con el techo del cociente real
* `excess_bound`: Desescalado de la cota entera para el exceso real
* `codes`: Proposición de periodicidad para los códigos gráficos de toda dimensión positiva
-/

@[expose] public section

namespace Multiplicidad.Ciclos

open Multiplicidad.CodigosEnteros Multiplicidad.Nucleos Multiplicidad.Longitudes
open scoped Classical
noncomputable section

variable {b p s : Nat}

theorem ceiling_real (hp : 0 < p) (d : Nat) : ceiling d p = ⌈(d : ℝ) / p⌉₊ := by
  have pos : (0 : ℝ) < p := by exact_mod_cast hp
  have equiv (k : Nat) : ceiling d p ≤ k ↔ ⌈(d : ℝ) / p⌉₊ ≤ k := by
    rw [ceiling_le hp,Nat.ceil_le,div_le_iff₀ pos,mul_comm _ (p : ℝ)]
    norm_cast
  exact le_antisymm ((equiv _).mpr le_rfl) ((equiv _).mp le_rfl)

theorem excess_bound (hp : 0 < p) (eq : Sistole.c b * p = (s : ℝ)) {d : Nat}
    (h : p*L b d ≤ s*d+s*(p-1)) :
    (L b d : ℝ) - Sistole.c b * d ≤ Sistole.c b * ((p : ℝ)-1) := by
  have hi := (Nat.cast_le (α := ℝ)).mpr h
  push_cast [Nat.cast_sub (show 1 ≤ p from hp)] at hi
  rw [← eq] at hi
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hp : (0 : ℝ) < p)
  linarith only [hi]

theorem codes (hb : 0 < b) :
    ∃ p D : Nat, 0 < p ∧ 3 ≤ D ∧
      (∀ d : Nat, 3 ≤ d →
        IsLeast (codeLengths b d) (L b d) ∧
        ⌈Sistole.c b * d⌉₊ ≤ L b d ∧
        (L b d : ℝ) ≤ Sistole.c b * p * ⌈(d : ℝ) / p⌉₊ ∧
        (p ∣ d → (L b d : ℝ) = Sistole.c b * d) ∧
        0 ≤ (L b d : ℝ) - Sistole.c b * d ∧
        (L b d : ℝ) - Sistole.c b * d ≤ Sistole.c b * ((p : ℝ)-1)) ∧
      (∀ d : Nat, D ≤ d →
        (L b (d+p) : ℝ) = L b d + p * Sistole.c b ∧
        (L b (d+p) : ℝ) - Sistole.c b * (↑(d+p) : ℝ) =
          (L b d : ℝ) - Sistole.c b * d) := by
  obtain ⟨p,s,D,hp,_,hD,eq,bounds,multiples,step⟩ := discrete hb
  have eqp : Sistole.c b * p = (s : ℝ) := by
    rw [eq,div_mul_cancel₀ _ (by exact_mod_cast hp.ne')]
  refine ⟨p,D,hp,hD,?_,?_⟩
  · intro d hd
    obtain ⟨upper,high⟩ := bounds d hd
    refine ⟨code_minimum hb d,Sistole.ceiling_lower hb d,?_,?_,
      sub_nonneg.mpr (Sistole.code_lower hb d),excess_bound hp eqp high⟩
    · rw [eqp,← ceiling_real hp d]
      exact_mod_cast upper
    · rintro ⟨j,rfl⟩
      rw [multiples j hd,Nat.cast_mul,Nat.cast_mul,← mul_assoc,eqp]
  · intro d hd
    rw [step d hd]
    push_cast
    rw [← eqp]
    constructor <;> ring

end

end Multiplicidad.Ciclos
