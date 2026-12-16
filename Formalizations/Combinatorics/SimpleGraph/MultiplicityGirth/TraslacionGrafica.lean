/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PrecioCatalogo

/-!
# Traslación eventual y cotas enteras para la longitud mínima gráfica

Para b positivo se exhiben existencialmente enteros p,s y D, con p y s positivos, D≥3 y c_b=s/p. Para toda d≥3 se acota p L_b(d) por s d+s(p−1) y se demuestra igualdad en los múltiplos de p. A partir de D, sumar p a d incrementa la longitud exactamente en s.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Para b=1 se permite tomar p=s=1 y D=3. La prueba general no afirma que el periodo ni el umbral sean mínimos, ni proporciona un algoritmo para calcularlos.

## Main results

* `discrete`: Cota redondeada, exactitud en los múltiplos y periodo eventual para la longitud gráfica
-/

@[expose] public section

namespace Multiplicidad.Longitudes

open Multiplicidad.CodigosEnteros Multiplicidad.Nucleos Multiplicidad.Subdivision
open scoped Classical
noncomputable section

variable {b : Nat}

theorem discrete (hb : 0 < b) :
    ∃ p s D : Nat, 0 < p ∧ 0 < s ∧ 3 ≤ D ∧ Sistole.c b = (s : ℝ) / p ∧
      (∀ d : Nat, 3 ≤ d → L b d ≤ s*ceiling d p ∧ p*L b d ≤ s*d+s*(p-1)) ∧
      (∀ j : Nat, 3 ≤ p*j → L b (p*j) = s*j) ∧
      (∀ d : Nat, D ≤ d → L b (d+p) = L b d+s) := by
  by_cases two : 2 ≤ b
  · let _ := catalog_nonempty two
    obtain ⟨p,s,⟨P⟩⟩ := prices_exist (family b)
    obtain ⟨hp,hs,rounded,multiples,D,hD,step⟩ := periodic P
    refine ⟨p,s,D,hp,hs,hD,catalog_slope two P,?_,?_,?_⟩
    · intro d hd
      rw [← catalog_eq_length two hd]
      exact ⟨(rounded d).2,(scaled_error P d).2⟩
    · intro j hj
      rw [← catalog_eq_length two hj,multiples]
    · intro d hd
      rw [← catalog_eq_length two (by omega : 3 ≤ d+p),
        ← catalog_eq_length two (by omega : 3 ≤ d),step d hd]
  · have eq : b = 1 := by omega
    subst b
    refine ⟨1,1,3,by decide,by decide,le_rfl,by simp [Sistole.one_c],?_,
      fun j hj => one_length hj,fun d hd => one_step hd⟩
    intro d hd
    simp [one_length hd,ceiling]

end

end Multiplicidad.Longitudes
