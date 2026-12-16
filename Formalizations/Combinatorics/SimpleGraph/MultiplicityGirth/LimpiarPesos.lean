/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EscalaReal
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Denominador común para los pesos de un núcleo

Una asignación real no negativa de coordenadas racionales sobre un conjunto finito de aristas se escribe con un denominador natural común positivo. Si alcanza el precio mínimo del núcleo produce un certificado entero óptimo en el sentido de CosteEscalado.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La división es en los reales, incluso en coordenadas que se anulan. La hipótesis de racionalidad se exige a un único óptimo.

## Main results

* `clear_weights`: Una misma dilatación entera para todos los pesos admisibles racionales
* `rational_to_optimal`: Certificado entero y expresión exacta del precio real
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open scoped Classical

variable {E : Type} {A : Core E}
noncomputable section

def RationalPoint (x : E → ℝ) : Prop := ∀ e, ∃ r : ℚ, (r : ℝ) = x e

theorem single_denominator {a : ℝ} (pos : 0 ≤ a) (rat : ∃ r : ℚ, (r : ℝ) = a) :
    ∃ d k : Nat, 0 < d ∧ a * d = k := by
  obtain ⟨r,rfl⟩ := rat
  have na : 0 ≤ r := by exact_mod_cast pos
  have nz : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have nn := Rat.num_nonneg.mpr na
  refine ⟨r.den,r.num.toNat,r.den_pos,?_⟩
  rw [Rat.cast_def,div_mul_cancel₀ _ nz,← Int.cast_natCast,Int.toNat_of_nonneg nn]

variable [Fintype E] {x : E → ℝ}

theorem clear_weights (hx : Allows A x) (hr : RationalPoint x) :
    ∃ (q : Nat) (y : E → Nat), 0 < q ∧ rescale q y = x := by
  have each (e : E) := single_denominator (hx.1 e) (hr e)
  choose d k hd hk using each
  let q := ∏ e, d e
  have pos : 0 < q := Finset.prod_pos (fun i _ => hd i)
  have dv (e : E) : d e ∣ q := Finset.dvd_prod_of_mem d (Finset.mem_univ e)
  choose t ht using dv
  refine ⟨q,fun e => k e*t e,pos,?_⟩
  funext e
  apply (div_eq_iff (by exact_mod_cast Nat.ne_of_gt pos : (q : ℝ) ≠ 0)).mpr
  rw [ht e,Nat.cast_mul,Nat.cast_mul,← mul_assoc,hk]

theorem rational_to_optimal (hx : Allows A x) (hr : RationalPoint x) (eq : cost x = price A) :
    ∃ q y, Optimal A q y ∧ price A = (↑(cost y) : ℝ) / q := by
  obtain ⟨q,y,hq,rfl⟩ := clear_weights hx hr
  refine ⟨q,y,integer_certificate hq hx eq,?_⟩
  rw [← eq]
  exact rescale_sum q y Finset.univ

end

end Multiplicidad.Nucleos
