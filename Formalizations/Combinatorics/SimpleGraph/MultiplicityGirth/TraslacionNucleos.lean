/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CosteEscalado
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Redondeo y traslación en el núcleo de coste mínimo

Los certificados de coste por núcleo dan el intervalo de redondeo
y una cota uniforme de exceso. Cuando d supera s(p−1) veces el mayor
denominador de esos certificados, todo núcleo que alcanza el coste
entero pertenece a la familia de pendiente mínima. Se suma en ese
núcleo el vector entero de coste s a distancia p para obtener la cota
de traslado. No se presupone que los minimizadores de dos distancias
consecutivas estén en un mismo núcleo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Paso de las longitudes enteras a la desigualdad unilateral del argumento de periodicidad.

## Main results

* `rounded`: Cotas del coste entero para toda distancia.
* `scaled_error`: Exceso escalado acotado entre cero y s(p−1).
* `eventual_active`: Todo minimizador pertenece finalmente a un núcleo óptimo.
* `translate`: Paso unilateral obtenido con los vectores enteros óptimos.
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open Multiplicidad.CodigosEnteros

variable {ι : Type} [Nonempty ι] {E : ι → Type} [∀ i, Fintype (E i)]
variable {A : ∀ i, Core (E i)} {p s : Nat} (P : Prices A p s)

include P

theorem rounded (d : Nat) :
    ceiling (s*d) p ≤ optimum A d ∧ optimum A d ≤ s*ceiling d p := by
  obtain ⟨i,x,hx,eq⟩ := attains A d
  constructor
  · rw [ceiling_le P.pos,← eq]
    exact scaled_lower (P.opt i) (P.lower i) hx
  · obtain ⟨j,hj⟩ := P.active
    obtain ⟨z,hz,sz⟩ := P.clear j hj
    have fit : Fits (A j) d (fun e => z e * ceiling d p) := fun C hC =>
      (ceiling_bounds d P.pos).1.trans (fits_scale hz (ceiling d p) C hC)
    refine (least A fit).trans_eq ?_
    unfold cost
    rw [← Finset.sum_mul,← sz]
    rfl

theorem scaled_error (d : Nat) :
    s*d ≤ p*optimum A d ∧ p*optimum A d ≤ s*d+s*(p-1) := by
  obtain ⟨lo,hi⟩ := rounded P d
  refine ⟨(ceiling_le P.pos).mp lo,?_⟩
  calc
    p*optimum A d ≤ p*(s*ceiling d p) := Nat.mul_le_mul_left _ hi
    _ = s*(p*ceiling d p) := Nat.mul_left_comm _ _ _
    _ ≤ s*(d+(p-1)) := Nat.mul_le_mul_left _ (ceiling_bounds d P.pos).2
    _ = s*d+s*(p-1) := Nat.mul_add _ _ _

variable [Fintype ι]

def threshold : Nat := s*(p-1) * (Finset.univ.sup P.q) + 3

theorem eventual_active {d : Nat} (hd : threshold P ≤ d) {i : ι} {x : E i → Nat}
    (hx : Fits (A i) d x) (eq : cost x = optimum A d) :
    s*P.q i = p*cost (P.w i) := by
  apply (P.lower i).eq_or_lt.resolve_right
  intro more
  have bound := (scaled_error P d).2
  rw [← eq] at bound
  have bad := gap_limit (P.opt i) more hx bound
  have upper := bad.trans (Nat.mul_le_mul_left _
    (Finset.le_sup (f := P.q) (Finset.mem_univ i)))
  unfold threshold at hd
  omega

theorem translate {d : Nat} (hd : threshold P ≤ d) :
    optimum A (d+p) ≤ optimum A d+s := by
  obtain ⟨i,x,hx,eq⟩ := attains A d
  obtain ⟨z,hz,sz⟩ := P.clear i (eventual_active P hd hx eq)
  refine (least A (fits_add hx hz)).trans_eq ?_
  rw [← eq,← sz]
  exact Finset.sum_add_distrib

end Multiplicidad.Nucleos
