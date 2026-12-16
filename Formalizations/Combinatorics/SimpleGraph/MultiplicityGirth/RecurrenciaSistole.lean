/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PromediosSistole
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParidadEstrellas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EscalaSistole

/-!
# Los dos recuentos recursivos con coste racional

Se verifican los casos (1) y (2) del lema 2.4 de Kennard, Wiemeler y Wilking en un grafo cúbico simple etiquetado con pesos naturales de distancia d≥3. Para el primer caso se usa un coste inferior en rango a≤b−2. En el segundo se permite a≤b−3. Los denominadores se mantienen en las desigualdades.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Las desigualdades conservan los enteros 2b−2 y 3b−3 como topes de tamaño. El doble recuento requiere sólo esos topes y las cotas locales de las masas complementarias que se demuestran en este módulo.

## Main results

* `sum_cuts`: Acumulación de las cotas locales con una cota superior del número de regiones
* `star_recursion`: Recurrencia por eliminación de una estrella de tres aristas
* `patch_recursion`: Recurrencia por eliminación de las cinco aristas incidentes en uno u otro extremo
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Sistole Multiplicidad.Nucleos
open scoped Classical
noncomputable section

theorem sum_cuts {ι : Type} {s : Finset ι} {N C D M : Nat}
    (f : ι → Nat) (ne : s.Nonempty) (bound : s.card ≤ N)
    (low : ∀ i ∈ s, C*f i+D ≤ M) :
    C*(∑ i ∈ s, f i) + N*D ≤ N*M := by
  obtain ⟨a,ha⟩ := ne
  have room : D ≤ M := (Nat.le_add_left _ _).trans (low a ha)
  have cut : (∑ i ∈ s, C*f i) ≤ ∑ _i ∈ s, (M-D) :=
    Finset.sum_le_sum (fun i hi => Nat.le_sub_of_add_le (low i hi))
  rw [← Finset.mul_sum,Finset.sum_const,smul_eq_mul] at cut
  have upper := cut.trans (Nat.mul_le_mul_right _ bound)
  have back : N*(M-D)+N*D = N*M := by rw [← Nat.mul_add,Nat.sub_add_cancel room]
  exact (Nat.add_le_add_right upper _).trans_eq back

variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E}
variable {w : E → Nat} {b d m a A C : Nat}

theorem star_recursion (hs : Simple G) (cub : Cubic G) (state : Realizes G b d m w)
    (hd : 3 ≤ d) (room : 2+a ≤ b) (ha : 0 < a) (hc : (A : ℝ) ≤ C*c a) :
    C*(2*m)+(2*b-2)*(A*d) ≤ (2*b-2)*(C*m) := by
  have size := (dense_size hs state.1 (by omega) cub.dense).1
  have lo := Inferior.rank_le_edges (readGraph G)
  rw [read_rank hs state.1,read_size hs] at lo
  obtain ⟨i⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card E)).1
  have ne : (active G).Nonempty := ⟨_,touched (left_star G i)⟩
  have each (v : V) (hv : v ∈ active G) : C*(∑ e ∈ star G v, w e) + A*d ≤ C*m := by
    obtain ⟨j,hj⟩ := active_iff.mp hv
    refine scaled_residual state hd (star_forced hs hj) ?_ ha hc
    rw [Finset.card_erase_of_mem hj,cub _ hv]
    exact room
  have h := sum_cuts _ ne size each
  rwa [sum_star hs,state.2.2] at h

theorem patch_recursion (hs : Simple G) (cub : Cubic G) (state : Realizes G b d m w)
    (hd : 3 ≤ d) (room : 3+a ≤ b) (ha : 0 < a) (hc : (A : ℝ) ≤ C*c a) :
    C*(5*m)+(3*b-3)*(A*d) ≤ (3*b-3)*(C*m) := by
  have size := (dense_size hs state.1 (by omega) cub.dense).2
  rw [Nat.card_eq_fintype_card,← Finset.card_univ] at size
  have lo := Inferior.rank_le_edges (readGraph G)
  rw [read_rank hs state.1,read_size hs] at lo
  let _ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card E)).1
  have each (i : E) (_ : i ∈ Finset.univ) : C*(∑ e ∈ patch G i, w e) + A*d ≤ C*m := by
    obtain ⟨K,hK,force⟩ := patch_forced hs cub i
    exact scaled_residual state hd force (by omega : K.card + a ≤ b) ha hc
  have h := sum_cuts _ Finset.univ_nonempty size each
  rw [sum_patch hs cub,state.2.2] at h
  exact h

end

end Multiplicidad.KWW
