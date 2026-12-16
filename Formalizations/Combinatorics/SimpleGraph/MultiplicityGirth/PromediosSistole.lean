/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.VecindadesSistole

/-!
# Promedios cúbicos para los rangos tres y seis

Se verifican los dos dobles recuentos del lema 2.4 de Kennard, Wiemeler y Wilking en los rangos necesarios. Si cada complemento de una estrella en rango tres cuesta al menos d, entonces el peso total es al menos 2d. Si cada complemento de una vecindad de arista en rango seis cuesta al menos 2d, el total es al menos 3d.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Los grafos son cúbicos simples en su soporte. Este módulo realiza los promedios, con las hipótesis locales sobre los complementos explícitas. El control de rango al borrar las aristas se trata por separado.

## Main results

* `star_average`: Recuento de las estrellas para el rango tres
* `patch_average`: Recuento de las vecindades de aristas para el rango seis
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Nucleos
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E}
variable {w : E → Nat} {d m : Nat}

theorem star_average (hs : Simple G) (hc : Cubic G) (state : Realizes G 3 d m w)
    (low : ∀ v ∈ active G, (∑ e ∈ star G v, w e) + d ≤ m) : 2*d ≤ m := by
  have bound := dense_size hs state.1 (by decide) hc.dense
  have lo := Inferior.rank_le_edges (readGraph G)
  rw [read_rank hs state.1,read_size hs] at lo
  obtain ⟨i⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card E)).1
  have has := low _ (touched (left_star G i))
  have top : (∑ v ∈ active G, ∑ e ∈ star G v, w e) ≤ ∑ _v ∈ active G, (m-d) :=
    Finset.sum_le_sum (fun v hv => Nat.le_sub_of_add_le (low v hv))
  rw [sum_star hs,state.2.2,Finset.sum_const,smul_eq_mul] at top
  have scaled := top.trans (Nat.mul_le_mul_right _ bound.1)
  omega

theorem patch_average (hs : Simple G) (hc : Cubic G) (state : Realizes G 6 d m w)
    (low : ∀ i, (∑ e ∈ patch G i, w e) + 2*d ≤ m) : 3*d ≤ m := by
  have bound := dense_size hs state.1 (by decide) hc.dense
  have lo := Inferior.rank_le_edges (readGraph G)
  rw [read_rank hs state.1,read_size hs] at lo
  obtain ⟨i⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card E)).1
  have has := low i
  have top : (∑ i, ∑ e ∈ patch G i, w e) ≤ ∑ _i : E, (m-2*d) :=
    Finset.sum_le_sum (fun j _ => Nat.le_sub_of_add_le (low j))
  rw [sum_patch hs hc,state.2.2,Finset.sum_const,smul_eq_mul,Finset.card_univ,
    ← Nat.card_eq_fintype_card] at top
  have scaled := top.trans (Nat.mul_le_mul_right _ bound.2)
  omega

end

end Multiplicidad.KWW
