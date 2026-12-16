/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RectosVecinos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SaturarCirculo

/-!
# Corrección de paridad en el coste de los enlaces

Si r es par, 4≤r<g y el círculo tiene longitud 2r, se exige un exceso total de al menos r/2. Un enlace no recto paga una unidad y, si los enlaces rectos saturan el máximo, paga dos. La conclusión cubre por igual los caminos y los ciclos hamiltonianos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La doble unidad se deduce de la separación mínima entre huecos, sin elegir una clase residual para los índices.

## Main results

* `Circle.bent_cost`: Coste mínimo de cada enlace no recto
* `Circle.parity`: Corrección de al menos medio radio en el exceso total
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Tramos
open scoped ENat Classical
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {G : SimpleGraph V} {p g : Nat}
variable {D : Duo G p} (C : Circle D) (T : Links D I)

theorem Circle.bent_cost (gir : (g : ℕ∞) ≤ G.egirth) (lo : D.r < g)
    (i : I) (bent : i ∉ C.lines T) :
    1 ≤ T.slack g i ∧
      ((∀ x, x < 2*D.r → x ∉ C.slots T → succAt D.r x ∈ C.slots T) → 2 ≤ T.slack g i) := by
  let x := C.place T i false
  let y := C.place T i true
  have hx : x < 2*D.r := C.place_lt T i false
  have hy : y < 2*D.r := C.place_lt T i true
  have n := mt (C.line_iff T).mpr bent
  have ne : antipode D.r x ≠ y := n
  have miss_x : x ∉ C.slots T := mt (C.slot_at T i false).mp n
  have miss_y : y ∉ C.slots T := mt (C.slot_at T i true).mp n
  have miss_a : antipode D.r x ∉ C.slots T := by
    intro h
    have d := C.slot_anti T h
    rw [anti_invol hx] at d
    exact miss_x d
  have price : gap D.r (antipode D.r x) y ≤ T.slack g i := C.near_anti T gir lo i false
  have nz := mt (gap_zero (anti_bound hx) hy).mp ne
  exact ⟨by omega,fun full => (hole_gap full (anti_bound hx) hy miss_a miss_y ne).trans price⟩

theorem Circle.bill {d : Nat} (each : ∀ i, i ∉ C.lines T → d ≤ T.slack g i) :
    (Fintype.card I - (C.lines T).card)*d ≤ ∑ i, T.slack g i := by
  let M := (Finset.univ : Finset I) \ C.lines T
  have sub : M ⊆ Finset.univ := Finset.subset_univ _
  have low := Finset.sum_le_sum (s := M) (fun i hi => each i (Finset.mem_sdiff.mp hi).2)
  have size : M.card = Fintype.card I - (C.lines T).card := by
    rw [show M = Finset.univ \ C.lines T from rfl,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ]
  rw [Finset.sum_const,size,Nat.nsmul_eq_mul] at low
  exact low.trans (Finset.sum_le_sum_of_subset sub)

include C in
theorem Circle.parity (gir : (g : ℕ∞) ≤ G.egirth) (lo : D.r < g)
    (big : 4 ≤ D.r) (even : D.r%2 = 0) : D.r/2 ≤ ∑ i, T.slack g i := by
  obtain ⟨limit,tight⟩ := separated_count (C.slots_in T)
    (fun h => C.no_successor T (by omega) even h)
  have size := C.slots_size T
  have count := C.num_links T
  have hp := D.mode
  rcases limit.eq_or_lt with h|h
  · have cost := C.bill T (d := 2) (fun i hi => (C.bent_cost T gir lo i hi).2 (tight h))
    omega
  · have cost := C.bill T (d := 1) (fun i hi => (C.bent_cost T gir lo i hi).1)
    omega

end

end Multiplicidad.Pareja
