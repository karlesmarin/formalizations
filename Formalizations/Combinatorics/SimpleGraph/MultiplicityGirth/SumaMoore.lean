/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuentaMoore

/-!
# Doble recuento finito de extensiones sin retroceso

La suma de los recuentos hasta profundidad k sobre todas las
aristas orientadas se expresa exactamente mediante los grados y
volúmenes locales. Cada prolongación tras un vértice v tiene
grado(v)−1 predecesores admisibles. Bajo grado mínimo dos, cada
rama contiene al menos k+1 extensiones contando todas las longitudes.
No se usa independencia ni regularidad ni se impone aquí cintura.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Forma sumada del argumento de promedios en el artículo, con cantidades enteras.

## Main results

* `swap_arcs`: Reindexación de la suma por aristas orientadas.
* `total_step`: Recurrencia exacta de la suma de extensiones.
* `volume_low`: Cota local bajo grado mínimo dos.
-/

@[expose] public section

namespace Multiplicidad.Moore

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k : Nat} {u v : V}

def volume (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) (u : V) :=
  ∑ v ∈ G.neighborFinset u, count G k u v

def total (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) := ∑ u, volume G k u

omit [DecidableEq V] in
theorem swap_arcs (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → Nat) :
    (∑ u, ∑ v ∈ G.neighborFinset u, f u v) =
    (∑ v, ∑ u ∈ G.neighborFinset v, f u v) := by
  simp_rw [neighborFinset_eq_filter,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
  by_cases e : G.Adj u v
  · simp [e,e.symm]
  · have ne : ¬ G.Adj v u := fun h => e h.symm
    simp [e,ne]

theorem arc_sum (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (k : Nat) :
    (∑ u ∈ G.neighborFinset v, count G (k+1) u v) + volume G k v =
      G.degree v * (1+volume G k v) := by
  unfold volume
  rw [← Finset.sum_add_distrib,← card_neighborFinset_eq_degree,← Nat.nsmul_eq_mul,
    ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro u hu
  rw [count,Nat.add_assoc,Finset.sum_erase_add _ _ hu]

theorem total_step (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) :
    total G (k+1) + total G k =
      ∑ v, G.degree v * (1+volume G k v) := by
  change (∑ u, ∑ v ∈ G.neighborFinset u, count G (k+1) u v) + (∑ v, volume G k v) = _
  rw [swap_arcs,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => arc_sum G v k)

theorem count_low (delta : ∀ v, 2 ≤ G.degree v) (e : G.Adj u v) (k : Nat) :
    k+1 ≤ count G k u v := by
  induction k generalizing u v with
  | zero => simp [count]
  | succ k ih =>
    rw [count]
    have mem := (G.mem_neighborFinset v u).mpr e.symm
    have d := delta v
    have nz : 0 < ((G.neighborFinset v).erase u).card := by
      rw [Finset.card_erase_of_mem mem,card_neighborFinset_eq_degree]
      omega
    obtain ⟨w,hw⟩ := Finset.card_pos.mp nz
    have f := (G.mem_neighborFinset v w).mp (Finset.mem_erase.mp hw).2
    have a := (ih f).trans (Finset.single_le_sum (f := count G k v)
      (fun _ _ => Nat.zero_le _) hw)
    omega

theorem volume_low (delta : ∀ v, 2 ≤ G.degree v) (v : V) (k : Nat) :
    G.degree v * (k+1) ≤ volume G k v := by
  have t := Finset.sum_le_sum (s := G.neighborFinset v)
    (fun u hu => count_low delta ((G.mem_neighborFinset v u).mp hu) k)
  rw [Finset.sum_const,card_neighborFinset_eq_degree,Nat.nsmul_eq_mul] at t
  exact t

end Multiplicidad.Moore
