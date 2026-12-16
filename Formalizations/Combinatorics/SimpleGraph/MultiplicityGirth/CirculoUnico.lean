/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PuertosPositivos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PuntosArista

/-!
# Cuando r es menor que g hay un solo círculo simple de 2r puertos

La diferencia simétrica de las filas es par y no vacía. Si
r<g, quitar un ciclo dejaría un conjunto par de tamaño menor que
g y, por tanto, vacío. El ciclo recorre todo el soporte variable
sin repetir vértices antes de volver al inicial. Se obtiene una
biyección de las posiciones 0 a 2r−1 con el soporte del círculo.
Los vértices fuera del soporte pueden seguir en el grafo ambiente.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Primer paso de la rama de pocas diferencias, sin suponer de antemano un círculo simple.

## Main results

* `Duo.circle`: Existencia del ciclo completo de la diferencia simétrica para r<g.
* `Circle.bijection`: Enumeración de todos los puertos sin repeticiones.
* `Circle.support_size`: El soporte variable tiene cardinal 2r.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Tramos Multiplicidad.Paridad Multiplicidad.Betti
open Multiplicidad.Saturacion
open scoped ENat Classical symmDiff

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p g : Nat}

structure Circle (D : Duo G p) where
  start : V
  W : D.H.Walk start start
  cycle : W.IsCycle
  span : W.length = 2*D.r

theorem Duo.circle (D : Duo G p) (gir : (g : ℕ∞) ≤ G.egirth) (low : D.r < g) :
    Nonempty (Circle D) := by
  obtain ⟨e,he⟩ := D.changed
  have hit : e ∈ D.delta := Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp he))
  obtain ⟨u,W,hw,seen,sub⟩ := cycle_inside D.inside D.even hit
  have even : EvenEdges W.edges.toFinset := by
    intro x
    rw [trail_parity W hw.isCircuit.isTrail.edges_nodup,ZModModule.add_self]
  have nonempty : W.edges.toFinset.Nonempty := ⟨e,List.mem_toFinset.mpr seen⟩
  have a := (girth_iff _ _).mp gir _ (fun _ h => D.inside _ (sub h)) even nonempty
  have eq : D.delta \ W.edges.toFinset = D.delta ∆ W.edges.toFinset := by
    ext f
    simp only [Finset.mem_sdiff,Finset.mem_symmDiff]
    exact or_iff_left (fun h => h.2 (sub h.1)) |>.symm
  have emp : D.delta \ W.edges.toFinset = ∅ := by
    by_contra miss
    have size := Finset.card_sdiff_of_subset sub
    have b := (girth_iff _ _).mp gir (D.delta \ W.edges.toFinset)
      (fun _ h => D.inside _ (Finset.mem_sdiff.mp h).1)
      (by rw [eq]; exact even_diff D.even even)
      (Finset.nonempty_iff_ne_empty.mpr miss)
    have := D.delta_size
    omega
  have same := Finset.Subset.antisymm sub (Finset.sdiff_eq_empty_iff_subset.mp emp)
  have size := D.delta_size
  rw [← same,List.toFinset_card_of_nodup hw.isCircuit.isTrail.edges_nodup,
    Walk.length_edges] at size
  exact ⟨⟨u,W,hw,size⟩⟩

variable {D : Duo G p} (C : Circle D)

abbrev Circle.atPos (i : Nat) := C.W.getVert i

omit [Fintype V] in
theorem Circle.atPort {i : Nat} (hi : i < 2*D.r) : C.atPos i ∈ D.H.support :=
  (C.W.adj_getVert_succ (by rwa [C.span] : i < C.W.length)).mem_support_left

omit [Fintype V] in
theorem Circle.injective {i j : Nat} (hi : i < 2*D.r) (hj : j < 2*D.r)
    (eq : C.atPos i = C.atPos j) : i = j :=
  C.cycle.getVert_injOn' (show i ≤ C.W.length-1 by rw [C.span]; omega)
    (show j ≤ C.W.length-1 by rw [C.span]; omega) eq

def Circle.enumerate (i : Fin (2*D.r)) : D.H.support :=
  ⟨C.atPos i,C.atPort i.isLt⟩

theorem Circle.bijection : Function.Bijective C.enumerate := by
  have inj : Function.Injective C.enumerate := by
    intro i j h
    exact Fin.ext (C.injective i.isLt j.isLt (congrArg Subtype.val h))
  have b := Nat.card_le_card_of_injective C.enumerate inj
  rw [Nat.card_fin] at b
  have size : Fintype.card (Fin (2*D.r)) = Fintype.card D.H.support := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_fin]
    exact le_antisymm b D.support_le
  exact (Fintype.bijective_iff_injective_and_card C.enumerate).mpr ⟨inj,size⟩

include C in
theorem Circle.support_size : Nat.card D.H.support = 2*D.r := by
  have h := Nat.card_congr (Equiv.ofBijective C.enumerate C.bijection)
  rwa [Nat.card_fin,eq_comm] at h

end Multiplicidad.Pareja
