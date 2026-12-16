/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EnlacesPareja
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Los enlaces positivos usan puertos de dos en dos sin colisiones

La diferencia simétrica de las dos filas tiene, en su soporte,
grado dos o cuatro. Cada uno de esos vértices tiene a lo sumo una
arista común incidente. Los extremos de los enlaces positivos forman
por tanto una familia inyectiva de puertos del soporte. Esto vale
también cuando se han dejado tramos terminales comunes sin recortar.
No se identifican aquí los puertos formales de los enlaces nulos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Control de incidencias y extremos en todos los regímenes de r.

## Main results

* `Duo.at_port`: En cada vértice variable el grado es dos o cuatro y la cuota común a lo sumo uno.
* `Links.port_inj`: Los dos extremos de cada enlace positivo y los de enlaces diferentes son todos distintos.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Cuota Multiplicidad.Tramos Multiplicidad.Saturacion
open scoped symmDiff Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p : Nat}
variable (D : Duo G p)

theorem Duo.at_port {x : V} (hx : x ∈ D.H.support) :
    (hits D.delta x = 2 ∨ hits D.delta x = 4) ∧ hits (D.left ∩ D.right) x ≤ 1 := by
  obtain ⟨y,h⟩ := hx
  have pos : 0 < hits D.delta x := by
    have e : s(x,y) ∈ D.delta := by
      rw [← D.edge_delta,mem_edges]
      exact h
    exact Finset.card_pos.mpr ⟨s(x,y),Finset.mem_filter.mpr ⟨e,by simp⟩⟩
  have t := hit_identity D.left D.right x
  rw [← D.same x] at t
  have b := D.blue.bound x
  unfold Duo.delta at *
  omega

theorem Duo.delta_hits (x : V) : hits D.delta x = D.H.degree x := by
  rw [← D.edge_delta,← card_incidenceFinset_eq_degree]
  unfold hits
  congr 1
  ext e
  simp [Cuota.star,mem_incidenceFinset,incidenceSet]

theorem Duo.support_le : Nat.card D.H.support ≤ 2*D.r := by
  have h := D.H.sum_degrees_support_eq_twice_card_edges
  have size : D.H.edgeFinset.card = 2*D.r := by
    rw [edgeFinset_card,← Nat.card_eq_fintype_card,← size,D.edge_delta,D.delta_size]
  have low : (∑ _ ∈ D.H.support.toFinset, (2 : Nat)) ≤
      ∑ x ∈ D.H.support.toFinset, D.H.degree x := by
    refine Finset.sum_le_sum (fun x hx => ?_)
    rw [← D.delta_hits]
    have := (D.at_port (Set.mem_toFinset.mp hx)).1
    omega
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Set.toFinset_card,h,size] at low
  rw [Nat.card_eq_fintype_card]
  omega

variable {D} {I : Type} [Fintype I] (T : Links D I)

def Links.port (x : I × Bool) : V := (T.R x.1).tip x.2

omit [Fintype V] in
theorem Links.on_ring (x : I × Bool) : T.port x ∈ D.H.support :=
  (T.R x.1).marked x.2

theorem Links.port_inj : Function.Injective T.port := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change (T.R i).tip a = (T.R j).tip b at h
  by_cases same : i = j
  · subst j
    have sep := T.separate i a
    cases a <;> cases b <;> simp_all
  obtain ⟨e,ei,ex⟩ := T.incident i a
  obtain ⟨f,fj,fx⟩ := T.incident j b
  rw [← h] at fx
  have few := (D.at_port ((T.R i).marked a)).2
  have hit : e = f := Finset.card_le_one.mp few e (Finset.mem_filter.mpr ⟨T.common i ei,ex⟩)
    f (Finset.mem_filter.mpr ⟨T.common j fj,fx⟩)
  subst f
  exact False.elim (Finset.disjoint_left.mp (T.dis i j same) ei fj)

end Multiplicidad.Pareja
