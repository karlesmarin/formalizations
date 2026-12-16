/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MasaUnitaria

/-!
# Monotonía del coste sistólico por recorte de rango

En un grafo simple finito conexo con primer Betti b se retienen un árbol generador y a aristas adicionales para cada 1≤a≤b. Las longitudes de los ciclos que sobreviven mantienen su cota y la masa total no aumenta. Si el umbral es positivo se renormaliza la masa del subgrafo. Así s(b)≤s(a) y c_a≤c_b.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba no necesita que los supremos se alcancen. La desigualdad puede no ser estricta.

## Main results

* `cut_rank`: Recorte conexo con el primer Betti exacto
* `restrict_weight`: Preservación del umbral y control de masa por restricción
* `systole_antitone`: Monotonía decreciente de la sístole suprema
* `c_mono`: Monotonía creciente del coste recíproco
-/

@[expose] public section

namespace Multiplicidad.Sistole

open SimpleGraph Multiplicidad.Betti Multiplicidad.Planar Multiplicidad.Longitudes
open scoped ENat Classical
noncomputable section

variable {V : Type} [Fintype V] {G J : SimpleGraph V} {a b : Nat} {t : ℝ}

theorem enough_vertices (hb : 0 < betti G) : 2 ≤ Nat.card V := by
  obtain ⟨u,P,hp⟩ := has_cycle hb
  have pos : 0 < P.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hp.isCircuit.isTrail.edges_nodup,Walk.length_edges]
    exact lt_of_lt_of_le (by decide : 0 < 3) hp.isCircuit.three_le_length
  obtain ⟨e,he⟩ := Finset.card_pos.mp pos
  have art := P.edges_subset_edgeSet (List.mem_toFinset.mp he)
  rw [Nat.card_eq_fintype_card]
  apply Fintype.one_lt_card_iff_nontrivial.mpr
  clear he
  induction e using Sym2.ind with
  | _ x y => exact ⟨x,y,(show G.Adj x y from art).ne⟩

theorem cut_rank (conn : G.Connected) (ha : 0 < a) (le : a ≤ betti G) :
    ∃ J ≤ G, J.Connected ∧ betti J = a := by
  obtain ⟨T,sub,tree⟩ := conn.exists_isTree_le
  have big := enough_vertices (ha.trans_le le)
  rw [connected_rank conn big] at le
  have dim := (isTree_iff_connected_and_card.mp tree).2
  obtain ⟨J,low,sub,size⟩ := retain_edges (m := Nat.card V + a - 1) sub (by omega) (by omega)
  have hc := tree.connected.mono low
  refine ⟨J,sub,hc,?_⟩
  rw [connected_rank hc big,size]
  omega

variable [DecidableEq V] {w : Sym2 V → ℝ}

theorem restrict_weight (sub : J ≤ G) (hw : Feasible G t w) :
    Feasible J t w ∧ (∑ e ∈ J.edgeFinset, w e) ≤ ∑ e ∈ G.edgeFinset, w e := by
  refine ⟨⟨fun e he => hw.1 e (edgeSet_mono sub he),?_⟩,?_⟩
  · intro u P hp
    have low := hw.2 u (P.mapLe sub) (hp.mapLe sub)
    simpa only [Walk.edges_mapLe_eq_edges] using low
  · exact Finset.sum_le_sum_of_subset_of_nonneg (edgeFinset_mono sub)
      (fun e he _ => hw.1 e (mem_edgeFinset.mp he))

theorem reduced_value (ha : 0 < a) (le : a ≤ b) (h : t ∈ values b) :
    t ≤ systole a := by
  by_cases pos : 0 < t
  · obtain ⟨W,fin,dec,H,conn,rfl,u,hu,size⟩ := h
    obtain ⟨K,sub,hc,r⟩ := cut_rank conn ha le
    obtain ⟨ok,high⟩ := restrict_weight sub hu
    have rank : 0 < betti K := r ▸ ha
    have mass := pos.trans_le (mass_lower rank ok)
    apply le_trans _ (systole_upper ha
      ⟨W,fin,dec,K,hc,r,_,normalized ok rfl mass⟩)
    rw [le_div_iff₀ mass]
    exact mul_le_of_le_one_right pos.le (high.trans_eq size)
  · exact (le_of_not_gt pos).trans (systole_pos ha).le

theorem systole_antitone (ha : 0 < a) (le : a ≤ b) : systole b ≤ systole a := by
  obtain ⟨_,h⟩ := unit_value (ha.trans_le le) (theta_member (ha.trans_le le) 4 0 (by decide))
  exact csSup_le ⟨_,h⟩ (fun _ z => reduced_value ha le z)

theorem c_mono (ha : 0 < a) (le : a ≤ b) : c a ≤ c b :=
  inv_anti₀ (systole_pos (ha.trans_le le)) (systole_antitone ha le)

end

end Multiplicidad.Sistole
