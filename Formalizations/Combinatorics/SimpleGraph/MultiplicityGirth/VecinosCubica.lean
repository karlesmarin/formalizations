/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CrecerCubica

/-!
# Test de vecinos disponibles en cada bifurcación

Los bits de una fila realizada describen vecinos reales distintos. Si la fila tiene menos de tres posiciones, falta algún vecino del pivote. Cuando este vecino ya tiene etiqueta se comprueba que no es el propio pivote, no estaba marcado, no tiene tres vecinos ya marcados y no comparte con el pivote ningún vecino marcado. La última exclusión exige ausencia de triángulos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Justifica los descartes locales usados en los dos órdenes del piloto. No clasifica las hojas completas.

## Main results

* `Picture.missing`: Existe un vecino aún no marcado.
* `Picture.openIndex`: Todo vecino antiguo no marcado sobrevive a los descartes.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

open Multiplicidad.Subdivision Multiplicidad.KWW
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E}
variable {k a u v : Nat} {f : Nat → V}

def known (a u : Nat) (f : Nat → V) := (onBits (row a u)).image f

theorem Picture.atRow (h : Picture G k a f) (small : u < 16) {j : Nat}
    (m : (row a u).testBit j = true) : j < k ∧ (readGraph G).Adj (f u) (f j) := by
  obtain ⟨inc,lt⟩ := (row_any _ _ _).mp m
  exact (h.inc _ small _ lt inc).2

theorem Picture.sub (h : Picture G k a f) (small : u < 16) :
    known a u f ⊆ neighbors G (f u) := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨lt,adj⟩ := h.atRow small ((mem_onBits (row_lt _ _)).mp hj)
  exact Finset.mem_filter.mpr ⟨h.activeAt j lt,adj⟩

theorem Picture.count (h : Picture G k a f) (small : u < 16) :
    (known a u f).card = (onBits (row a u)).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj eq
  have inside (t) (ht : t ∈ onBits (row a u)) :=
    (h.atRow small ((mem_onBits (row_lt _ _)).mp ht)).1
  exact h.inj _ (inside _ hi) _ (inside _ hj) eq

theorem Picture.missing (h : Picture G k a f) (hs : Simple G) (cub : Cubic G)
    (hk : k ≤ 16) (hu : u < k) (openRow : three (row a u) = false) :
    ∃ x ∈ neighbors G (f u), x ∉ known a u f := by
  have size := neighbors_card hs cub (h.activeAt u hu)
  apply Finset.not_subset.mp
  intro sub
  have le := Finset.card_le_card sub
  rw [size,h.count (hu.trans_le hk)] at le
  exact Bool.false_ne_true (openRow.symm.trans ((three_row a u).mpr le))

theorem Picture.openIndex (h : Picture G k a f) (hs : Simple G) (cub : Cubic G)
    (tri : TriangleFree G) (hk : k ≤ 16) (hu : u < k) (hv : v < k)
    (adj : (readGraph G).Adj (f u) (f v)) (missing : f v ∉ known a u f) :
    u ≠ v ∧ (row a u).testBit v = false ∧ row a u &&& row a v = 0 ∧
      three (row a v) = false := by
  have su := hu.trans_le hk
  have sv := hv.trans_le hk
  have gap : (row a u).testBit v = false := by
    apply Bool.eq_false_iff.mpr
    exact fun m => missing (Finset.mem_image.mpr ⟨v,(mem_onBits (row_lt _ _)).mpr m,rfl⟩)
  refine ⟨fun e => adj.ne (congrArg f e),gap,?_,?_⟩
  · by_contra nz
    obtain ⟨j,m,_⟩ := erase_one _ nz
    rw [Nat.testBit_and,Bool.and_eq_true] at m
    exact tri _ _ _ adj (h.atRow sv m.2).2 (h.atRow su m.1).2.symm
  apply Bool.eq_false_iff.mpr
  intro full
  have le := (three_row a v).mp full
  rw [← h.count sv,← neighbors_card hs cub (h.activeAt _ hv)] at le
  have all := Finset.eq_of_subset_of_card_le (h.sub sv) le
  have mem : f u ∈ known a v f := by
    rw [all]
    exact Finset.mem_filter.mpr ⟨h.activeAt u hu,adj.symm⟩
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp mem
  have m := (mem_onBits (row_lt _ _)).mp hj
  have eq := h.inj j (h.atRow sv m).1 u hu e
  subst j
  rw [row_bit _ _ su] at m
  rw [row_bit _ _ sv,h.sym _ sv _ su m] at gap
  contradiction

end

end Multiplicidad.TablaCubica
