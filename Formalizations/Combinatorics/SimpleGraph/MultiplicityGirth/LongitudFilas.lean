/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.IncidenciaSignos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CinturaPar

/-!
# Longitud de las palabras del núcleo binario

Una palabra no nula anulada por la incidencia con signos determina
un conjunto par no vacío de aristas del grafo. Con cintura al menos g
su peso es al menos g. Por consiguiente, seis combinaciones no nulas
de filas de una matriz anulada por la incidencia, con peso de columna
a lo sumo dos, implican m ≥ 3g. La prueba no necesita que las palabras
sean distintas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Paso gráfico desde la cobertura de seis filas hasta el coste en aristas bajo las hipótesis matriciales explícitas.

## Main results

* `weight_bound`: El peso de una palabra no nula es al menos g.
* `six_bound`: La cobertura doble por seis palabras implica m ≥ 3g.
-/

@[expose] public section

namespace Multiplicidad.FilasGrafo

open SimpleGraph Matrix Multiplicidad.Betti Multiplicidad.Paridad
open scoped ENat Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {H : SimpleGraph V}
variable [Fintype H.edgeSet] {P : Finset (Sym2 V)} {g : Nat}

theorem weight_bound (gir : (g : ℕ∞) ≤ H.egirth) (f : H.edgeSet → ZMod 2)
    (hf : weighted (ZMod 2) H P *ᵥ f = 0) (ne : f ≠ 0) :
    g ≤ ∑ e, (f e).val := by
  let L := Finset.univ.filter (fun e : H.edgeSet => f e ≠ 0)
  let T := L.image Subtype.val
  have inside : ∀ e ∈ T, e ∈ H.edgeSet := by
    intro e he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    exact a.property
  have one : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have avoid : T.Nonempty := by
    by_contra no
    apply ne
    funext e
    by_contra hn
    exact no ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e,hn⟩)⟩
  have even : EvenEdges T := by
    intro x
    by_cases h : x ∈ H.support
    · have eq := congrFun hf ⟨x,h⟩
      change (∑ e : H.edgeSet, weighted (ZMod 2) H P ⟨x,h⟩ e * f e) = 0 at eq
      unfold T L
      rw [Finset.sum_image Subtype.val_injective.injOn,Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl ?_) eq
      intro e _
      have sg : sign (ZMod 2) P e.val = 1 := by simp [sign,ZModModule.neg_eq_self]
      by_cases use : f e = 0
      · simp [use]
      · simp [one _ use,pulse,weighted,sg]
    · apply Finset.sum_eq_zero
      intro e he
      have edge := inside _ he
      have off : x ∉ e := by
        intro hit
        apply h
        induction e using Sym2.ind with
        | _ u v =>
          have a : H.Adj u v := edge
          rcases Sym2.mem_iff.mp hit with rfl|rfl
          · exact a.mem_support_left
          · exact a.mem_support_right
      simp [pulse,off]
  refine ((girth_iff _ _).mp gir T inside even avoid).trans_eq ?_
  unfold T L
  rw [Finset.card_image_of_injective _ Subtype.val_injective]
  refine Eq.trans (b := ∑ e, if f e ≠ 0 then (1 : Nat) else 0) ?_ ?_
  · rw [← Finset.sum_filter,Finset.sum_const]
    simp
  apply Finset.sum_congr rfl
  intro e _
  by_cases z : f e = 0
  · simp [z]
  · rw [one _ z]
    decide

theorem six_bound {ι : Type} [Fintype ι] (gir : (g : ℕ∞) ≤ H.egirth)
    (M : Matrix ι H.edgeSet (ZMod 2)) (zero : weighted (ZMod 2) H P * Mᵀ = 0)
    (v : Fin 6 → ι → ZMod 2) (ne : ∀ j, M.vecMul (v j) ≠ 0)
    (cap : ∀ e, (∑ j, (M.vecMul (v j) e).val) ≤ 2) :
    3*g ≤ Nat.card H.edgeSet := by
  have low (j : Fin 6) : g ≤ ∑ e, (M.vecMul (v j) e).val :=
    weight_bound (P := P) gir _ (by rw [Matrix.mulVec_vecMul,zero,Matrix.zero_mulVec]) (ne j)
  have both := Finset.sum_le_sum (s := Finset.univ) (fun j _ => low j)
  rw [Finset.sum_comm] at both
  have total := both.trans (Finset.sum_le_sum (fun e _ => cap e))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at total
  rw [Nat.card_eq_fintype_card]
  omega

end

end Multiplicidad.FilasGrafo
