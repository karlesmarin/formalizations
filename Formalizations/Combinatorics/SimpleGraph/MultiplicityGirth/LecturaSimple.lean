/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SoporteMultigrafo
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SoportesPares
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LongitudesSimples

/-!
# Recuperación de un grafo simple a partir de aristas etiquetadas

Si los pares de extremos del multigrafo no tienen lazos ni repeticiones, se forma un grafo simple con exactamente esos pares. La biyección entre palabras binarias y soportes pares conserva el cardinal del código. Con pesos unitarios la cota de distancia de las palabras garantiza la misma cota para la cintura del grafo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La lectura no exige que los vértices estén todos en el soporte, por lo que la contracción puede dejar vértices aislados.

## Main results

* `read_size`: Número exacto de aristas después de la lectura
* `read_count`: Cardinal del código como potencia de dos del rango gráfico
* `read_girth`: Cota de cintura a partir de palabras de peso unitario
* `read_length`: Recuperación de una longitud gráfica de rango y cintura prescritos
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open Multiplicidad.Betti Multiplicidad.Ciclos Multiplicidad.Paridad Multiplicidad.Longitudes
open scoped ENat Classical
noncomputable section

variable {V E : Type} {G : Multi V E}

def readGraph (G : Multi V E) := SimpleGraph.fromEdgeSet (Set.range (edge G))

theorem read_edges (hs : Simple G) : (readGraph G).edgeSet = Set.range (edge G) := by
  rw [readGraph,SimpleGraph.edgeSet_fromEdgeSet]
  ext a
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨e,rfl⟩ := h
  exact fun diag => hs.1 e (Sym2.mk_isDiag_iff.mp diag)

theorem read_size (hs : Simple G) : Nat.card (readGraph G).edgeSet = Nat.card E := by
  rw [read_edges hs,Nat.card_range_of_injective hs.2]

variable [Fintype V] [Fintype E] [DecidableEq V]

omit [Fintype V] in
theorem labels_belong (hs : Simple G) (x : E → ZMod 2) :
    ∀ a ∈ labels G x, a ∈ (readGraph G).edgeSet := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  rw [read_edges hs]
  exact ⟨i,rfl⟩

omit [Fintype V] in
theorem read_flag (hs : Simple G) {T : Finset (Sym2 V)}
    (ht : ∀ a ∈ T, a ∈ (readGraph G).edgeSet) :
    labels G (fun e => flag T (edge G e)) = T := by
  apply labels_flag
  rwa [read_edges hs] at ht

def readEquiv (hs : Simple G) : Words G ≃ evens (readGraph G) where
  toFun := fun x => ⟨labels G x.val,labels_belong hs x.val,(valid_iff_even hs x.val).mp x.property⟩
  invFun := fun T => ⟨fun e => flag T.val (edge G e),(valid_iff_even hs _).mpr (by
    rw [read_flag hs T.property.1]
    exact T.property.2)⟩
  left_inv := fun x => Subtype.ext (flag_labels hs x.val)
  right_inv := fun T => Subtype.ext (read_flag hs T.property.1)

theorem read_count (hs : Simple G) : Nat.card (Words G) = 2 ^ betti (readGraph G) :=
  (Nat.card_congr (readEquiv hs)).trans (evens_card _)

theorem read_girth (hs : Simple G) {d : Nat} (hd : Distance G d (fun _ => 1)) :
    (d : ℕ∞) ≤ (readGraph G).egirth := by
  apply (girth_iff _ _).mpr
  intro T ht even ne
  let x (e : E) := flag T (edge G e)
  have eq : labels G x = T := read_flag hs ht
  have good : Valid G x := (valid_iff_even hs x).mpr (by rwa [eq])
  have size : T.card = (support x).card := by
    rw [← eq,labels,Finset.card_image_of_injective _ hs.2]
  have low := hd x good ((support_nonempty x).mp (Finset.card_pos.mp
    (by rw [← size]; exact Finset.card_pos.mpr ne)))
  rwa [weight,Finset.sum_const,smul_eq_mul,mul_one,← size] at low

theorem read_length (hs : Simple G) {b d m : Nat}
    (h : Realizes G b d m (fun _ => 1)) : m ∈ Lengths b d := by
  refine ⟨V,inferInstance,readGraph G,?_,read_girth hs h.2.1,?_⟩
  · exact Nat.pow_right_injective (by decide : 2 ≤ 2) ((read_count hs).symm.trans h.1)
  · rw [read_size hs,Nat.card_eq_fintype_card]
    simpa [Nucleos.cost] using h.2.2

end

end Multiplicidad.Subdivision
