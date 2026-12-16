/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RangoUnion
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.OrdenInferior

/-!
# Aplicación de los recuentos de la cota inferior a una familia hamiltoniana

A partir de una familia de hasta 18 caminos de Hamilton de extremos comunes
se calculan los dos grafos U y H, sus rangos y aristas, y el número q dado
por las cuotas y las aristas de H en un recorrido de referencia. Se verifican
los datos combinatorios de la iteración aritmética. Como entradas quedan
la estimación externa sobre rangos, la exigencia de m≥3g y la cota de
empaquetamiento qg≤2n+m√m, con n≤g² y g≥3.
La identificación de q con el número de tramos de un camino y la prueba
geométrica del empaquetamiento se tratan aparte.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Paso de las cardinalidades de los dos grafos a las magnitudes reales de Counts.

## Main results

* `quota_count`: Desigualdades de cuotas para q calculado en un camino.
* `route_size`: Cada conjunto de aristas de un camino tiene n−1 elementos.
* `family_counts`: Entrada de la iteración aritmética desde una familia hamiltoniana.
-/

@[expose] public section

namespace Multiplicidad.Inferior

open SimpleGraph Multiplicidad.Betti Multiplicidad.Cuota
open scoped ENat Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {u v : V} (S : ι → Finset (Sym2 V))

/-- Número de huecos entre vértices del soporte tras descontar los pasos de H. -/
def stretches (i : ι) :=
  Nat.card (variableGraph S).support - (S i ∩ edges (variableGraph S)).card - 1

theorem quota_count (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) (hr : Same S) (i : ι) :
    let H := variableGraph S
    let m := Nat.card H.edgeSet
    2 * stretches S i ≤ Nat.card H.support ∧ Nat.card H.support ≤ m ∧
      m ≤ 2 * stretches S i + 2 + 3 * betti H := by
  obtain ⟨eq,a,b,c⟩ := degree_totals S hs hr i
  dsimp only [betti,stretches]
  omega

omit [Fintype V] in
def routeSets (p : ι → G.Walk u v) (i : ι) := (p i).edges.toFinset

omit [Fintype V] in
theorem route_sets_le (p : ι → G.Walk u v) :
    ∀ i e, e ∈ routeSets p i → e ∈ G.edgeSet :=
  fun i _ h => (p i).edges_subset_edgeSet (List.mem_toFinset.mp h)

theorem route_size (p : ι → G.Walk u v) (hp : ∀ i, (p i).IsHamiltonian) :
    ∀ i, (routeSets p i).card + 1 = Nat.card V := by
  intro i
  unfold routeSets
  rw [List.toFinset_card_of_nodup (hp i).isPath.isTrail.edges_nodup,Walk.length_edges,
    ← Walk.length_support,(hp i).length_support,Nat.card_eq_fintype_card]

/-- La consecuencia de la estimación de rango que se usará en los dos grafos. -/
def SparseLaw (g : Nat) : Prop :=
  ∀ (A : Type) [Fintype A] (H : SimpleGraph A), (g : ℕ∞) ≤ H.egirth →
    Sparse g (Nat.card H.edgeSet) (betti H)

def Packed (g : Nat) (i : ι) : Prop :=
  let m := (Nat.card (variableGraph S).edgeSet : ℝ)
  (stretches S i : ℝ) * g ≤ 2 * (Nat.card V : ℝ) + m * Real.sqrt m

theorem family_counts [Fintype ι] {g : Nat} (hg : 3 ≤ g) (hk : Fintype.card ι ≤ 18)
    (bound : Nat.card V ≤ g^2) (sp : SparseLaw g) (gir : (g : ℕ∞) ≤ G.egirth)
    (p : ι → G.Walk u v) (hp : ∀ i, (p i).IsHamiltonian)
    (enough : 3*g ≤ Nat.card (variableGraph (routeSets p)).edgeSet)
    (i : ι) (geom : Packed (routeSets p) g i) :
    let H := variableGraph (routeSets p)
    let U := joined (routeSets p)
    Counts g (Nat.card V) (Nat.card H.edgeSet) (betti H) (stretches (routeSets p) i)
      (Nat.card U.edgeSet) (betti U) := by
  let L := routeSets p
  let H := variableGraph L
  let U := joined L
  have hs := route_sets_le p
  have pos : 0 < Nat.card (variableGraph L).edgeSet := by
    change 3*g ≤ Nat.card (variableGraph L).edgeSet at enough
    omega
  obtain ⟨sub,upper,missing⟩ := join_estimates L hs (route_size p hp) pos
  have count := (quota_count L hs (path_rule p hp) i).2.2
  obtain ⟨ug,hg'⟩ := join_girth L hs gir
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,geom,sp V U ug,sp V H hg'⟩
  · exact_mod_cast bound
  · exact_mod_cast enough
  · exact_mod_cast sub
  · exact_mod_cast upper.trans (Nat.mul_le_mul_right _ hk)
  · exact_mod_cast rank_le_edges U
  · exact_mod_cast rank_le_edges H
  · exact_mod_cast missing.trans (Nat.mul_le_mul_right _ hk)
  · exact_mod_cast count

end

end Multiplicidad.Inferior
