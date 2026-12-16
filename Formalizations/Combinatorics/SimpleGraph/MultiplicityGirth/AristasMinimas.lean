/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RangoSubgrafo
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RangoSaturado
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RangoCinco33
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Triangulos5
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CostePlanar
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DatosInferiores

/-!
# Las tres ramas del recuento inferior para dieciséis caminos

Se prueban la ausencia de puentes en la parte variable y la cota m ≥ 3g
para toda familia de al menos dieciséis caminos hamiltonianos con extremos
fijos y conjuntos de aristas distintos, en un grafo simple finito de
cintura al menos g. El resultado depende de dos hipótesis externas explícitas.
SixLaw es la cota sistólica de rango seis, ya extendida a componentes
disjuntas. FiveLaw pide a rango cinco y sin puentes los datos de las caras
o una de las dos obstrucciones de Kuratowski. Se deducen las exclusiones
de ambas obstrucciones. No se presupone que todo testigo de caras sea un
dibujo topológico.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Enlace de los rangos cuatro, cinco y seis o superior del Teorema 9. No se formalizan las dos entradas externas.

## Main results

* `variable_no_bridge`: Cada arista variable pertenece a una diferencia par de caminos.
* `six_or_more`: El caso de rango seis basta para todos los rangos superiores.
* `min_edges`: Deducción de m ≥ 3g para al menos dieciséis caminos bajo FiveLaw y SixLaw.
-/

@[expose] public section

namespace Multiplicidad.Inferior

open SimpleGraph Multiplicidad.Betti Multiplicidad.Cuota
open Multiplicidad.Saturacion Multiplicidad.Subdivision
open scoped ENat Classical symmDiff

/-- Forma requerida del caso b = 6 de la proposición sistólica. -/
def SixLaw (g : Nat) : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V), betti H = 6 →
    (g : ℕ∞) ≤ H.egirth → 3*g ≤ Nat.card H.edgeSet

/-- Alternativa topológica restringida a grafos sin puentes de rango cinco. -/
def FiveLaw : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V), betti H = 5 →
    (∀ e ∈ H.edgeSet, ¬ H.IsBridge e) →
      (∃ (F : Type) (_ : Fintype F), Nonempty (Planar.Drawing H F)) ∨
      Nonempty (Grid H) ∨ Nonempty (Five H)

variable {V ι : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {u v : V} {g : Nat}

theorem variable_no_bridge (p : ι → G.Walk u v) (hp : ∀ i, (p i).IsHamiltonian) :
    let H := variableGraph (routeSets p)
    ∀ e ∈ H.edgeSet, ¬ H.IsBridge e := by
  intro H e he
  rw [show H = variableGraph (routeSets p) from rfl,variableGraph,edgeSet_fromEdgeSet] at he
  obtain ⟨⟨i,j,hi,hj⟩,_⟩ := he
  obtain ⟨sub,even⟩ :=
    mem_evens.mp (changes (routeSets p) (route_sets_le p) (path_rule p hp) i j)
  exact Paridad.no_bridge (fun _ h => mem_edges.mp (sub h)) even
    (Finset.mem_symmDiff.mpr (Or.inl ⟨hi,hj⟩))

omit [DecidableEq V] in
theorem six_or_more (sys : SixLaw g) (H : SimpleGraph V) (hb : 6 ≤ betti H)
    (hg : (g : ℕ∞) ≤ H.egirth) : 3*g ≤ Nat.card H.edgeSet := by
  obtain ⟨J,sub,r⟩ := rank_slice hb
  refine (sys V J r (hg.trans (egirth_anti sub))).trans ?_
  rw [← size,← size]
  exact Finset.card_le_card (fun _ h => mem_edges.mpr (edgeSet_mono sub (mem_edges.mp h)))

theorem min_edges [Fintype ι] (top : FiveLaw) (sys : SixLaw g)
    (p : ι → G.Walk u v) (hp : ∀ i, (p i).IsHamiltonian)
    (inj : Function.Injective (routeSets p)) (many : 16 ≤ Fintype.card ι)
    (hg : (g : ℕ∞) ≤ G.egirth) :
    3*g ≤ Nat.card (variableGraph (routeSets p)).edgeSet := by
  let H := variableGraph (routeSets p)
  let _ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have low : 4 ≤ betti H := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact many.trans (hamilton_paths p hp inj)
  by_cases r4 : betti H = 4
  · exact (Nat.mul_le_mul_right g (by decide : 3 ≤ 4)).trans (rank_four p hp inj many r4 hg)
  by_cases r5 : betti H = 5
  · rcases top V H r5 (variable_no_bridge p hp) with ⟨F,fin,⟨D⟩⟩|gr|fi
    · let _ : Fintype F := fin
      have m := Planar.variable_girth (routeSets p) (route_sets_le p) inj D hg
      change betti (variableGraph (routeSets p)) = 5 at r5
      rw [r5] at m
      omega
    · obtain ⟨grid⟩ := gr
      exact False.elim ((exclude_grid p hp inj many r5).false grid)
    · obtain ⟨five⟩ := fi
      have h := five.rank_six
      omega
  exact six_or_more sys H (by omega) (join_girth _ (route_sets_le p) hg).2

end Multiplicidad.Inferior
