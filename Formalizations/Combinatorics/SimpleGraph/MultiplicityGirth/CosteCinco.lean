/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CasosFilas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.FamiliasCerradas

/-!
# La cota de rango cinco sin hipótesis de planitud

Toda familia de al menos dieciséis selecciones distintas de aristas
de un grafo simple finito con cuotas fijas y grafo variable de rango
cinco y cintura al menos g tiene al menos 3g aristas variables. La prueba
distingue si las diferencias generan cinco dimensiones o si son cerradas
por suma. En el caso cerrado se verifica la paridad de las intersecciones
usando las cuotas enteras. No se presupone el teorema de Kuratowski,
una alternativa de dibujo ni la tabla sistólica.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Cierre del rango cinco por las cuotas de la familia, sin extender la conclusión a todos los grafos de rango cinco.

## Main results

* `balanced_intersection`: Dos cambios y su suma que conservan las cuotas tienen intersección par.
* `closed_cost`: Al menos ocho cambios cerrados de cuota fija implican m ≥ 3g.
* `rank_five`: Coste de dieciséis selecciones distintas de rango variable cinco.
-/

@[expose] public section

namespace Multiplicidad.FilasGrafo

open SimpleGraph Multiplicidad.Betti Multiplicidad.Cuota
open Multiplicidad.Paridad Multiplicidad.Saturacion
open scoped ENat Classical symmDiff

variable {V ι : Type} [DecidableEq V] {G : SimpleGraph V}

theorem balanced_intersection {P A B : Finset (Sym2 V)}
    (ha : ∀ x, hits (P ∆ A) x = hits P x)
    (hb : ∀ x, hits (P ∆ B) x = hits P x)
    (hd : ∀ x, hits (P ∆ (A ∆ B)) x = hits P x) : EvenEdges (A ∩ B) := by
  intro x
  have bal (C : Finset (Sym2 V)) (hc : ∀ y, hits (P ∆ C) y = hits P y) :
      2 * hits (P ∩ C) x = hits C x := by
    have id := hit_identity P C x
    rw [hc x] at id
    omega
  have eq : P ∩ (A ∆ B) = (P ∩ A) ∆ (P ∩ B) := by
    ext e
    simp only [Finset.mem_inter,Finset.mem_symmDiff]
    tauto
  have eq' : (P ∩ A) ∩ (P ∩ B) = P ∩ (A ∩ B) := by
    ext e
    simp only [Finset.mem_inter]
    tauto
  have d := bal _ hd
  rw [eq] at d
  have u := hit_identity (P ∩ A) (P ∩ B) x
  rw [eq'] at u
  have v := hit_identity A B x
  have a := bal _ ha
  have b := bal _ hb
  have even : hits (A ∩ B) x = 2 * hits (P ∩ (A ∩ B)) x := by omega
  rw [pulse_hits,even,two_mul,Nat.cast_add,ZModModule.add_self]

variable [Fintype V] [Fintype ι] {g : Nat}
variable (S : ι → Finset (Sym2 V))

theorem closed_cost (t : ι) (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) (same : Same S)
    (inj : Function.Injective S) (many : 8 ≤ Fintype.card ι)
    (gir : (g : ℕ∞) ≤ (variableGraph S).egirth) (cl : ClosedRows S t) :
    3*g ≤ Nat.card (variableGraph S).edgeSet := by
  let E := edges (variableGraph S)
  let D := Finset.univ.image (fun i => S t ∆ S i)
  have sizeD : D.card = Fintype.card ι := (count_changes S hs same inj t).2
  have balanced (i : ι) (x : V) : hits (S t ∆ (S t ∆ S i)) x = hits (S t) x := by
    rw [symmDiff_symmDiff_cancel_left,(same i t x).1]
  have good : Stable E D := by
    intro A hA
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨sa,ea⟩ := mem_evens.mp (changes S hs same t i)
    refine ⟨sa,ea,?_⟩
    intro B hB
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨k,hk⟩ := cl i j
    refine ⟨Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk.symm⟩,?_⟩
    apply balanced_intersection (balanced i) (balanced j)
    rw [hk]
    exact balanced k
  have long : Long E g := fun T sub even =>
    (girth_iff _ _).mp gir T (fun _ he => mem_edges.mp (sub he)) even
  rw [← size]
  by_contra neg
  have enough : 2^3 ≤ D.card := by omega
  exact neg (peel_closed good long (Nat.lt_of_not_ge neg) enough)

theorem rank_five (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) (same : Same S)
    (inj : Function.Injective S) (many : 16 ≤ Fintype.card ι)
    (rank : betti (variableGraph S) = 5)
    (gir : (g : ℕ∞) ≤ (variableGraph S).egirth) :
    3*g ≤ Nat.card (variableGraph S).edgeSet := by
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  rcases split_cost S t hs same inj many rank gir with closed|done
  · exact closed_cost S t hs same inj (by omega) gir closed
  · exact done

end Multiplicidad.FilasGrafo
