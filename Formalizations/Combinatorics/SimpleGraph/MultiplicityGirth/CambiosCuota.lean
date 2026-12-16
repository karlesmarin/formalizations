/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.IncidenciaSignos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuotaVariable
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ProyeccionCinco

/-!
# Matriz de diferencias de una familia de cuota fija

Cada fila se compara con una fila de referencia mediante su diferencia
simétrica. La matriz binaria de estas diferencias conserva las filas
distintas sobre las aristas variables. La incidencia cuyos signos indican
las aristas de referencia anula las filas en cualquier característica
prima. Su rango es por tanto a lo sumo el primer número de Betti del
grafo variable. No se suponen conexidad ni planitud.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Justificación de las dos cotas de rango para las matrices de bits sobre ZMod 2 y ZMod 3.

## Main results

* `toggles_inj`: Inyectividad de la matriz de diferencias.
* `quota_matrix`: La incidencia con signos anula todas las filas.
* `toggles_rank`: Rango acotado por Betti en cualquier característica prima.
-/

@[expose] public section

namespace Multiplicidad.FilasGrafo

open SimpleGraph Matrix Multiplicidad.Betti Multiplicidad.Cuota Multiplicidad.BasesCinco
open scoped symmDiff Classical
noncomputable section

variable {V ι : Type} [DecidableEq V] {G : SimpleGraph V}
variable (S : ι → Finset (Sym2 V)) (t : ι)

def toggles (i : ι) (e : (variableGraph S).edgeSet) : Nat :=
  if e.val ∈ S t ∆ S i then 1 else 0

theorem toggles_bit (i : ι) (e : (variableGraph S).edgeSet) : toggles S t i e < 2 := by
  unfold toggles
  split <;> decide

theorem toggles_flag (i : ι) (e : (variableGraph S).edgeSet) :
    over (toggles S t) 2 i e = flag (S t ∆ S i) e.val := by
  by_cases h : e.val ∈ S t ∆ S i <;> simp [over,toggles,flag,h]

theorem toggles_inj (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) (inj : Function.Injective S) :
    Function.Injective (over (toggles S t) 2).row := by
  intro i j h
  apply inj
  ext e
  by_cases he : e ∈ (variableGraph S).edgeSet
  · have eq : over (toggles S t) 2 i ⟨e,he⟩ = over (toggles S t) 2 j ⟨e,he⟩ :=
      congrFun h ⟨e,he⟩
    rw [toggles_flag,toggles_flag,flag_eq] at eq
    simp only [Finset.mem_symmDiff] at eq
    tauto
  · exact flag_eq.mp (fixed_off S hs he i j)

variable (k : Nat)

def seen (A : Finset (Sym2 V)) (x : V) (e : Sym2 V) : ZMod k :=
  if e ∈ A ∧ x ∈ e then 1 else 0

variable [Fintype V]

theorem seen_sum (A : Finset (Sym2 V)) (x : V) :
    (∑ e : Sym2 V, seen k A x e) = (hits A x : ZMod k) := by
  have eq : Finset.univ.filter (fun e => e ∈ A ∧ x ∈ e) = Cuota.star A x := by
    ext e
    simp [Cuota.star]
  simp only [seen,← Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one,hits]

variable [Fintype ι] [Fintype (variableGraph S).edgeSet] [Fact k.Prime]

omit [Fintype ι] in
theorem quota_matrix (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) (same : Same S) :
    weighted (ZMod k) (variableGraph S) (S t) * (over (toggles S t) k)ᵀ = 0 := by
  ext x i
  let d (e : Sym2 V) := seen k (S i) x.val e - seen k (S t) x.val e
  have off (e : Sym2 V)
      (ne : e ∉ Set.range (Subtype.val : (variableGraph S).edgeSet → Sym2 V)) : d e = 0 := by
    have h : e ∉ (variableGraph S).edgeSet := fun he => ne ⟨⟨e,he⟩,rfl⟩
    simp only [d,seen,flag_eq.mp (fixed_off S hs h i t),sub_self]
  have entry (e : (variableGraph S).edgeSet) :
      weighted (ZMod k) (variableGraph S) (S t) x e * over (toggles S t) k i e = d e.val := by
    by_cases h : e.val ∈ S t <;> by_cases g : e.val ∈ S i <;> by_cases v : x.val ∈ e.val <;>
      simp [weighted,sign,over,toggles,Finset.mem_symmDiff,d,seen,h,g,v]
  change (∑ e : (variableGraph S).edgeSet,
    weighted (ZMod k) (variableGraph S) (S t) x e * over (toggles S t) k i e) = 0
  rw [Fintype.sum_of_injective Subtype.val Subtype.val_injective _ d off entry]
  simp only [d,Finset.sum_sub_distrib,seen_sum,(same i t x.val).1,sub_self]

theorem toggles_rank (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) (same : Same S) :
    (over (toggles S t) k).rank ≤ betti (variableGraph S) := by
  let H := variableGraph S
  let _ : Fintype H.support := Fintype.ofFinite _
  let _ : Fintype (H.induce H.support).ConnectedComponent := Fintype.ofFinite _
  exact row_rank (ZMod k) H (S t) _ (quota_matrix S t k hs same)

end

end Multiplicidad.FilasGrafo
