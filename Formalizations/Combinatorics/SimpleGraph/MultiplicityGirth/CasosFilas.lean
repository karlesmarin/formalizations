/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CambiosCuota
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LongitudFilas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SeisFilas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.FilasCerradas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParSaturado

/-!
# Las diferencias se cierran por suma o ya se alcanza el coste

Una familia de al menos dieciséis selecciones distintas de cuotas
iguales con grafo variable de rango cinco y cintura al menos g tiene
al menos 3g aristas variables, salvo posiblemente cuando las diferencias
respecto de una fila fija están cerradas por suma. Se tratan todas
las opciones de rango de la matriz de diferencias, sin asumir que
generen todo el espacio de ciclos ni que tengan dimensión cinco.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Aplicación de la cobertura a la incidencia del grafo variable. El caso cerrado se resuelve por separado.

## Main results

* `closed_of_add`: El cierre de filas binarias implica el cierre por diferencia simétrica en los conjuntos.
* `split_cost`: Reducción de la desigualdad de coste al caso de diferencias cerradas.
-/

@[expose] public section

namespace Multiplicidad.FilasGrafo

open SimpleGraph Matrix Multiplicidad.Betti Multiplicidad.Cuota
open Multiplicidad.BasesCinco Multiplicidad.Saturacion
open scoped ENat Classical symmDiff

variable {V ι : Type} [DecidableEq V] {G : SimpleGraph V}

theorem difference_flag (A B : Finset (Sym2 V)) (e : Sym2 V) :
    flag (A ∆ B) e = flag A e + flag B e := by
  by_cases a : e ∈ A <;> by_cases b : e ∈ B <;>
    simp [flag,Finset.mem_symmDiff,a,b,ZModModule.add_self]

variable (S : ι → Finset (Sym2 V)) (t : ι)

def ClosedRows : Prop :=
  ∀ i j, ∃ k, (S t ∆ S i) ∆ (S t ∆ S j) = S t ∆ S k

theorem closed_of_add (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet)
    (close : ∀ i j, ∃ k, (over (toggles S t) 2).row k =
      (over (toggles S t) 2).row i + (over (toggles S t) 2).row j) :
    ClosedRows S t := by
  intro i j
  obtain ⟨k,hk⟩ := close i j
  refine ⟨k,?_⟩
  ext e
  by_cases he : e ∈ (variableGraph S).edgeSet
  · have eq : over (toggles S t) 2 k ⟨e,he⟩ =
        over (toggles S t) 2 i ⟨e,he⟩ + over (toggles S t) 2 j ⟨e,he⟩ :=
      congrFun hk ⟨e,he⟩
    rw [toggles_flag,toggles_flag,toggles_flag] at eq
    exact flag_eq.mp ((difference_flag _ _ _).trans eq.symm)
  · have off (l : ι) : e ∈ S l ↔ e ∈ S t := flag_eq.mp (fixed_off S hs he l t)
    simp only [Finset.mem_symmDiff,off i,off j,off k]
    tauto

variable [Fintype V] [Fintype ι] {g : Nat}

theorem split_cost (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) (same : Same S)
    (inj : Function.Injective S) (many : 16 ≤ Fintype.card ι)
    (rank : betti (variableGraph S) = 5)
    (gir : (g : ℕ∞) ≤ (variableGraph S).egirth) :
    ClosedRows S t ∨ 3*g ≤ Nat.card (variableGraph S).edgeSet := by
  let _ : Fintype (variableGraph S).edgeSet := Fintype.ofFinite _
  have low := toggles_rank S t 2 hs same
  have high := toggles_rank S t 3 hs same
  rw [rank] at low high
  have single := toggles_inj S t hs inj
  by_cases small : (over (toggles S t) 2).rank ≤ 4
  · exact Or.inl (closed_of_add S t hs (closed_rows _ small many single))
  obtain ⟨v,ne,cover⟩ := six_rows _ (toggles_bit S t) (by omega) high many single
  exact Or.inr (six_bound gir _ (quota_matrix S t 2 hs same) v ne cover)

end Multiplicidad.FilasGrafo
