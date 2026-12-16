/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CentrosSoporte

/-!
# Recuento de aristas por lecturas binarias

Se asigna un conjunto P a cada vértice del soporte y un conjunto R
a cada índice auxiliar. Si para cada arista e existen x,y e i tales que
P(x) ∆ {e} ∆ P(y) = R(i), entonces las lecturas binarias sobre P y R
determinan cualquier etiquetado binario de las aristas. Se obtiene
m ≤ v + |I| sin suponer independencia de las lecturas ni excluir aristas
ambientales de los conjuntos auxiliares.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Paso de dimensión sobre portadores explícitos para el control del rango variable.

## Main results

* `sum_diff`: Aditividad de la lectura en la diferencia simétrica.
* `read_bound`: Cota para el número de aristas mediante una inyección de etiquetados.
-/

@[expose] public section

namespace Multiplicidad.Dispersion

open SimpleGraph
open scoped symmDiff Classical
noncomputable section

variable {V I : Type} [DecidableEq V] {H : SimpleGraph V}

theorem sum_diff (f : Sym2 V → ZMod 2) (A B : Finset (Sym2 V)) :
    (∑ e ∈ A ∆ B, f e) = (∑ e ∈ A, f e) + ∑ e ∈ B, f e := by
  have eq : A ∆ B = (A ∪ B) \ (A ∩ B) := by
    ext e
    simp only [Finset.mem_symmDiff,Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
    tauto
  have sub : A ∩ B ⊆ A ∪ B := Finset.inter_subset_left.trans Finset.subset_union_left
  rw [eq,Finset.sum_sdiff_eq_sub sub,sub_eq_add_neg,ZModModule.neg_eq_self,Finset.sum_union_inter]

def readSet (f : H.edgeSet → ZMod 2) (T : Finset (Sym2 V)) : ZMod 2 :=
  ∑ e ∈ T, if h : e ∈ H.edgeSet then f ⟨e,h⟩ else 0

theorem read_recover (f : H.edgeSet → ZMod 2) (x y : Finset (Sym2 V)) (e : H.edgeSet) :
    readSet f ((x ∆ {e.val}) ∆ y) = readSet f x + f e + readSet f y := by
  unfold readSet
  rw [sum_diff,sum_diff,Finset.sum_singleton,dite_eq_left e.property]

theorem read_bound [Fintype V] [Fintype I] (P : H.support → Finset (Sym2 V))
    (R : I → Finset (Sym2 V))
    (generate : ∀ e : H.edgeSet, ∃ x y i, (P x ∆ {e.val}) ∆ P y = R i) :
    Nat.card H.edgeSet ≤ Nat.card H.support + Fintype.card I := by
  let code (f : H.edgeSet → ZMod 2) :=
    ((fun x => readSet f (P x)),(fun i => readSet f (R i)))
  have inj : Function.Injective code := by
    intro f h same
    funext e
    obtain ⟨x,y,i,eq⟩ := generate e
    have vx : readSet f (P x) = readSet h (P x) := congrFun (congrArg Prod.fst same) x
    have vy : readSet f (P y) = readSet h (P y) := congrFun (congrArg Prod.fst same) y
    have c : readSet f (R i) = readSet h (R i) := congrFun (congrArg Prod.snd same) i
    rw [← eq,read_recover,read_recover,vx,vy] at c
    exact add_left_cancel (add_right_cancel c)
  have size := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_prod,Fintype.card_fun,ZMod.card,← pow_add] at size
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp size

end

end Multiplicidad.Dispersion
