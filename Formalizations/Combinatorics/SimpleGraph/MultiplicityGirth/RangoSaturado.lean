/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParSaturado
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod

/-!
# La igualdad en la cota de Betti exige al menos bg aristas variables

Si la familia de selecciones tiene cuota entera fija, alcanza 2^b
conjuntos de aristas distintos y su grafo variable tiene cintura al menos g,
entonces éste tiene al menos b g aristas. Al retirar un conjunto par
mínimo no vacío se pierde como máximo un bit de elección y se retiran
al menos g aristas. Para dieciséis caminos de rango cuatro se obtiene
m≥4g, lo que resuelve ese caso de la cota inferior del Teorema 9.
No se trata en este módulo la obstrucción de rango cinco.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Prueba por conjuntos mínimos en lugar de extraer una theta de dos ciclos que se cortan.

## Main results

* `discard_atom`: Al retirar un átomo par se pierde como máximo un bit.
* `saturated_size`: La saturación con cuota constante implica la cota b g.
* `rank_four`: Aplicación al rango cuatro para al menos dieciséis caminos distintos.
-/

@[expose] public section

namespace Multiplicidad.Saturacion

open SimpleGraph Multiplicidad.Betti Multiplicidad.Cuota Multiplicidad.Paridad
open scoped symmDiff ENat Classical
noncomputable section

variable {V ι : Type} [DecidableEq V] {G : SimpleGraph V}
variable {E P A : Finset (Sym2 V)}

def Atom (E A : Finset (Sym2 V)) : Prop :=
  A ∈ evens E ∧ A.Nonempty ∧ ∀ T ∈ evens E, T.Nonempty → A.card ≤ T.card

theorem get_atom (two : 2 ≤ (evens E).card) : ∃ A, Atom E A := by
  let s := (evens E).filter Finset.Nonempty
  have ne : s.Nonempty := by
    by_contra neg
    have zero (T : Finset (Sym2 V)) (h : T ∈ evens E) : T = ∅ := by
      exact Finset.not_nonempty_iff_eq_empty.mp (fun htt =>
        neg ⟨_,Finset.mem_filter.mpr ⟨h,htt⟩⟩)
    have one : (evens E).card ≤ 1 :=
      Finset.card_le_one.mpr (fun x hx y hy => (zero x hx).trans (zero y hy).symm)
    omega
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image s Finset.card ne
  obtain ⟨ha,na⟩ := Finset.mem_filter.mp hA
  exact ⟨A,ha,na,fun T hT nT => hmin T (Finset.mem_filter.mpr ⟨hT,nT⟩)⟩

theorem atom_entire (all : AllToggles E P) (atom : Atom E A)
    {T : Finset (Sym2 V)} (ht : T ∈ evens E) (x : Sym2 V) (hx : x ∈ T) (ha : x ∈ A) :
    A ⊆ T := by
  obtain ⟨sa,ea⟩ := mem_evens.mp atom.1
  obtain ⟨st,et⟩ := mem_evens.mp ht
  have ev := even_overlap all sa st ea et
  have mem := mem_evens.mpr ⟨Finset.inter_subset_left.trans sa,ev⟩
  have le := atom.2.2 _ mem ⟨x,Finset.mem_inter.mpr ⟨ha,hx⟩⟩
  have eq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left le
  exact eq ▸ Finset.inter_subset_right

theorem discard_atom (all : AllToggles E P) (atom : Atom E A) :
    (evens E).card ≤ 2 * (evens (E \ A)).card := by
  let f (T : Finset (Sym2 V)) := (decide (A ⊆ T), if A ⊆ T then T ∆ A else T)
  let target := (Finset.univ : Finset Bool) ×ˢ evens (E \ A)
  have into : Set.MapsTo f (evens E) target := by
    intro T ht
    obtain ⟨sub,ev⟩ := mem_evens.mp ht
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
    change (if A ⊆ T then T ∆ A else T) ∈ evens (E \ A)
    split
    · next incl =>
      apply mem_evens.mpr
      refine ⟨?_,even_diff ev (mem_evens.mp atom.1).2⟩
      intro e he
      rcases Finset.mem_symmDiff.mp he with ⟨u,v⟩|⟨u,v⟩
      · exact Finset.mem_sdiff.mpr ⟨sub u,v⟩
      · exact False.elim (v (incl u))
    · next no =>
      exact mem_evens.mpr ⟨fun e he =>
        Finset.mem_sdiff.mpr ⟨sub he,fun ha => no (atom_entire all atom ht e he ha)⟩,ev⟩
  have inj : Function.Injective f := by
    intro U T eq
    by_cases h : A ⊆ U <;> by_cases k : A ⊆ T <;> simp [f,h,k] at eq <;> exact eq
  have le := Finset.card_le_card_of_injOn f into inj.injOn
  simpa [target] using le

theorem peel_bound {g b : Nat} (all : AllToggles E P)
    (long : ∀ T ∈ evens E, T.Nonempty → g ≤ T.card)
    (capacity : 2^b ≤ (evens E).card) : b*g ≤ E.card := by
  induction b generalizing E with
  | zero => simp
  | succ b ih =>
    rw [pow_succ] at capacity
    have pos : 0 < 2^b := by positivity
    obtain ⟨A,atom⟩ := get_atom (E := E) (by omega)
    have enough := discard_atom all atom
    have sa := (mem_evens.mp atom.1).1
    have sub : E \ A ⊆ E := Finset.sdiff_subset
    have all' : AllToggles (E \ A) P := fun T ht => all T (ht.trans sub)
    have long' : ∀ T ∈ evens (E \ A), T.Nonempty → g ≤ T.card := by
      intro T h
      obtain ⟨inside,ev⟩ := mem_evens.mp h
      exact long T (mem_evens.mpr ⟨inside.trans sub,ev⟩)
    have small := ih all' long' (by omega)
    rw [Finset.card_sdiff_of_subset sa] at small
    have large := long A atom.1 atom.2.1
    have le := Finset.card_le_card sa
    rw [Nat.succ_mul]
    omega

variable [Fintype V] [Fintype ι]

theorem saturated_size {g : Nat} (S : ι → Finset (Sym2 V))
    (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet)
    (same : Same S) (inj : Function.Injective S)
    (full : 2 ^ betti (variableGraph S) ≤ Fintype.card ι)
    (hg : (g : ℕ∞) ≤ (variableGraph S).egirth) :
    betti (variableGraph S) * g ≤ Nat.card (variableGraph S).edgeSet := by
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by positivity : 0 < 2 ^ betti (variableGraph S)) full)
  have size' := (count_changes S hs same inj t).2
  rw [saturated S hs same inj full t] at size'
  rw [← size]
  apply peel_bound (preserves S hs same inj full t) _ (full.trans size'.ge)
  intro T ht
  obtain ⟨sub,ev⟩ := mem_evens.mp ht
  exact (girth_iff _ _).mp hg T (fun _ he => mem_edges.mp (sub he)) ev

theorem rank_four {g : Nat} {u v : V} (p : ι → G.Walk u v)
    (hp : ∀ i, (p i).IsHamiltonian)
    (inj : Function.Injective (fun i => (p i).edges.toFinset))
    (many : 16 ≤ Fintype.card ι)
    (rank : betti (variableGraph (fun i => (p i).edges.toFinset)) = 4)
    (hg : (g : ℕ∞) ≤ G.egirth) :
    4*g ≤ Nat.card (variableGraph (fun i => (p i).edges.toFinset)).edgeSet := by
  let S := fun i => (p i).edges.toFinset
  have hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet :=
    fun i _ h => (p i).edges_subset_edgeSet (List.mem_toFinset.mp h)
  have sub : variableGraph S ≤ G := by
    intro x y he
    obtain ⟨i,_,hit,_⟩ := he.1
    exact hs i _ hit
  change betti (variableGraph S) = 4 at rank
  have full : 2 ^ betti (variableGraph S) ≤ Fintype.card ι := by
    rw [rank]
    exact many
  have result := saturated_size S hs (path_rule p hp) inj full (hg.trans (egirth_anti sub))
  rw [rank] at result
  exact result

end

end Multiplicidad.Saturacion
