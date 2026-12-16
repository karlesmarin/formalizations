/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RangoSaturado

/-!
# Familias cerradas con intersecciones pares

Una familia de conjuntos pares cerrada por diferencia simétrica y
cuyas intersecciones de dos miembros sean pares puede reducirse al
descartar un miembro mínimo. Si todo conjunto par no vacío tiene al
menos g aristas y el ambiente tiene menos de 3g, un miembro mínimo
no se corta parcialmente con ningún otro. Se pierde como máximo un
bit por descarte. No se presupone que todo conjunto par sea miembro
de la familia.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Paso de saturación para las filas que no generan todo el espacio de ciclos del grafo variable.

## Main results

* `no_cut`: Un miembro mínimo que corta a otro está contenido en él.
* `halve_family`: La restricción al complemento del miembro mínimo conserva al menos la mitad.
* `peel_closed`: Con menos de 3g aristas, 2^n miembros exigen al menos ng aristas.
-/

@[expose] public section

namespace Multiplicidad.FilasGrafo

open Multiplicidad.Paridad Multiplicidad.Saturacion
open scoped symmDiff Classical

variable {V : Type} [DecidableEq V]
variable {E A B : Finset (Sym2 V)} {D : Finset (Finset (Sym2 V))} {g : Nat}

def Stable (E : Finset (Sym2 V)) (D : Finset (Finset (Sym2 V))) : Prop :=
  ∀ A ∈ D, A ⊆ E ∧ EvenEdges A ∧ ∀ B ∈ D, A ∆ B ∈ D ∧ EvenEdges (A ∩ B)

def Long (E : Finset (Sym2 V)) (g : Nat) : Prop :=
  ∀ A ⊆ E, EvenEdges A → A.Nonempty → g ≤ A.card

omit [DecidableEq V] in
theorem small_member (big : 2 ≤ D.card) :
    ∃ A ∈ D, A.Nonempty ∧ ∀ B ∈ D, B.Nonempty → A.card ≤ B.card := by
  let L := D.filter Finset.Nonempty
  have ne : L.Nonempty := by
    by_contra neg
    have zero (T : Finset (Sym2 V)) (h : T ∈ D) : T = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (fun ht => neg ⟨_,Finset.mem_filter.mpr ⟨h,ht⟩⟩)
    have one : D.card ≤ 1 :=
      Finset.card_le_one.mpr (fun x hx y hy => (zero x hx).trans (zero y hy).symm)
    omega
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image L Finset.card ne
  obtain ⟨ha,na⟩ := Finset.mem_filter.mp hA
  exact ⟨A,ha,na,fun B hB nB => hmin B (Finset.mem_filter.mpr ⟨hB,nB⟩)⟩

theorem cuts_even (ha : EvenEdges A) (both : EvenEdges (A ∩ B)) : EvenEdges (A \ B) := by
  have eq : A \ B = A ∆ (A ∩ B) := by
    ext e
    simp only [Finset.mem_sdiff,Finset.mem_inter,Finset.mem_symmDiff]
    tauto
  rw [eq]
  exact even_diff ha both

theorem no_cut (stable : Stable E D) (long : Long E g) (small : E.card < 3*g)
    (ha : A ∈ D) (hb : B ∈ D) (order : A.card ≤ B.card) (meet : (A ∩ B).Nonempty) :
    A ⊆ B := by
  by_contra bad
  obtain ⟨sa,ea,rest⟩ := stable _ ha
  obtain ⟨sb,eb,_⟩ := stable _ hb
  have inter := (rest _ hb).2
  have left := long (A \ B) (Finset.sdiff_subset.trans sa)
    (cuts_even ea inter) (Finset.sdiff_nonempty.mpr bad)
  have both := long (A ∩ B) (Finset.inter_subset_left.trans sa) inter meet
  have count := Finset.card_sdiff_add_card_inter A B
  have count' := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at count'
  rw [Finset.inter_comm] at inter
  have right := long (B \ A) (Finset.sdiff_subset.trans sb)
    (cuts_even eb inter) (Finset.card_pos.mp (by omega))
  have bound := Finset.card_le_card (Finset.union_subset sa sb)
  have total := Finset.card_union_add_card_inter A B
  omega

theorem subfamily (stable : Stable E D) (A : Finset (Sym2 V)) :
    Stable (E \ A) (D.filter (fun T => T ⊆ E \ A)) := by
  intro T hT
  obtain ⟨ht,st⟩ := Finset.mem_filter.mp hT
  obtain ⟨_,et,rest⟩ := stable _ ht
  refine ⟨st,et,?_⟩
  intro U hU
  obtain ⟨hu,su⟩ := Finset.mem_filter.mp hU
  obtain ⟨diff,both⟩ := rest _ hu
  exact ⟨Finset.mem_filter.mpr ⟨diff,
    Finset.symmDiff_subset_union.trans (Finset.union_subset st su)⟩,both⟩

theorem halve_family (stable : Stable E D) (long : Long E g) (small : E.card < 3*g)
    (ha : A ∈ D) (minA : ∀ B ∈ D, B.Nonempty → A.card ≤ B.card) :
    D.card ≤ 2 * (D.filter (fun T => T ⊆ E \ A)).card := by
  let f (T : Finset (Sym2 V)) := (decide (A ⊆ T),if A ⊆ T then T ∆ A else T)
  let target := (Finset.univ : Finset Bool) ×ˢ D.filter (fun T => T ⊆ E \ A)
  have into : Set.MapsTo f D target := by
    intro T ht
    obtain ⟨st,_,rest⟩ := stable _ ht
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
    change (if A ⊆ T then T ∆ A else T) ∈ D.filter (fun T => T ⊆ E \ A)
    split
    · next incl =>
      refine Finset.mem_filter.mpr ⟨(rest _ ha).1,?_⟩
      intro e he
      rcases Finset.mem_symmDiff.mp he with ⟨u,v⟩|⟨u,v⟩
      · exact Finset.mem_sdiff.mpr ⟨st u,v⟩
      · exact False.elim (v (incl u))
    · next dis =>
      refine Finset.mem_filter.mpr ⟨ht,?_⟩
      intro e he
      refine Finset.mem_sdiff.mpr ⟨st he,fun hit => ?_⟩
      exact dis (no_cut stable long small ha ht (minA T ht ⟨e,he⟩)
        ⟨e,Finset.mem_inter.mpr ⟨hit,he⟩⟩)
  have inj : Function.Injective f := by
    intro U T eq
    by_cases h : A ⊆ U <;> by_cases k : A ⊆ T <;> simp [f,h,k] at eq <;> exact eq
  have le := Finset.card_le_card_of_injOn f into inj.injOn
  simpa [target] using le

theorem peel_closed {n : Nat} (stable : Stable E D) (long : Long E g)
    (small : E.card < 3*g) (capacity : 2^n ≤ D.card) : n*g ≤ E.card := by
  induction n generalizing E D with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at capacity
    have pos : 0 < 2^n := Nat.pow_pos (by decide)
    obtain ⟨A,ha,ne,minA⟩ := small_member (D := D) (by omega)
    obtain ⟨sa,ea,_⟩ := stable _ ha
    have cap := halve_family stable long small ha minA
    have sub : E \ A ⊆ E := Finset.sdiff_subset
    have keep : Long (E \ A) g := fun T ht => long T (ht.trans sub)
    have down := ih (subfamily stable A) keep
      (lt_of_le_of_lt (Finset.card_le_card sub) small) (by omega)
    have bound := long A sa ea ne
    have le := Finset.card_le_card sa
    rw [Finset.card_sdiff_of_subset sa] at down
    rw [Nat.succ_mul]
    omega

end Multiplicidad.FilasGrafo
