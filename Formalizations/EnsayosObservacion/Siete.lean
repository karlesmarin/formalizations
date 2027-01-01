/-
Copyright (c) 2027 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.Reconstruccion
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Four of the seven planes in dimension three

With three buttons there are seven one-bit readings, indexed by the points of the Fano plane, and
seven two-bit objects, one for each line. Among the `35` choices of four lines, the `7` that miss a
point admit `16` natural rules each. The other `28` admit exactly the `8` translations.

## Main results

* `lines_complete`: the seven lines include every triple in which one label is the sum of the others.
* `four_of_seven`: the count of natural rules for each of the `35` choices.
* `missed_not_reconstructs`: the choices that miss a point have a rule that is no translation.
-/

@[expose] public section

namespace Siete

open Finset Reconstruccion

def bit (p : Fin 7) (i : Fin 3) : Bool := (p.val + 1).testBit i.val

theorem some_bit : ∀ p : Fin 7, ∃ i, bit p i = true := by decide +kernel

theorem bits_determine : ∀ p q : Fin 7, (∀ i, bit p i = bit q i) → p = q := by decide +kernel

/-- The label of the point `p + 1`: the buttons that occur in its binary expansion. -/
def lab (p : Fin 7) : L (Fin 3) :=
  ⟨univ.filter (fun i : Fin 3 => bit p i = true), by
    obtain ⟨i, hi⟩ := some_bit p
    exact ne_empty_of_mem (mem_filter.mpr ⟨mem_univ i, hi⟩)⟩

theorem lab_bijective : Function.Bijective lab := by
  refine (Fintype.bijective_iff_injective_and_card lab).mpr ⟨fun p q h => ?_, ?_⟩
  · refine bits_determine p q fun i => Bool.eq_iff_iff.mpr ?_
    have e := Finset.ext_iff.mp (congrArg Subtype.val h) i
    simpa only [lab, mem_filter, mem_univ, true_and] using e
  · have h : Fintype.card (Fin 7) = 2 ^ Fintype.card (Fin 3) - 1 := by
      simp only [Fintype.card_fin]; rfl
    refine h.trans ?_
    convert (labels_card (I := Fin 3)).symm

noncomputable def labEquiv : Fin 7 ≃ L (Fin 3) := Equiv.ofBijective lab lab_bijective

/-- The seven lines, with points numbered from `0` (point `p` stands for the number `p + 1`). -/
def line : Fin 7 → Fin 7 × Fin 7 × Fin 7
  | 0 => (0,1,2)
  | 1 => (0,3,4)
  | 2 => (0,5,6)
  | 3 => (1,3,5)
  | 4 => (1,4,6)
  | 5 => (2,3,6)
  | 6 => (2,4,5)

def triple (x y z : B) : V (Fin 3)
  | 0 => x
  | 1 => y
  | 2 => z

def onLine (l x : Fin 7) : Prop := x = (line l).1 ∨ x = (line l).2.1 ∨ x = (line l).2.2

instance (l x : Fin 7) : Decidable (onLine l x) := by
  unfold onLine; infer_instance

theorem lines_distinct : ∀ l m : Fin 7, (∀ x, onLine l x ↔ onLine m x) → l = m := by
  decide +kernel

/-- Every triple in which one label is the sum of the other two is one of the seven lines. -/
theorem lines_complete : ∀ p q r : Fin 7, p ≠ q → r.val + 1 = (p.val + 1) ^^^ (q.val + 1) →
    ∃ l, ∀ x, onLine l x ↔ x = p ∨ x = q ∨ x = r := by
  decide +kernel

theorem ev_lab (p : Fin 7) (v : V (Fin 3)) :
    ev (lab p) v = (if bit p 0 = true then v 0 else 0) + (if bit p 1 = true then v 1 else 0) +
      (if bit p 2 = true then v 2 else 0) := by
  simp only [ev, lab, sum_filter, Fin.sum_univ_three]

theorem third_bits : ∀ (l : Fin 7) (x y z : B),
    (if bit (line l).2.2 0 = true then x else 0) + (if bit (line l).2.2 1 = true then y else 0) +
        (if bit (line l).2.2 2 = true then z else 0) =
      ((if bit (line l).1 0 = true then x else 0) + (if bit (line l).1 1 = true then y else 0) +
        (if bit (line l).1 2 = true then z else 0)) +
      ((if bit (line l).2.1 0 = true then x else 0) + (if bit (line l).2.1 1 = true then y else 0) +
        (if bit (line l).2.1 2 = true then z else 0)) := by
  decide +kernel

theorem onto_bits : ∀ (l : Fin 7) (s t : B), ∃ x y z : B,
    (if bit (line l).1 0 = true then x else 0) + (if bit (line l).1 1 = true then y else 0) +
        (if bit (line l).1 2 = true then z else 0) = s ∧
    (if bit (line l).2.1 0 = true then x else 0) + (if bit (line l).2.1 1 = true then y else 0) +
        (if bit (line l).2.1 2 = true then z else 0) = t := by
  decide +kernel

theorem third_ok (l : Fin 7) (v : V (Fin 3)) :
    ev (lab (line l).2.2) v = ev (lab (line l).1) v + ev (lab (line l).2.1) v := by
  simp only [ev_lab]
  exact third_bits l (v 0) (v 1) (v 2)

theorem onto_ok (l : Fin 7) (s t : B) :
    ∃ v : V (Fin 3), ev (lab (line l).1) v = s ∧ ev (lab (line l).2.1) v = t := by
  obtain ⟨x, y, z, h⟩ := onto_bits l s t
  refine ⟨triple x y z, ?_⟩
  simpa only [ev_lab, triple] using h

def plane (l : Fin 7) : Plane (Fin 3) where
  a := lab (line l).1
  b := lab (line l).2.1
  c := lab (line l).2.2
  third := third_ok l
  onto := onto_ok l

/-- The design given by a set of lines. -/
def design (S : Finset (Fin 7)) : S → Plane (Fin 3) := fun l => plane l.val

def designs : Finset (Finset (Fin 7)) := univ.powersetCard 4

/-- The chosen lines avoid the point `p`. -/
def Omits (S : Finset (Fin 7)) (p : Fin 7) : Prop := ∀ l ∈ S, ¬ onLine l p

def Misses (S : Finset (Fin 7)) : Prop := ∃ p, Omits S p

instance (S : Finset (Fin 7)) (p : Fin 7) : Decidable (Omits S p) := by
  unfold Omits; infer_instance

instance (S : Finset (Fin 7)) : Decidable (Misses S) := by
  unfold Misses; infer_instance

/-- The parity equations of a design, written on the seven points. -/
def Ok (S : Finset (Fin 7)) (t : Fin 7 → B) : Prop :=
  ∀ l ∈ S, t (line l).2.2 = t (line l).1 + t (line l).2.1

instance (S : Finset (Fin 7)) : DecidablePred (Ok S) := fun t => by
  unfold Ok; infer_instance

theorem parity_iff (S : Finset (Fin 7)) (c : L (Fin 3) → B) :
    Parity (design S) c ↔ Ok S (fun p => c (lab p)) :=
  ⟨fun h l hl => h ⟨l, hl⟩, fun h d => h d.val d.property⟩

noncomputable def rulesEquiv (S : Finset (Fin 7)) :
    {F : Rule (Fin 3) S // Natural (design S) F} ≃ {t : Fin 7 → B // Ok S t} :=
  (naturalEquiv (design S)).trans <|
    Equiv.subtypeEquiv (Equiv.arrowCongr labEquiv.symm (Equiv.refl B)) (fun c => parity_iff S c)

theorem rules_card (S : Finset (Fin 7)) :
    Nat.card {F : Rule (Fin 3) S // Natural (design S) F} = (univ.filter (Ok S)).card := by
  rw [Nat.card_congr (rulesEquiv S), Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem designs_card : designs.card = 35 := by decide +kernel

theorem missed_card : (designs.filter Misses).card = 7 := by decide +kernel

theorem one_design_per_point :
    ∀ p : Fin 7, (designs.filter (fun S => Omits S p)).card = 1 := by decide +kernel

theorem tables : ∀ S ∈ designs,
    (univ.filter (Ok S)).card = if Misses S then 16 else 8 := by decide +kernel

theorem translations_card : Fintype.card (V (Fin 3)) = 8 := by decide +kernel

/-- When the count is eight, the natural rules are exactly the translations. -/
theorem translations_of_eight (S : Finset (Fin 7))
    (h : Nat.card {F : Rule (Fin 3) S // Natural (design S) F} = 8) :
    (∀ F, Natural (design S) F ↔ ∃ v, action (design S) v = F) ∧ Reconstructs (design S) := by
  let f : V (Fin 3) → {F : Rule (Fin 3) S // Natural (design S) F} :=
    fun v => ⟨action (design S) v, action_natural (design S) v⟩
  have inj : Function.Injective f := fun u v e =>
    action_injective (design S) (congrArg Subtype.val e)
  have : Finite {F : Rule (Fin 3) S // Natural (design S) F} :=
    Finite.of_equiv _ (rulesEquiv S).symm
  have bij : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).mpr
      ⟨inj, by rw [h, Nat.card_eq_fintype_card, translations_card]⟩
  have all : ∀ F, Natural (design S) F → ∃ v, action (design S) v = F := fun F hF => by
    obtain ⟨v, hv⟩ := bij.2 ⟨F, hF⟩
    exact ⟨v, congrArg Subtype.val hv⟩
  refine ⟨fun F => ⟨all F, ?_⟩, fun F hF => ?_⟩
  · rintro ⟨v, rfl⟩
    exact action_natural (design S) v
  · obtain ⟨v, hv⟩ := all F hF
    exact ⟨v, hv, fun w hw => action_injective (design S) (hw.trans hv.symm)⟩

/-- Of the `35` choices of four lines, the `7` that miss a point each admit `16` natural rules.
The other `28` admit exactly the `8` translations. -/
theorem four_of_seven :
    designs.card = 35 ∧ (designs.filter Misses).card = 7 ∧
    (designs.filter (fun S => ¬ Misses S)).card = 28 ∧
    (∀ p : Fin 7, (designs.filter (fun S => Omits S p)).card = 1) ∧
    (∀ S ∈ designs, Misses S → Nat.card {F : Rule (Fin 3) S // Natural (design S) F} = 16) ∧
    (∀ S ∈ designs, ¬ Misses S →
      Nat.card {F : Rule (Fin 3) S // Natural (design S) F} = 8 ∧
      (∀ F, Natural (design S) F ↔ ∃ v, action (design S) v = F) ∧
      Reconstructs (design S)) := by
  refine ⟨designs_card, missed_card, by decide +kernel, one_design_per_point, ?_, ?_⟩
  · intro S hS hm
    rw [rules_card, tables S hS, ite_eq_left hm]
  · intro S hS hm
    have h : Nat.card {F : Rule (Fin 3) S // Natural (design S) F} = 8 := by
      rw [rules_card, tables S hS, ite_eq_right hm]
    exact ⟨h, translations_of_eight S h⟩

/-- Negative control: a choice that misses a point does not reconstruct the translations. -/
theorem missed_not_reconstructs (S : Finset (Fin 7)) (hS : S ∈ designs) (hm : Misses S) :
    ¬ Reconstructs (design S) := by
  intro r
  have h16 : Nat.card {F : Rule (Fin 3) S // Natural (design S) F} = 16 := by
    rw [rules_card, tables S hS, ite_eq_left hm]
  let g : V (Fin 3) → {F : Rule (Fin 3) S // Natural (design S) F} :=
    fun v => ⟨action (design S) v, action_natural (design S) v⟩
  have sur : Function.Surjective g := fun F => by
    obtain ⟨v, hv, _⟩ := r F.val F.property
    exact ⟨v, Subtype.ext hv⟩
  have le := Nat.card_le_card_of_surjective g sur
  rw [h16, Nat.card_eq_fintype_card, translations_card] at le
  omega

end Siete
