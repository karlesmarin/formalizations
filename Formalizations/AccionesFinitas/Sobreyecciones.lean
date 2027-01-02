/-
Copyright (c) 2027 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.CuatroYTres
public import Mathlib.GroupTheory.PGroup

/-!
# Surjective arrows only: sizes and number of arrows

Idea: three readings of three copies never agree at a point, so a sum of three active inputs can be given
readings that no point has. A single arrow cannot do this, because one can choose preimages along it.

Scope: binary panel as in `Aridades`, with at least two switches. Naturality on the panel is given. On top of
it one imposes a set of arrows involving the added objects, all of them equivariant and surjective. The family
*recovers* terms under that set if every compatible pair of answers chooses one input and translates it, in
every finite arity. The number of elements of the set is the price paid in arrows.

Open: whether two arrows suffice for some family of objects of at most four points.

## Main results

* `six_points`: with all surjective arrows imposed, the total size of the added objects is at least
  six.
* `four_needed`, `seven_needed`: at least one added object has four states, and under that size cap
  the total is at least seven.
* `two_arrows`: three copies of a one-bit action recover the terms with two arrows (a rotation of
  the copies and one reading), so six points suffice.
* `one_arrow_never`: no family recovers the terms with a single surjective arrow.
* `self_arrows_never`: arrows between added objects alone never suffice.
* `one_charged_arrow`: if all self-arrows of the three copies are free, one reading is enough.
* `four_three`: four and three states recover the terms using surjective arrows only.
-/

@[expose] public section

namespace Sobreyecciones

open Aridades CuatroEstados CuatroYTres Finset Function

variable {I J K : Type} {C : SetOf I} {D : K → Device I}

/-- An arrow imposed on top of the panel: from an added object to a panel object, from a panel
object to an added object, or between added objects. -/
inductive Flecha (C : SetOf I) (D : K → Device I) : Type 1
  | out (i : K) (T : Obj I) (t : C T) (h : (D i).X → T.X)
  | into (T : Obj I) (t : C T) (i : K) (h : T.X → (D i).X)
  | across (i k : K) (h : (D i).X → (D k).X)

/-- The arrow preserves the switches and is surjective. -/
def Valid : Flecha C D → Prop
  | .out i T _ h => Respects (D i).run (step T) h ∧ Surjective h
  | .into T _ i h => Respects (step T) (D i).run h ∧ Surjective h
  | .across i k h => Respects (D i).run (D k).run h ∧ Surjective h

/-- Naturality of the answers along one imposed arrow. -/
def Holds (F : Family C J) (G : Answers D J) : Flecha C D → Prop
  | .out i T t h => Comm (G i) (F T t) h
  | .into T t i h => Comm (F T t) (G i) h
  | .across i k h => Comm (G i) (G k) h

def all (C : SetOf I) (D : K → Device I) : Set (Flecha C D) := {f | Valid f}

def Recovers (S : Set (Flecha C D)) : Prop :=
  ∀ (J : Type) [Fintype J] (F : Family C J) (G : Answers D J),
    Natural C F → (∀ f ∈ S, Holds F G f) → Selects D F G

theorem mono {S T : Set (Flecha C D)} (h : S ⊆ T) (ok : Recovers S) : Recovers T :=
  fun J _ F G nat hold => ok J F G nat fun f m => hold f (h m)

/-- A set of arrows compatible with the ternary sum on the panel does not recover the terms. -/
theorem escape [Nontrivial I] (P : Panel C) {S : Set (Flecha C D)} (G : Answers D (Fin 3))
    (hold : ∀ f ∈ S, Holds (triple C 0) G f) : ¬ Recovers S := by
  intro ok
  obtain ⟨j, w, p, _⟩ := ok (Fin 3) (triple C 0) G (three P 0).1 hold
  exact (three P 0).2 ⟨j, w, fun T t x => (p T t x).trans (add_comm _ _)⟩

/-! ### Sizes -/

theorem together_holds {F : Family C J} {G : Answers D J} (e : Together D F G) (f : Flecha C D)
    (v : Valid f) : Holds F G f := by
  cases f with
  | out i T t h => exact (e.each i).out T t h v.1
  | into T t i h => exact (e.each i).into T t h v.1
  | across i k h => exact e.across i k h v.1

theorem transitive_of {T : Obj I} (tr : Surjective T.e) {Y : Type} {n : V I → Y → Y} {h : T.X → Y}
    (hg : Respects (step T) n h) (surj : Surjective h) : Transitive n := by
  intro x y
  obtain ⟨x', rfl⟩ := surj x
  obtain ⟨y', rfl⟩ := surj y
  exact link_map hg (step_trans T tr x' y')

/-- An added object which is empty or has a fixed point is not linked to the panel by any
surjection. -/
theorem isolated_compatible (P : Panel C)
    (h : ∀ i, IsEmpty (D i).X ∨ ∃ x, Fixed (D i).run x) (f : Flecha C D) (v : Valid f) :
    Holds (triple C 0) (fun _ x => x 0) f := by
  cases f with
  | out i T t g =>
    rcases h i with e | ⟨x, fx⟩
    · exact fun y => (e.false (y 0)).elim
    · have : Subsingleton T.X := trans_small (step_trans T (P.trans _ t)) (fixed_map v.1 fx)
      exact fun y => Subsingleton.elim _ _
  | into T t i g =>
    rcases h i with e | ⟨x, fx⟩
    · exact fun y => (e.false (g (y 0))).elim
    · have : Subsingleton (D i).X := trans_small (transitive_of (P.trans _ t) v.1 v.2) fx
      exact fun y => Subsingleton.elim _ _
  | across i k g => exact fun _ => rfl

/-- A binary action on five points has a fixed point. -/
theorem fixed_of_five (d : Device I) (h : count d = 5) : ∃ x, Fixed d.run x := by
  let act : MulAction (Multiplicative (V I)) d.X :=
    { smul := fun g x => d.run g.toAdd x
      one_smul := fun x => d.law.zero x
      mul_smul := fun g k x => (d.law.add g.toAdd k.toAdd x).symm }
  have pg : IsPGroup 2 (Multiplicative (V I)) := by
    intro g
    refine ⟨1, ?_⟩
    rw [pow_one, pow_two]
    have two : g.toAdd + g.toAdd = 0 := funext fun _ => twice _
    exact Multiplicative.toAdd.injective two
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have odd : ¬ 2 ∣ Nat.card d.X := by
    rw [Nat.card_eq_fintype_card, show Fintype.card d.X = 5 from h]
    decide
  obtain ⟨x, hx⟩ := pg.nonempty_fixed_point_of_prime_not_dvd_card d.X odd
  exact ⟨x, fun v => hx (Multiplicative.ofAdd v)⟩

theorem six_points [Nontrivial I] [Fintype K] (P : Panel C) (ok : Recovers (all C D)) :
    6 ≤ ∑ i, count (D i) := by
  classical
  by_contra! small
  have one (i : K) : count (D i) ≤ ∑ j, count (D j) :=
    single_le_sum (fun j _ => Nat.zero_le (count (D j))) (mem_univ i)
  have two (i k : K) (ne : i ≠ k) : count (D i) + count (D k) ≤ ∑ j, count (D j) := by
    have h : ∑ j ∈ ({i, k} : Finset K), count (D j) ≤ ∑ j, count (D j) :=
      sum_le_sum_of_subset (subset_univ _)
    rwa [sum_insert (by simpa only [mem_singleton] using ne), sum_singleton] at h
  by_cases big : ∃ i, count (D i) = 5
  · obtain ⟨i, hi⟩ := big
    have iso (k : K) : IsEmpty (D k).X ∨ ∃ x, Fixed (D k).run x := by
      by_cases e : i = k
      · exact Or.inr (e ▸ fixed_of_five _ hi)
      · have := two i k e
        exact Or.inl (Fintype.card_eq_zero_iff.mp (show count (D k) = 0 by omega))
    exact escape P _ (isolated_compatible P iso) ok
  · have four (i : K) : count (D i) ≤ 4 := by
      have := one i
      have : count (D i) ≠ 5 := fun e => big ⟨i, e⟩
      omega
    obtain ⟨G, e⟩ := six P (0 : V I) four (fun i k ne => by have := two i k ne; omega)
    exact escape P G (fun f m => together_holds e f m) ok

theorem four_needed [Nontrivial I] (P : Panel C) (ok : Recovers (all C D)) :
    ∃ i, 4 ≤ count (D i) := by
  by_contra! small
  obtain ⟨G, e⟩ := six P (0 : V I) (D := D) (fun i => (small i).le)
    (fun i k _ => by have := small i; have := small k; omega)
  exact escape P G (fun f m => together_holds e f m) ok

theorem seven_needed [Nontrivial I] [Fintype K] (P : Panel C) (ok : Recovers (all C D))
    (four : ∀ i, count (D i) ≤ 4) : 7 ≤ ∑ i, count (D i) := by
  classical
  by_contra! small
  have two (i k : K) (ne : i ≠ k) : count (D i) + count (D k) ≤ 6 := by
    have h : ∑ j ∈ ({i, k} : Finset K), count (D j) ≤ ∑ j, count (D j) :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_insert (by simpa only [mem_singleton] using ne), sum_singleton] at h
    omega
  obtain ⟨G, e⟩ := six P (0 : V I) four two
  exact escape P G (fun f m => together_holds e f m) ok

/-! ### Number of arrows: lower bounds -/

/-- One surjective arrow never suffices, whatever the added objects. -/
theorem one_arrow_never [Nontrivial I] (P : Panel C) (f : Flecha C D) (v : Valid f) :
    ¬ Recovers {f} := by
  classical
  cases f with
  | out i T t h =>
    let g : Op (Fin 3) (D i).X := fun x => surjInv v.2 (triple C 0 T t (h ∘ x))
    refine escape P (update (β := fun k => Op (Fin 3) (D k).X) (fun _ x => x 0) i g) ?_
    rintro f rfl x
    rw [update_self]
    exact surjInv_eq v.2 _
  | into T t i h =>
    refine escape P
      (update (β := fun k => Op (Fin 3) (D k).X) (fun _ x => x 0) i (answer (D i).run 0)) ?_
    rintro f rfl
    change Comm (triple C 0 T t) (update (β := fun k => Op (Fin 3) (D k).X) _ i _ i) h
    rw [update_self]
    have tr := step_trans T (P.trans _ t)
    rw [show triple C (0 : V I) T t = answer (step T) 0 from (on_panel T (P.trans _ t) 0).symm]
    exact transfer v.1 0 fun _ _ _ =>
      orbit_map (step_action T) (D i).law v.1 (tr _ _) (tr _ _)
  | across i k h =>
    refine escape P (fun _ x => x 0) ?_
    rintro f rfl _
    rfl

theorem no_arrow_never [Nontrivial I] (P : Panel C) : ¬ Recovers (∅ : Set (Flecha C D)) :=
  escape P (fun _ x => x 0) fun _ m => m.elim

/-- Arrows between added objects alone, however many, never suffice. -/
theorem self_arrows_never [Nontrivial I] (P : Panel C) (S : Set (Flecha C D))
    (only : ∀ f ∈ S, ∃ i k h, f = .across i k h) : ¬ Recovers S := by
  refine escape P (fun _ x => x 0) fun f m => ?_
  obtain ⟨i, k, h, rfl⟩ := only f m
  exact fun _ => rfl

/-! ### Three copies of one bit -/

def tri (a : V I →+ B) : Unit → Device I := fun _ =>
  { X := Fin 3 × B
    run := move a
    law := by
      constructor
      · rintro ⟨c, b⟩
        simp [move]
      · rintro u w ⟨c, b⟩
        simp [move, add_assoc, add_comm (a w)] }

def rot (z : Fin 3 × B) : Fin 3 × B := (z.1 + 1, z.2)

def reading (k : Fin 3) (z : Fin 3 × B) : B := z.2 + if z.1 = k then 1 else 0

variable {a : V I →+ B}

def turn (C : SetOf I) (a : V I →+ B) : Flecha C (tri a) := .across () () rot

def read (s : C (single a)) : Flecha C (tri a) := .out () (single a) s (reading 0)

theorem turn_valid : Valid (turn C a) := by
  refine ⟨fun _ _ => rfl, fun z => ?_⟩
  have h : Surjective (fun w : Fin 3 × B => ((w.1 + 1, w.2) : Fin 3 × B)) := by decide +kernel
  exact h z

theorem read_valid (s : C (single a)) : Valid (read s) := by
  constructor
  · intro v z
    change z.2 + a v + (if z.1 = 0 then 1 else 0) = z.2 + (if z.1 = 0 then 1 else 0) + a v
    rw [add_right_comm]
  · have h : Surjective (reading 0) := by decide +kernel
    exact h

theorem reading_one (z : Fin 3 × B) : reading 1 z = reading 0 (rot (rot z)) := by
  revert z; decide +kernel

theorem reading_two (z : Fin 3 × B) : reading 2 z = reading 0 (rot z) := by
  revert z; decide +kernel

theorem signatures : ∀ (z : Fin 3 × B) (t : B), ¬ ∀ c, reading c z = t := by decide +kernel

theorem separate : ∀ z w : Fin 3 × B, (∀ c, reading c z = reading c w) → z = w := by
  decide +kernel

theorem units : ∀ c : Fin 3,
    reading c (0, 0) + reading c (1, 0) + reading c (2, 0) = 1 := by decide +kernel

theorem reading_move (c : Fin 3) (u : B) (z : Fin 3 × B) :
    reading c (z.1, z.2 + u) = reading c z + u := by
  unfold reading
  rw [add_right_comm]

/-- The three readings alone force a translated projection. -/
theorem three_readings [Nontrivial I] [Fintype J] (P : Panel C) (s : C (single a))
    (F : Family C J) (G : Op J (Fin 3 × B)) (nat : Natural C F)
    (h : ∀ c, Comm G (F _ s) (reading c)) :
    ∃ (j : J) (v : V I), (∀ T t (x : J → T.X), F T t x = step T v (x j)) ∧
      ∀ x, G x = move a v (x j) := by
  classical
  obtain ⟨S, v, odd, law⟩ := normal P nat
  have eq (c : Fin 3) (x : J → Fin 3 × B) :
      reading c (G x) = a v + ∑ j ∈ S, reading c (x j) := by
    have e := h c x
    rw [law] at e
    exact e
  have le : S.card ≤ 1 := by
    by_contra! gt
    have three : 2 < S.card := by
      rw [Nat.odd_iff] at odd
      omega
    obtain ⟨i, hi, k, hk, l, hl, ik, il, kl⟩ := two_lt_card.mp three
    let x : J → Fin 3 × B := fun j => if j = k then (1, 0) else if j = l then (2, 0) else (0, 0)
    have xi : x i = (0, 0) := by simp [x, ik, il]
    have xk : x k = (1, 0) := by simp [x]
    have xl : x l = (2, 0) := by simp [x, kl.symm]
    have sub : ({i, k, l} : Finset J) ⊆ S := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> assumption
    have card : ({i, k, l} : Finset J).card = 3 := card_eq_three.mpr ⟨i, k, l, ik, il, kl, rfl⟩
    have total (c : Fin 3) : ∑ j ∈ S, reading c (x j) = 1 := by
      have rest : ∑ j ∈ S \ {i, k, l}, reading c (x j) = 0 := by
        have same : ∑ j ∈ S \ {i, k, l}, reading c (x j)
            = ∑ _j ∈ S \ {i, k, l}, reading c (0, 0) := by
          refine sum_congr rfl fun j hj => ?_
          simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hj
          simp [x, hj.2.2.1, hj.2.2.2]
        have even : Even (S \ {i, k, l}).card := by
          rw [card_sdiff_of_subset sub, card]
          rw [Nat.odd_iff] at odd
          rw [Nat.even_iff]
          omega
        obtain ⟨m, hm⟩ := even
        rw [same, sum_const, hm, add_nsmul, ← nsmul_add, twice, smul_zero]
      rw [← sum_sdiff sub, rest, zero_add, sum_insert (by simp [ik, il]),
        sum_insert (by simp [kl]), sum_singleton, xi, xk, xl, ← add_assoc]
      exact units c
    exact signatures (G x) (a v + 1) fun c => by rw [eq, total]
  rw [Nat.odd_iff] at odd
  obtain ⟨j, rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  refine ⟨j, v, fun T t x => by rw [law]; simp [affine, step, add_comm], fun x => ?_⟩
  refine separate _ _ fun c => ?_
  rw [eq, sum_singleton]
  change a v + reading c (x j) = reading c ((x j).1, (x j).2 + a v)
  rw [reading_move, add_comm]

/-- A rotation of the copies and one reading: two arrows recover the terms on six points. -/
theorem two_arrows [Nontrivial I] (P : Panel C) (s : C (single a)) :
    Recovers ({turn C a, read s} : Set (Flecha C (tri a))) := by
  intro J _ F G nat hold
  let g : Op J (Fin 3 × B) := G ()
  have rotG : Comm g g rot := hold (turn C a) (Or.inl rfl)
  have zero : Comm g (F _ s) (reading 0) := hold (read s) (Or.inr rfl)
  have all : ∀ c, Comm g (F _ s) (reading c) := by
    intro c x
    have one : reading 1 (g x) = F _ s (fun j => reading 1 (x j)) := by
      rw [reading_one, rotG, rotG, zero]
      exact congrArg (F _ s) (funext fun j => (reading_one _).symm)
    have two : reading 2 (g x) = F _ s (fun j => reading 2 (x j)) := by
      rw [reading_two, rotG, zero]
      exact congrArg (F _ s) (funext fun j => (reading_two _).symm)
    fin_cases c
    · exact zero x
    · exact one
    · exact two
  obtain ⟨j, v, p, q⟩ := three_readings P s F g nat all
  exact ⟨j, v, p, fun _ x => q x⟩

/-- With every self-arrow free, a single charged arrow remains. -/
theorem one_charged_arrow [Nontrivial I] (P : Panel C) (s : C (single a)) :
    Recovers (insert (read s) {f : Flecha C (tri a) | Valid f ∧ ∃ i k h, f = .across i k h}) := by
  refine mono ?_ (two_arrows P s)
  rintro f (rfl | rfl)
  · exact Or.inr ⟨turn_valid (C := C) (a := a), (), (), rot, rfl⟩
  · exact Or.inl rfl

theorem six_attained [Nontrivial I] (P : Panel C) (s : C (single a)) :
    Recovers (all C (tri a)) ∧ ∑ i, count (tri a i) = 6 := by
  constructor
  · refine mono ?_ (two_arrows P s)
    rintro f (rfl | rfl)
    · exact turn_valid (C := C) (a := a)
    · exact read_valid s
  · have h : count (tri a ()) = 6 := by
      change Fintype.card (Fin 3 × B) = 6
      simp [B, ZMod.card]
    simp [h]

/-! ### Four states and three -/

theorem four_three [Nontrivial I] (P : Panel C) (s : C (single a)) :
    Recovers (all C (duo a)) ∧ ∑ i, count (duo a i) = 7 := by
  refine ⟨?_, (sizes a).2.2⟩
  intro J _ F U nat hold
  refine (three_maps_suffice P s).mp ⟨nat, ?_, ?_, ?_⟩
  · exact hold (.out false (single a) s (Prod.fst : B × B → B))
      ⟨(maps a).1, fun y => ⟨(y, y), rfl⟩⟩
  · exact hold (.out false (single a) s (Prod.snd : B × B → B))
      ⟨(maps a).2.1, fun y => ⟨(y, y), rfl⟩⟩
  · exact hold (.across false true forget) ⟨(maps a).2.2, fun y => ⟨liftBack y, restore y⟩⟩

end Sobreyecciones
