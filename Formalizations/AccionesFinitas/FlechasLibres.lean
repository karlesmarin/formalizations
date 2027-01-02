/-
Copyright (c) 2027 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.SobreyeccionesCuatroTres
public import Mathlib.Data.Set.Card

/-!
# The least number of arrows when non-surjective arrows are admitted

Idea: the ternary sum on the panel can be carried along any single arrow, and along any two arrows if the
added objects have at most four points. Along two composable arrows one chooses, for each tuple, a point with
both prescribed readings.

Scope: the setting of `Sobreyecciones` (binary panel, at least two switches, naturality on the panel given), with
any family of added objects. The arrows imposed are equivariant and need not be surjective. Their number is
the cost.

Open: the least cost on a given family of added objects.

## Main results

* `one_never`: one equivariant arrow never recovers the terms.
* `two_never_small`: two equivariant arrows never recover them if every added object has at most four points.
* `minimum_arrows`: the least cost is two, with or without the restriction to surjective arrows.
* `minimum_small`: with added objects of at most four points the least cost is three, in both cases.
-/

@[expose] public section

namespace FlechasLibres

open Aridades CuatroEstados CuatroYTres Sobreyecciones Finset Function

variable {I K : Type} {C : SetOf I} {D : K → Device I}

/-- The arrow preserves the switches. -/
def Equi : Flecha C D → Prop
  | .out i T _ h => Respects (D i).run (step T) h
  | .into T _ i h => Respects (step T) (D i).run h
  | .across i k h => Respects (D i).run (D k).run h

theorem Equi.of_valid {f : Flecha C D} (v : Valid f) : Equi f := by
  cases f <;> exact v.1

/-- The arrows that are counted: all the equivariant ones, or only the surjective ones when `onto` holds. -/
def Allowed (onto : Prop) (f : Flecha C D) : Prop := Equi f ∧ (onto → Valid f)

/-! ### One arrow -/

/-- A point of the source over the ternary sum of the readings. -/
theorem lift_out (P : Panel C) (d : Device I) {T : Obj I} (t : C T) {h : d.X → T.X}
    (e : Respects d.run (step T) h) (z : d.X) (y : T.X) : ∃ v, h (d.run v z) = y := by
  obtain ⟨v, hv⟩ := step_trans T (P.trans _ t) (h z) y
  exact ⟨v, (e v z).trans hv⟩

/-- One equivariant arrow never suffices, whatever the added objects. -/
theorem one_never [Nontrivial I] (P : Panel C) (f : Flecha C D) (v : Equi f) : ¬ Recovers {f} := by
  classical
  cases f with
  | out i T t h =>
    choose w hw using fun x : Fin 3 → (D i).X => lift_out P (D i) t v (x 0) (triple C 0 T t (h ∘ x))
    refine escape P (update (β := fun k => Op (Fin 3) (D k).X) (fun _ x => x 0) i
      fun x => (D i).run (w x) (x 0)) ?_
    rintro f rfl x
    rw [update_self]
    exact hw x
  | into T t i h =>
    refine escape P
      (update (β := fun k => Op (Fin 3) (D k).X) (fun _ x => x 0) i (answer (D i).run 0)) ?_
    rintro f rfl
    change Comm (triple C 0 T t) (update (β := fun k => Op (Fin 3) (D k).X) _ i _ i) h
    rw [update_self]
    have tr := step_trans T (P.trans _ t)
    rw [show triple C (0 : V I) T t = answer (step T) 0 from (on_panel T (P.trans _ t) 0).symm]
    exact transfer v 0 fun _ _ _ =>
      orbit_map (step_action T) (D i).law v (tr _ _) (tr _ _)
  | across i k h =>
    refine escape P (fun _ x => x 0) ?_
    rintro f rfl _
    rfl

/-! ### Two arrows with a common object -/

/-- The image of an equivariant map, as an object. -/
noncomputable def image {d e : Device I} (h : d.X → e.X) (r : Respects d.run e.run h) : Device I := by
  classical
  exact
  { X := Set.range h
    finite := Fintype.ofFinite _
    run := fun v y => ⟨e.run v y.1, by
      obtain ⟨x, hx⟩ := y.2
      exact ⟨d.run v x, by rw [r, hx]⟩⟩
    law := ⟨fun y => Subtype.ext (e.law.zero _), fun u v y => Subtype.ext (e.law.add u v _)⟩ }

/-- An object with a reading in a nontrivial panel object and a surjection onto another one: the ternary sum
    of the readings lifts, tuple by tuple, over a suitable answer on the image. -/
theorem joint_onto [Nontrivial I] (P : Panel C) (d e : Device I) (small : count d ≤ 4) {T : Obj I}
    (t : C T) (nt : ¬ Subsingleton T.X) {q : d.X → T.X} (rq : Respects d.run (step T) q) {h : d.X → e.X}
    (rh : Respects d.run e.run h) (sur : Surjective h) :
    ∃ G : Op (Fin 3) e.X, ∀ x : Fin 3 → d.X, ∃ z, q z = triple C 0 T t (q ∘ x) ∧ h z = G (h ∘ x) := by
  classical
  have live : Live d.run := fun x p => nt (trans_small (step_trans T (P.trans _ t)) (fixed_map rq p))
  have out := (four_states P small d.law (0 : V I)).out T t q rq
  by_cases le : Live e.run
  · refine ⟨answer e.run 0, fun x => ⟨answer d.run 0 x, out x, ?_⟩⟩
    exact transfer rh 0 (maintain small d.law e.law rh fun _ => Or.inl le) x
  by_cases rig : Rigid e.run
  · refine ⟨minorOp e.X, fun x => ⟨answer d.run 0 x, out x, ?_⟩⟩
    change h (d.run 0 (ternary d.run (x 0) (x 1) (x 2))) = minor (h (x 0)) (h (x 1)) (h (x 2))
    rw [d.law.zero, from_live small d.law live rh rig]
  obtain ⟨p, np⟩ := not_forall.mp le
  have fp : Fixed e.run p := not_not.mp np
  obtain ⟨m, nm⟩ := not_forall.mp rig
  obtain ⟨x1, rfl⟩ := sur p
  obtain ⟨y1, rfl⟩ := sur m
  have sep : ¬ Linked d.run x1 y1 := fun l => nm (fixed_single fp (link_map rh l) ▸ fp)
  have cover := (full small d.law sep (live _) (live _)).2.2
  have inside (z : d.X) (nz : ¬ Fixed e.run (h z)) : Linked d.run y1 z :=
    (cover z).resolve_left fun l => nz (fixed_single fp (link_map rh l) ▸ fp)
  refine ⟨fun y => if ∀ j, ¬ Fixed e.run (y j) then answer e.run 0 y else h x1, fun x => ?_⟩
  by_cases c : ∀ j, ¬ Fixed e.run (h (x j))
  · refine ⟨answer d.run 0 x, out x, ?_⟩
    refine Eq.trans ?_ (ite_eq_left (show ∀ j, ¬ Fixed e.run ((h ∘ x) j) from c)).symm
    have lk (j : Fin 3) : Linked d.run (x 0) (x j) :=
      chain d.law (rev d.law (inside _ (c 0))) (inside _ (c j))
    change h (d.run 0 _) = e.run 0 _
    rw [d.law.zero, e.law.zero]
    exact orbit_map d.law e.law rh (lk 1) (lk 2)
  · obtain ⟨v, hv⟩ := lift_out P d t rq x1 (triple C 0 T t (q ∘ x))
    refine ⟨d.run v x1, hv, ?_⟩
    refine Eq.trans ?_ (ite_eq_right (show ¬ ∀ j, ¬ Fixed e.run ((h ∘ x) j) from c)).symm
    rw [rh]
    exact fp v

/-- The same without surjectivity. -/
theorem joint [Nontrivial I] (P : Panel C) (d e : Device I) (small : count d ≤ 4) {T : Obj I}
    (t : C T) (nt : ¬ Subsingleton T.X) {q : d.X → T.X} (rq : Respects d.run (step T) q) {h : d.X → e.X}
    (rh : Respects d.run e.run h) :
    ∃ G : Op (Fin 3) e.X, ∀ x : Fin 3 → d.X, ∃ z, q z = triple C 0 T t (q ∘ x) ∧ h z = G (h ∘ x) := by
  classical
  let h' : d.X → (image h rh).X := fun x => ⟨h x, x, rfl⟩
  obtain ⟨G, hG⟩ := joint_onto P d (image h rh) small t nt rq (h := h')
    (fun v x => Subtype.ext (rh v x)) (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)
  let pull (y : Fin 3 → e.X) (r : ∀ j, y j ∈ Set.range h) : e.X :=
    Subtype.val (p := (· ∈ Set.range h)) (G fun j => (⟨y j, r j⟩ : Set.range h))
  refine ⟨fun y => if r : ∀ j, y j ∈ Set.range h then pull y r else y 0, fun x => ?_⟩
  obtain ⟨z, h1, h2⟩ := hG x
  refine ⟨z, h1, ?_⟩
  have r : ∀ j, (h ∘ x) j ∈ Set.range h := fun j => ⟨x j, rfl⟩
  have val : h z = pull (h ∘ x) r := congrArg (Subtype.val (p := (· ∈ Set.range h))) h2
  rw [val]
  exact (dite_eq_left r).symm

/-- Prescribed answers on two different objects. -/
theorem slots {i k : K} (ne : i ≠ k) (g : Op (Fin 3) (D i).X) (g' : Op (Fin 3) (D k).X) :
    ∃ G : Answers D (Fin 3), G i = g ∧ G k = g' := by
  classical
  refine ⟨update (update (β := fun k => Op (Fin 3) (D k).X) (fun _ x => x 0) i g) k g', ?_, update_self ..⟩
  rw [update_of_ne ne, update_self]

/-- The object where an arrow touches the panel. -/
def At (i : K) : Flecha C D → Prop
  | .out j _ _ _ => j = i
  | .into _ _ j _ => j = i
  | .across _ _ _ => False

theorem answers_hold [Nontrivial I] (P : Panel C) {i : K} (small : count (D i) ≤ 4) {f : Flecha C D}
    (v : Equi f) (at_ : At i f) {G : Answers D (Fin 3)} (e : G i = answer (D i).run 0) :
    Holds (triple C 0) G f := by
  have ex := four_states P small (D i).law (0 : V I)
  cases f with
  | out j T t h =>
    obtain rfl : j = i := at_
    change Comm (G j) _ h
    rw [e]
    exact ex.out T t h v
  | into T t j h =>
    obtain rfl : j = i := at_
    change Comm _ (G j) h
    rw [e]
    exact ex.into T t h v
  | across => exact at_.elim

/-- One arrow touching the panel and one between added objects of at most four points: the ternary sum extends. -/
theorem mixed [Nontrivial I] (P : Panel C) (small : ∀ i, count (D i) ≤ 4) {f : Flecha C D} (v : Equi f)
    {i : K} (at_ : At i f) {k l : K} {h : (D k).X → (D l).X} (r : Respects (D k).run (D l).run h) :
    ∃ G : Answers D (Fin 3), Holds (triple C 0) G f ∧ Comm (G k) (G l) h := by
  classical
  let A : Answers D (Fin 3) := fun i => answer (D i).run 0
  by_cases kl : k = l
  · subst kl
    exact ⟨A, answers_hold P (small i) v at_ rfl, (four_states P (small k) (D k).law (0 : V I)).self h r⟩
  by_cases ik : k = i
  · subst ik
    cases f with
    | out j T t q =>
      obtain rfl : j = k := at_
      by_cases nt : Subsingleton T.X
      · exact ⟨fun _ x => x 0, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
      obtain ⟨g, hg⟩ := joint P (D j) (D l) (small j) t nt v r
      choose z h1 h2 using hg
      obtain ⟨G, e1, e2⟩ := slots (D := D) kl z g
      refine ⟨G, ?_, ?_⟩
      · change Comm (G j) _ q
        rw [e1]
        exact h1
      · rw [e1, e2]
        exact h2
    | into T t j q =>
      obtain rfl : j = k := at_
      have rc : Respects (step T) (D l).run (h ∘ q) := fun u x => (congrArg h (v u x)).trans (r _ _)
      have inl := (four_states P (small l) (D l).law (0 : V I)).into T t (h ∘ q) rc
      have inj := (four_states P (small j) (D j).law (0 : V I)).into T t q v
      let g : Op (Fin 3) (D l).X := fun y => if ∃ s : Fin 3 → T.X, y = (h ∘ q) ∘ s then A l y else y 0
      have gs (s : Fin 3 → T.X) : g ((h ∘ q) ∘ s) = h (q (triple C 0 T t s)) := by
        simp only [g]
        rw [ite_eq_left ⟨s, rfl⟩]
        exact (inl s).symm
      have ex (x : Fin 3 → (D j).X) : ∃ z, h z = g (h ∘ x) ∧ ∀ s, x = q ∘ s → z = q (triple C 0 T t s) := by
        by_cases c : ∃ s, x = q ∘ s
        · obtain ⟨s, rfl⟩ := c
          refine ⟨q (triple C 0 T t s), (gs s).symm, fun s' e => ?_⟩
          have a : q (triple C 0 T t s) = A j (q ∘ s) := inj s
          have b : q (triple C 0 T t s') = A j (q ∘ s') := inj s'
          rw [a, b, e]
        by_cases c' : ∃ s, h ∘ x = (h ∘ q) ∘ s
        · obtain ⟨s, hs⟩ := c'
          exact ⟨q (triple C 0 T t s), by rw [hs, gs], fun s' e => absurd ⟨s', e⟩ c⟩
        · exact ⟨x 0, (ite_eq_right c').symm, fun s' e => absurd ⟨s', e⟩ c⟩
      choose z h1 h2 using ex
      obtain ⟨G, e1, e2⟩ := slots (D := D) kl z g
      refine ⟨G, ?_, ?_⟩
      · change Comm _ (G j) q
        rw [e1]
        exact fun s => (h2 _ s rfl).symm
      · rw [e1, e2]
        exact h1
    | across => exact at_.elim
  by_cases il : l = i
  · subst il
    cases f with
    | out j T t q =>
      obtain rfl : j = l := at_
      by_cases nt : Subsingleton T.X
      · exact ⟨fun _ x => x 0, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
      have live : Live (D j).run :=
        fun x p => nt (trans_small (step_trans T (P.trans _ t)) (fixed_map v p))
      exact ⟨A, answers_hold P (small j) v rfl rfl,
        transfer r 0 (maintain (small k) (D k).law (D j).law r fun _ => Or.inl live)⟩
    | into T t j q =>
      obtain rfl : j = l := at_
      have inj := (four_states P (small j) (D j).law (0 : V I)).into T t q v
      let g : Op (Fin 3) (D j).X := fun y => if ∃ s : Fin 3 → T.X, y = q ∘ s then A j y else y 0
      have gs (s : Fin 3 → T.X) : g (q ∘ s) = q (triple C 0 T t s) := by
        simp only [g]
        rw [ite_eq_left ⟨s, rfl⟩]
        exact (inj s).symm
      have ex (x : Fin 3 → (D k).X) : ∃ z, h z = g (h ∘ x) := by
        by_cases c : ∃ s, h ∘ x = q ∘ s
        · obtain ⟨s, hs⟩ := c
          obtain ⟨u, hu⟩ := step_trans T (P.trans _ t) (s 0) (triple C 0 T t s)
          refine ⟨(D k).run u (x 0), ?_⟩
          have h0 : h (x 0) = q (s 0) := congrFun hs 0
          rw [hs, gs, r, h0, ← hu]
          exact (v u (s 0)).symm
        · exact ⟨x 0, (ite_eq_right c).symm⟩
      choose z hz using ex
      obtain ⟨G, e1, e2⟩ := slots (D := D) kl z g
      refine ⟨G, ?_, ?_⟩
      · change Comm _ (G j) q
        rw [e2]
        exact fun s => (gs s).symm
      · rw [e1, e2]
        exact hz
    | across => exact at_.elim
  · refine ⟨update (β := fun k => Op (Fin 3) (D k).X) (fun _ x => x 0) i (A i),
      answers_hold P (small i) v at_ (update_self ..), ?_⟩
    rw [update_of_ne ik, update_of_ne il]
    exact fun _ => rfl

theorem touches_or (f : Flecha C D) : (∃ i, At i f) ∨ ∃ k l h, f = .across k l h := by
  cases f with
  | out i T t h => exact Or.inl ⟨i, rfl⟩
  | into T t i h => exact Or.inl ⟨i, rfl⟩
  | across k l h => exact Or.inr ⟨k, l, h, rfl⟩

/-- Two equivariant arrows, surjective or not, never recover the terms on added objects of at most four
    points. -/
theorem two_never_small [Nontrivial I] (P : Panel C) (small : ∀ i, count (D i) ≤ 4) (f g : Flecha C D)
    (vf : Equi f) (vg : Equi g) : ¬ Recovers ({f, g} : Set (Flecha C D)) := by
  have done (G : Answers D (Fin 3)) (a : Holds (triple C 0) G f) (b : Holds (triple C 0) G g) :
      ¬ Recovers ({f, g} : Set (Flecha C D)) := by
    refine escape P G ?_
    rintro f' (rfl | rfl)
    · exact a
    · exact b
  rcases touches_or f with ⟨i, hi⟩ | ⟨k, l, h, rfl⟩ <;> rcases touches_or g with ⟨j, hj⟩ | ⟨k', l', h', rfl⟩
  · exact done (fun i => answer (D i).run 0) (answers_hold P (small i) vf hi rfl)
      (answers_hold P (small j) vg hj rfl)
  · obtain ⟨G, a, b⟩ := mixed P small vf hi vg
    exact done G a b
  · obtain ⟨G, a, b⟩ := mixed P small vg hj vf
    exact done G b a
  · exact done (fun _ x => x 0) (fun _ => rfl) fun _ => rfl

/-! ### The two minima -/

theorem two_le [Nontrivial I] (P : Panel C) {S : Set (Flecha C D)} (fin : S.Finite) (ok : ∀ f ∈ S, Equi f)
    (rec : Recovers S) : 2 ≤ S.ncard := by
  by_contra! lt
  have cases : S.ncard = 0 ∨ S.ncard = 1 := by omega
  rcases cases with h | h
  · rw [(Set.ncard_eq_zero fin).mp h] at rec
    exact no_arrow_never P rec
  · obtain ⟨f, rfl⟩ := Set.ncard_eq_one.mp h
    exact one_never P f (ok f rfl) rec

theorem three_le [Nontrivial I] (P : Panel C) (small : ∀ i, count (D i) ≤ 4) {S : Set (Flecha C D)}
    (fin : S.Finite) (ok : ∀ f ∈ S, Equi f) (rec : Recovers S) : 3 ≤ S.ncard := by
  have two := two_le P fin ok rec
  by_contra! lt
  obtain ⟨f, g, _, rfl⟩ := Set.ncard_eq_two.mp (show S.ncard = 2 by omega)
  exact two_never_small P small f g (ok f (Or.inl rfl)) (ok g (Or.inr rfl)) rec

/-- The least number of arrows that recover the terms is two, if all equivariant arrows are admitted
    (`onto = False`) and if only the surjective ones are (`onto = True`). -/
theorem minimum_arrows [Nontrivial I] (P : Panel C) (onto : Prop) :
    IsLeast {n | ∃ (K : Type) (D : K → Device I) (S : Set (Flecha C D)), S.Finite ∧ S.ncard = n ∧
      (∀ f ∈ S, Allowed onto f) ∧ Recovers S} 2 := by
  constructor
  · obtain ⟨i⟩ : Nonempty I := inferInstance
    have s := P.units i
    have valid : ∀ f ∈ ({turn C (coord i), read s} : Set (Flecha C (tri (coord i)))), Valid f := by
      rintro f (rfl | rfl)
      · exact turn_valid
      · exact read_valid s
    have all := two_arrows P s
    have fin : ({turn C (coord i), read s} : Set (Flecha C (tri (coord i)))).Finite := Set.toFinite _
    refine ⟨Unit, tri (coord i), _, fin, le_antisymm ?_ ?_,
      fun f m => ⟨Equi.of_valid (valid f m), fun _ => valid f m⟩, all⟩
    · exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    · exact two_le P fin (fun f m => Equi.of_valid (valid f m)) all
  · rintro n ⟨K, D, S, fin, rfl, ok, rec⟩
    exact two_le P fin (fun f m => (ok f m).1) rec

/-- With added objects of at most four points the least number of arrows is three, if all equivariant arrows
    are admitted (`onto = False`) and if only the surjective ones are (`onto = True`). -/
theorem minimum_small [Nontrivial I] (P : Panel C) (onto : Prop) :
    IsLeast {n | ∃ (K : Type) (D : K → Device I) (S : Set (Flecha C D)), (∀ i, count (D i) ≤ 4) ∧
      S.Finite ∧ S.ncard = n ∧ (∀ f ∈ S, Allowed onto f) ∧ Recovers S} 3 := by
  constructor
  · obtain ⟨i⟩ : Nonempty I := inferInstance
    have s := P.units i
    obtain ⟨rec, card⟩ := SobreyeccionesCuatroTres.three_attained P s
    have small : ∀ j, count (SobreyeccionesCuatroTres.duoC (coord i) j) ≤ 4 := by
      rintro (_ | _)
      · change Fintype.card (B × B) ≤ 4
        simp [B, ZMod.card]
      · change Fintype.card (Option B) ≤ 4
        simp [B, ZMod.card]
    have valid : ∀ f ∈ SobreyeccionesCuatroTres.arrows s {.p 0 0, .p 0 1, .e 0 0}, Valid f := by
      rintro f ⟨c, _, rfl⟩
      exact SobreyeccionesCuatroTres.flecha_valid s c
    have fin : (SobreyeccionesCuatroTres.arrows s {.p 0 0, .p 0 1, .e 0 0}).Finite :=
      (Finset.finite_toSet _).image _
    refine ⟨Bool, _, _, small, fin, le_antisymm ?_ ?_,
      fun f m => ⟨Equi.of_valid (valid f m), fun _ => valid f m⟩, rec⟩
    · refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset, card]
    · exact three_le P small fin (fun f m => Equi.of_valid (valid f m)) rec
  · rintro n ⟨K, D, S, small, fin, rfl, ok, rec⟩
    exact three_le P small fin (fun f m => (ok f m).1) rec

end FlechasLibres

#print axioms FlechasLibres.one_never
#print axioms FlechasLibres.two_never_small
#print axioms FlechasLibres.minimum_arrows
#print axioms FlechasLibres.minimum_small
