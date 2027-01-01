/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Tactic.Abel

/-!
# Unary reconstruction, odd sums and copies

A group of binary switches on at least two indices. A panel consists of transitive objects given by additive
quotients; it contains the elementary readings and their pairwise sums and reconstructs the unary actions. All
maps preserving the switches are admitted. In every finite arity we determine exactly the natural operations,
their uniqueness, and the effect of adding an object with two, or at least three, copies of a one-bit reading.
No linearity of the operations is assumed.

## Main results

* `prepare`: a tuple of switch settings induces a unary transformation.
* `natural_iff`: sums over an odd set of inputs and a single translation.
* `unique`: support and translation are unique.
* `small`: in arity one or two only translated projections occur.
* `two_copies`: two copies of a reading admit a unique extension of every rule.
* `three_copies`: at least three copies force a translated projection on every object.
* `two_and_three`: the ternary sum extends to two copies and fails with three.
-/

@[expose] public section

namespace Aridades

open Finset Function

abbrev B := ZMod 2
abbrev V (I : Type) := I → B
abbrev Op (J X : Type) := (J → X) → X

variable {I J X Y : Type}

def Comm (f : Op J X) (g : Op J Y) (h : X → Y) : Prop :=
  ∀ x, h (f x) = g (fun j => h (x j))

def coord (i : I) : V I →+ B where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem at_sum (i : I) (S : Finset J) (t : J → V I) :
    (∑ j ∈ S, t j) i = ∑ j ∈ S, t j i :=
  map_sum (coord i) t S

theorem bits : ∀ b : B, b = 0 ∨ b = 1 := by decide +kernel

theorem twice : ∀ b : B, b + b = 0 := by decide +kernel

theorem copies [AddCommGroup X] (two : ∀ x : X, x + x = 0) (S : Finset J)
    (odd : Odd S.card) (x : X) : (∑ _j ∈ S, x) = x := by
  obtain ⟨k,hk⟩ := odd
  rw [sum_const,hk,add_nsmul,Nat.two_mul,add_nsmul,← nsmul_add,two,smul_zero,
    zero_add,one_smul]

theorem odd_ones (S : Finset J) (h : (∑ _j ∈ S, (1:B)) = 1) : Odd S.card := by
  rcases Nat.even_or_odd S.card with ⟨k,hk⟩ | odd
  · rw [sum_const,hk,add_nsmul,← nsmul_add,twice,smul_zero] at h
    exact False.elim (zero_ne_one h)
  · exact odd

/-- The additive structure is used to write the states. Arrows need not preserve the origin and are not
assumed additive. -/
structure Obj (I : Type) where
  X : Type
  [ag : AddCommGroup X]
  two : ∀ x : X, x + x = 0
  e : V I →+ X

attribute [instance] Obj.ag

abbrev SetOf (I : Type) := Obj I → Prop

def single (a : V I →+ B) : Obj I where
  X := B
  two := twice
  e := a

def Arrow (T U : Obj I) (h : T.X → U.X) : Prop :=
  ∀ v x, h (x + T.e v) = h x + U.e v

abbrev Family (C : SetOf I) (J : Type) := ∀ T, C T → Op J T.X

def Natural (C : SetOf I) (F : Family C J) : Prop :=
  ∀ T U t u h, Arrow T U h → Comm (F T t) (F U u) h

def Complete (C : SetOf I) : Prop :=
  ∀ f : ∀ T, C T → T.X → T.X,
    (∀ T U t u h, Arrow T U h → ∀ x, h (f T t x) = f U u (h x)) →
    ∃ v, ∀ T t x, f T t x = x + T.e v

structure Panel (C : SetOf I) : Prop where
  complete : Complete C
  trans : ∀ T, C T → Surjective T.e
  units : ∀ i, C (single (coord i))
  pairs : ∀ i k, i ≠ k → C (single (coord i + coord k))

def affine (S : Finset J) (v : V I) (T : Obj I) : Op J T.X :=
  fun x => T.e v + ∑ j ∈ S, x j

variable {C : SetOf I} {F : Family C J}

/-- A tuple of switch settings prepares all arguments from one state. The resulting operation is
unary. -/
theorem prepare (ok : Complete C) (nat : Natural C F) (z : J → V I) :
    ∃ v, ∀ T t (x : T.X), F T t (fun j => x + T.e (z j)) = x + T.e v := by
  apply ok (fun T t x => F T t (fun j => x + T.e (z j)))
  intro T U t u h hh x
  rw [nat T U t u h hh]
  exact congrArg (F U u) (funext fun j => hh (z j) x)

theorem realize (ok : Complete C) (nat : Natural C F) :
    ∃ g : (J → V I) → V I, ∀ z T t,
      F T t (fun j => T.e (z j)) = T.e (g z) := by
  choose g h using prepare ok nat
  exact ⟨g, fun z T t => by simpa only [zero_add] using h z T t 0⟩

def trim (f : Op J B) : Op J B := fun x => f x - f 0

theorem couple (f g h : Op J B) (e : ∀ x y, h (x + y) = f x + g y) :
    trim f = trim g ∧ ∀ x y, trim f (x + y) = trim f x + trim f y := by
  have p (x : V J) : h x = f x + g 0 := by simpa only [add_zero] using e x 0
  have q (x : V J) : h x = f 0 + g x := by simpa only [zero_add] using e 0 x
  have same : trim f = trim g := by
    funext x
    unfold trim
    rw [sub_eq_sub_iff_add_eq_add]
    exact (p x).symm.trans ((q x).trans (add_comm _ _))
  refine ⟨same,fun x y => ?_⟩
  rw [congrFun same y]
  simp only [trim]
  have r : f (x+y) + g 0 = f x + g y := (p _).symm.trans (e x y)
  calc
    _ = (f (x+y) + g 0) - f 0 - g 0 := by abel
    _ = _ := by rw [r]; abel

theorem sync [Nontrivial I] (p : I → Op J B)
    (pairs : ∀ i k, i ≠ k → ∃ h : Op J B, ∀ x y, h (x+y) = p i x + p k y)
    (one : ∀ i, p i 1 = p i 0 + 1) :
    ∃ L : V J →+ B, L 1 = 1 ∧ ∀ i x, p i x = p i 0 + L x := by
  obtain ⟨a,b,ab⟩ := exists_pair_ne I
  obtain ⟨h,hh⟩ := pairs a b ab
  let L : V J →+ B := {
    toFun := trim (p a)
    map_zero' := sub_self _
    map_add' := (couple _ _ _ hh).2 }
  refine ⟨L,?_,?_⟩
  · change p a 1 - p a 0 = 1
    rw [one]
    abel
  intro i x
  have eq : trim (p i) = trim (p a) := by
    by_cases ne : i = a
    · rw [ne]
    obtain ⟨g,hg⟩ := pairs i a ne
    exact (couple _ _ _ hg).1
  change p i x = p i 0 + trim (p a) x
  rw [← eq, trim]
  abel

section Support
variable [Fintype J] [DecidableEq J]

def delta (j : J) : V J := fun k => if k = j then 1 else 0

theorem expansion (x : V J) :
    (∑ j, if x j = 1 then delta j else 0) = x := by
  have eq (j : J) : (if x j = 1 then delta j else 0) =
      fun k => if k = j then x j else (0 : B) := by
    funext k
    rcases bits (x j) with a | a <;> simp [a,delta]
  funext k
  simp only [at_sum,eq]
  simp

theorem sum_form (L : V J →+ B) (one : L 1 = 1) :
    ∃ S : Finset J, Odd S.card ∧ ∀ x, L x = ∑ j ∈ S, x j := by
  let S := univ.filter fun j => L (delta j) = 1
  have form (x : V J) : L x = ∑ j ∈ S, x j := by
    calc
      _ = L (∑ j, if x j = 1 then delta j else 0) := congrArg L (expansion x).symm
      _ = ∑ j ∈ S, x j := by
        unfold S
        rw [map_sum,sum_filter]
        apply sum_congr rfl
        intro j _
        rcases bits (x j) with e | e <;> rcases bits (L (delta j)) with h | h <;> simp [e,h]
  exact ⟨S,odd_ones S ((form 1).symm.trans one),form⟩
end Support

theorem coordinates [Nontrivial I] [Fintype J] (P : Panel C) (nat : Natural C F)
    (g : (J → V I) → V I)
    (hg : ∀ z T t, F T t (fun j => T.e (z j)) = T.e (g z)) :
    ∃ S : Finset J, Odd S.card ∧ ∀ z, g z = g 0 + ∑ j ∈ S, z j := by
  classical
  let p : I → Op J B := fun i => F _ (P.units i)
  have read (z : J → V I) (i : I) : p i (fun j => z j i) = g z i :=
    hg z _ (P.units i)
  have pairs (i k : I) (ne : i ≠ k) :
      ∃ h : Op J B, ∀ x y, h (x+y) = p i x + p k y := by
    refine ⟨F _ (P.pairs i k ne),fun x y => ?_⟩
    let z : J → V I := fun j l => if l = i then x j else y j
    have xi : (fun j => z j i) = x := funext fun _ => ite_eq_left rfl
    have yk : (fun j => z j k) = y := funext fun _ => ite_eq_right ne.symm
    have e : F _ (P.pairs i k ne) (fun j => z j i + z j k) = g z i + g z k :=
      hg z _ (P.pairs i k ne)
    have es : (fun j => z j i + z j k) = x + y := by
      exact congrArg₂ (· + ·) xi yk
    rw [es, ← read, ← read z k, xi, yk] at e
    exact e
  have one (i : I) : p i 1 = p i 0 + 1 := by
    let T := single (coord i)
    let toggle : B → B := fun x => 1+x
    have ar : Arrow T T toggle := fun _ _ => (add_assoc _ _ _).symm
    have e : (1:B) + p i 0 = p i (fun _ => 1 + 0) := nat T T (P.units i) (P.units i) _ ar 0
    rw [add_comm (1:B) (p i 0)] at e
    simp only [add_zero] at e
    exact e.symm
  obtain ⟨L,h1,form⟩ := sync p pairs one
  obtain ⟨S,odd,sumL⟩ := sum_form L h1
  refine ⟨S,odd,fun z => ?_⟩
  funext i
  rw [Pi.add_apply,at_sum,← read,← read 0,form,sumL]
  rfl

theorem normal [Nontrivial I] [Fintype J] (P : Panel C) (nat : Natural C F) :
    ∃ (S : Finset J) (v : V I), Odd S.card ∧ ∀ T t, F T t = affine S v T := by
  obtain ⟨g,hg⟩ := realize P.complete nat
  obtain ⟨S,odd,law⟩ := coordinates P nat g hg
  refine ⟨S,g 0,odd,fun T t => ?_⟩
  funext x
  choose z hz using fun j => P.trans T t (x j)
  have e := hg z T t
  rw [law,map_add,map_sum] at e
  simpa only [hz,affine] using e

/-- For every pair, one of the summands or their sum lies in the orbit of zero. This holds in particular
when there are one or two orbits. -/
def Few (T : Obj I) : Prop :=
  ∀ x y, (∃ v, T.e v = x) ∨ (∃ v, T.e v = y) ∨ (∃ v, T.e v = x + y)

theorem trans_few {T : Obj I} (tr : Surjective T.e) : Few T :=
  fun x _ => Or.inl (tr x)

theorem affine_arrow {T U : Obj I} {h : T.X → U.X} (a : Arrow T U h)
    (few : Few T) (x y : T.X) : h (x+y) + h 0 = h x + h y := by
  have act (v) : h (T.e v) = h 0 + U.e v := by
    simpa only [zero_add] using a v 0
  rcases few x y with ⟨v,rfl⟩ | ⟨v,rfl⟩ | ⟨v,e⟩
  · rw [add_comm (T.e v),a,act]
    abel
  · rw [a,act]
    abel
  · have hx : x + T.e v = y := by rw [e,← add_assoc,T.two,zero_add]
    have hy := a v x
    rw [hx] at hy
    rw [← e,act,hy,← add_assoc (h x) (h x),U.two, add_right_comm (h 0),U.two]

theorem affine_comm {T U : Obj I} {h : T.X → U.X} (a : Arrow T U h)
    (few : Few T) {S : Finset J} (odd : Odd S.card) (v : V I) :
    Comm (affine S v T) (affine S v U) h := by
  let l : T.X →+ U.X := {
    toFun := fun x => h x - h 0
    map_zero' := sub_self _
    map_add' := by
      intro x y
      have e := affine_arrow a few x y
      calc
        _ = h (x+y) + h 0 - h 0 - h 0 := by abel
        _ = _ := by rw [e]; abel }
  intro x
  have r (y : T.X) : h y = l y + h 0 := (sub_add_cancel _ _).symm
  have ev : l (T.e v) = U.e v := by
    have e := a v 0
    rw [zero_add,r (T.e v),add_comm (h 0)] at e
    exact add_right_cancel e
  unfold affine
  rw [r, map_add,ev,map_sum]
  have e : (∑ j ∈ S, h (x j)) = (∑ j ∈ S, l (x j)) + h 0 := by
    simp_rw [r (x _)]
    rw [sum_add_distrib,copies U.two S odd]
  rw [e,add_assoc]

theorem natural_iff [Nontrivial I] [Fintype J] (P : Panel C) :
    Natural C F ↔
      ∃ (S : Finset J) (v : V I), Odd S.card ∧ ∀ T t, F T t = affine S v T := by
  refine ⟨normal P,?_⟩
  rintro ⟨S,v,odd,h⟩ T U t u f a
  rw [h,h]
  exact affine_comm a (trans_few (P.trans T t)) odd v

/-- The units distinguish the vector. The effect of switching on a single input distinguishes the set of
active inputs, even without finiteness of J. -/
theorem unique [Nonempty I] (P : Panel C) {S R : Finset J} {v w : V I}
    (eq : ∀ T, C T → affine S v T = affine R w T) : S = R ∧ v = w := by
  classical
  have act (i : I) (x : V J) :
      v i + ∑ j ∈ S, x j = w i + ∑ j ∈ R, x j :=
    congrFun (eq _ (P.units i)) x
  have vw : v = w := by
    funext i
    simpa using act i 0
  refine ⟨?_,vw⟩
  subst w
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  ext j
  have hh := add_left_cancel (act i (fun k => if k = j then 1 else 0))
  rw [sum_ite_eq',sum_ite_eq'] at hh
  by_cases a : j ∈ S <;> by_cases b : j ∈ R <;> simp [a,b] at hh ⊢

theorem small [Nontrivial I] [Fintype J] (P : Panel C) (nat : Natural C F)
    (n : Fintype.card J ≤ 2) :
    ∃ (j : J) (v : V I), ∀ T t (x : J → T.X), F T t x = T.e v + x j := by
  obtain ⟨S,v,odd,h⟩ := normal P nat
  have hcard := card_le_univ S
  rw [Nat.odd_iff] at odd
  obtain ⟨j,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  exact ⟨j,v, fun T t x => by rw [h]; simp [affine]⟩

theorem three [Nontrivial I] (P : Panel C) (v : V I) :
    let F₃ : Family C (Fin 3) := fun T _ => affine univ v T
    Natural C F₃ ∧
      ¬ ∃ (j : Fin 3) (w : V I), ∀ T t (x : Fin 3 → T.X), F₃ T t x = T.e w + x j := by
  intro F₃
  refine ⟨(natural_iff P).mpr ⟨univ,v,by decide,fun _ _ => rfl⟩,?_⟩
  rintro ⟨j,w,h⟩
  have e : (univ : Finset (Fin 3)) = {j} := (unique P (v := v) (w := w) (fun T t => by
    funext x
    exact (h T t x).trans (by simp [affine]))).1
  have := congrArg Finset.card e
  simp at this

/- We add K copies of a single reading. All maps preserving the switches take part, both to and from the
panel and between copies. -/
variable {K : Type}

def step (T : Obj I) : V I → T.X → T.X := fun v x => x + T.e v

def move (a : V I →+ B) : V I → K × B → K × B :=
  fun v x => (x.1, x.2 + a v)

def Respects (s : V I → X → X) (t : V I → Y → Y) (h : X → Y) : Prop :=
  ∀ v x, h (s v x) = t v (h x)

structure Extension (F : Family C J) (a : V I →+ B) (G : Op J (K × B)) : Prop where
  base : Natural C F
  into : ∀ T t h, Respects (step T) (move a) h → Comm (F T t) G h
  out : ∀ T t h, Respects (move a) (step T) h → Comm G (F T t) h
  self : ∀ h, Respects (move a) (move a) h → Comm G G h

def phase (p : K → B) : K × B → B := fun x => x.2 + p x.1

theorem phase_arrow (a : V I →+ B) (p : K → B) :
    Respects (move a) (step (single a)) (phase p) :=
  fun v x => add_right_comm x.2 (a v) (p x.1)

theorem phase_sep (x y : K × B) (h : ∀ p : K → B, phase p x = phase p y) : x = y := by
  classical
  have b : x.2 = y.2 := by simpa [phase] using h (fun _ => 0)
  apply Prod.ext _ b
  by_contra ne
  have e := h (fun k => if k = x.1 then 1 else 0)
  simp [phase,b] at e
  exact ne e.symm

theorem extension_unique {a : V I →+ B} (s : C (single a)) {G H : Op J (K × B)}
    (eg : Extension F a G) (eh : Extension F a H) : G = H := by
  funext x
  exact phase_sep _ _ fun p =>
    (eg.out _ s _ (phase_arrow a p) x).trans (eh.out _ s _ (phase_arrow a p) x).symm

/-- The product is only used to coordinatise the two copies. The action preserves the first
coordinate. -/
def double (a : V I →+ B) : Obj I where
  X := B × B
  two x := Prod.ext (twice x.1) (twice x.2)
  e := {
    toFun := fun v => (0,a v)
    map_zero' := by simp
    map_add' := by intro x y; simp }

theorem step_double (a : V I →+ B) :
    step (double a) = move (K := B) a := by
  funext v x
  exact Prod.ext (add_zero x.1) rfl

theorem double_few {a : V I →+ B} (onto : Surjective a) : Few (double a) := by
  have reach (x : B × B) (e : x.1 = 0) : ∃ v, (double a).e v = x := by
    obtain ⟨v,hv⟩ := onto x.2
    exact ⟨v,Prod.ext e.symm hv⟩
  intro x y
  rcases bits x.1 with h | h
  · exact Or.inl (reach x h)
  rcases bits y.1 with k | k
  · exact Or.inr (Or.inl (reach y k))
  right
  right
  apply reach
  change x.1 + y.1 = 0
  rw [h,k,twice]

theorem two_copies [Nontrivial I] [Fintype J] (P : Panel C) (nat : Natural C F)
    {a : V I →+ B} (s : C (single a)) :
    ∃! G : Op J (B × B), Extension F a G := by
  obtain ⟨S,v,odd,h⟩ := normal P nat
  have few := double_few (a := a) (P.trans _ s)
  refine ⟨affine S v (double a),?_,fun G e => ?_⟩
  · refine ⟨nat, ?_, ?_, ?_⟩
    · intro T t f hf
      rw [h]
      rw [← step_double] at hf
      exact affine_comm (T := T) (U := double a) hf (trans_few (P.trans T t)) odd v
    · intro T t f hf
      rw [h]
      rw [← step_double] at hf
      exact affine_comm (T := double a) (U := T) hf few odd v
    · intro f hf
      rw [← step_double] at hf
      exact affine_comm (T := double a) (U := double a) hf few odd v
  · funext x
    apply phase_sep
    intro p
    have left := e.out _ s _ (phase_arrow a p) x
    rw [h] at left
    have hf := phase_arrow a p
    rw [← step_double] at hf
    exact left.trans (affine_comm (T := double a) (U := single a) hf few odd v x).symm

/-- An active index which is alone in its colour forces the output to have that colour: change the phase
of that colour. -/
theorem isolated {a : V I →+ B} (s : C (single a)) {G : Op J (K × B)}
    (eg : Extension F a G) {S : Finset J} {v : V I}
    (h : F (single a) s = affine S v (single a)) {r : J} (mem : r ∈ S)
    (c : J → K) (isolate : ∀ j, c j = c r ↔ j = r) :
    (G (fun j => (c j,0))).1 = c r := by
  classical
  by_contra ne
  let x : J → K × B := fun j => (c j,0)
  have e (p : K → B) :
      (G x).2 + p (G x).1 = a v + ∑ j ∈ S, p (c j) := by
    have q := eg.out _ s _ (phase_arrow a p) x
    rw [h] at q
    change (G x).2 + p (G x).1 = a v + ∑ j ∈ S, ((0:B) + p (c j)) at q
    simpa only [zero_add] using q
  have b : (G x).2 = a v := by simpa using e (fun _ => 0)
  have q := e (fun k => if k = c r then 1 else 0)
  change (G x).1 ≠ c r at ne
  simp [ne,isolate,mem,b] at q

def Colors (K : Type) : Prop := ∃ r b g : K, r ≠ b ∧ r ≠ g ∧ b ≠ g

theorem only_one {a : V I →+ B} (s : C (single a)) {G : Op J (K × B)}
    (eg : Extension F a G) (palette : Colors K) {S : Finset J} {v : V I}
    (h : F (single a) s = affine S v (single a)) : S.card ≤ 1 := by
  classical
  by_contra! hcard
  obtain ⟨i,hi,k,hk,d⟩ := one_lt_card.mp hcard
  obtain ⟨r,b,g,rb,rg,bg⟩ := palette
  let c : J → K := fun j => if j = i then r else if j = k then b else g
  have ci : c i = r := by simp [c]
  have ck : c k = b := by simp [c,d.symm]
  have p : ∀ j, c j = c i ↔ j = i := by
    intro j
    rw [ci]
    by_cases u : j = i
    · simp [c,u]
    by_cases w : j = k <;> simp [c,u,w,rb.symm,rg.symm,d.symm]
  have q : ∀ j, c j = c k ↔ j = k := by
    intro j
    rw [ck]
    by_cases u : j = i
    · simp [c,u,rb,d]
    by_cases w : j = k <;> simp [c,u,w,bg.symm,d.symm]
  have eq := (isolated s eg h hi c p).symm.trans (isolated s eg h hk c q)
  exact rb (ci.symm.trans (eq.trans ck))

/-- Translated projections commute with all maps preserving the switches, also on the added objects and
without transitivity hypotheses. -/
theorem project {a : V I →+ B} {G : Op J (K × B)} {j : J} {v : V I}
    (p : ∀ T t (x : J → T.X), F T t x = step T v (x j))
    (q : ∀ x, G x = move a v (x j)) : Extension F a G := by
  constructor
  · intro T U t u f hf x
    rw [p,p]
    exact hf _ _
  · intro T t f hf x
    rw [p,q]
    exact hf _ _
  · intro T t f hf x
    rw [q,p]
    exact hf _ _
  · intro f hf x
    rw [q,q]
    exact hf _ _

theorem three_copies [Nontrivial I] [Fintype J] (P : Panel C)
    {a : V I →+ B} (s : C (single a)) (palette : Colors K) (G : Op J (K × B)) :
    Extension F a G ↔
      ∃ (j : J) (v : V I),
        (∀ T t (x : J → T.X), F T t x = step T v (x j)) ∧
        ∀ x, G x = move a v (x j) := by
  constructor
  · intro eg
    obtain ⟨S,v,odd,h⟩ := normal P eg.base
    have le := only_one s eg palette (h _ s)
    rw [Nat.odd_iff] at odd
    obtain ⟨j,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    have p : ∀ T t (x : J → T.X), F T t x = step T v (x j) := by
      intro T t x
      rw [h]
      simp [affine,step,add_comm]
    let H : Op J (K × B) := fun x => move a v (x j)
    have eq : G = H := extension_unique s eg (project p (fun _ => rfl))
    exact ⟨j,v,p,fun x => congrFun eq x⟩
  · rintro ⟨j,v,p,q⟩
    exact project p q

theorem two_and_three [Nontrivial I] (P : Panel C)
    {a : V I →+ B} (s : C (single a)) (v : V I) :
    let F₃ : Family C (Fin 3) := fun T _ => affine univ v T
    (∃! G : Op (Fin 3) (B × B), Extension F₃ a G) ∧
    ¬ ∃ G : Op (Fin 3) (Fin 3 × B), Extension F₃ a G := by
  intro F₃
  obtain ⟨nat,bad⟩ := three P v
  refine ⟨two_copies P nat s, ?_⟩
  rintro ⟨G,eg⟩
  have pal : Colors (Fin 3) := ⟨0,1,2,by decide,by decide,by decide⟩
  obtain ⟨j,w,p,_⟩ := (three_copies P s pal G).mp eg
  exact bad ⟨j,w,fun T t x => (p T t x).trans (add_comm _ _)⟩

end Aridades
