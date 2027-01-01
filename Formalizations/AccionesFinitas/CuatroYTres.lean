/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.CuatroEstados
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Four states and three, with all maps between objects

A family of additional finite actions over a transitive panel which already determines the unary translations,
with at least two switches. We measure the largest added object, and the total size once that maximum is at
most four. All finite arities and all maps preserving the switches are required, including those between new
objects.

## Main results

* `upper`: on the pair of sizes four and three the only compatible families choose an input and translate it.
* `identified`: the map erasing the anti-diagonal determines the second answer.
* `three_maps_suffice`: the two projections and the map erasing the anti-diagonal are enough.
* `erase_needed`: without that third map the ternary sum remains compatible.
* `all_small`: if every object of size four has a fixed point, the ternary sum extends.
* `six`: a bound of six states on each pair of distinct objects lets the ternary sum through when each has at
  most four.
* `two_required`: preventing the mixtures needs a pair of total size at least seven if each added object has
  at most four states.
* `minimum_seven`: the least maximum is four, and under that bound the least total is seven.
-/

@[expose] public section

namespace CuatroYTres

open Aridades CuatroEstados Finset Function

variable {I J K X Y : Type} {C : SetOf I}

structure Device (I : Type) where
  X : Type
  [finite : Fintype X]
  run : V I → X → X
  law : Action run

attribute [instance] Device.finite

def count (d : Device I) := Fintype.card d.X

abbrev Answers (D : K → Device I) (J : Type) := ∀ i, Op J (D i).X

/-- Arrows in both directions with the whole panel, self-maps and all arrows between the added objects are
preserved. -/
structure Together (D : K → Device I) (F : Family C J) (G : Answers D J) : Prop where
  base : Natural C F
  each : ∀ i, CincoEstados.Extra F (D i).run (G i)
  across : ∀ i k f, Respects (D i).run (D k).run f → Comm (G i) (G k) f

def Selects (D : K → Device I) (F : Family C J) (G : Answers D J) :=
  ∃ (j : J) (v : V I), (∀ T t (x : J → T.X), F T t x = step T v (x j)) ∧
    ∀ i x, G i x = (D i).run v (x j)

def Forces (C : SetOf I) (D : K → Device I) : Prop :=
  ∀ (J : Type) [Fintype J] (F : Family C J) (G : Answers D J),
    Together D F G → Selects D F G

variable {D : K → Device I} {F : Family C J} {G : Answers D J}

theorem always (sel : Selects D F G) : Together D F G := by
  obtain ⟨j,v,p,q⟩ := sel
  refine ⟨?_,fun i => CincoEstados.projection p (q i),?_⟩
  · intro T U t u f hf x
    rw [p,p]
    exact hf _ _
  · intro i k f hf x
    rw [q,q]
    exact hf _ _

/- Four states to read two coordinates and three to forget the anti-diagonal. Neither test alone excludes
the sum. -/

def four (a : V I →+ B) : Device I where
  X := B × B
  run v z := (z.1 + a v,z.2 + a v)
  law := by
    constructor
    · rintro ⟨x,y⟩
      simp
    · rintro v w ⟨x,y⟩
      simp [add_comm (a v),add_assoc]

def threePlus (a : V I →+ B) : Device I where
  X := Option B
  run v := Option.map (· + a v)
  law := by
    constructor
    · rintro (_|x) <;> simp
    · rintro v w (_|x) <;> simp [add_comm (a v),add_assoc]

def duo (a : V I →+ B) : Bool → Device I
  | false => four a
  | true => threePlus a

def forget (p : B × B) : Option B := if p.1 = p.2 then some p.1 else none

def liftBack : Option B → B × B
  | none => (0,1)
  | some x => (x,x)

theorem restore (x : Option B) : forget (liftBack x) = x := by
  rcases x with _|x <;> simp [forget,liftBack]

theorem maps (a : V I →+ B) :
    Respects (four a).run (step (single a)) (Prod.fst : B × B → B) ∧
    Respects (four a).run (step (single a)) (Prod.snd : B × B → B) ∧
    Respects (four a).run (threePlus a).run forget := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
  rintro v ⟨x,y⟩
  change forget (x+a v,y+a v) = Option.map (· + a v) (forget (x,y))
  by_cases h : x = y <;> simp [forget,h]

theorem sizes (a : V I →+ B) :
    count (duo a false) = 4 ∧ count (duo a true) = 3 ∧
    ∑ i, count (duo a i) = 7 := by
  have h : count (duo a false) = 4 := by
    change Fintype.card (B × B) = 4
    simp [B,ZMod.card]
  have k : count (duo a true) = 3 := by
    change Fintype.card (Option B) = 3
    simp [B,ZMod.card]
  exact ⟨h,k,by rw [Fintype.sum_bool,k,h]⟩

variable {a : V I →+ B} {U : Answers (duo a) J}

/-- All that is asked of the added answers: naturality on the catalogue and compatibility with the
two projections of the four-state object and with the map erasing the anti-diagonal. -/
structure ThreeMaps (s : C (single a)) (F : Family C J) (U : Answers (duo a) J) : Prop where
  base : Natural C F
  first : Comm (U false) (F _ s) (Prod.fst : B × B → B)
  second : Comm (U false) (F _ s) (Prod.snd : B × B → B)
  erase : Comm (U false) (U true) forget

theorem toThreeMaps (s : C (single a)) (e : Together (duo a) F U) : ThreeMaps s F U :=
  ⟨e.base,(e.each false).out _ s _ (maps a).1,(e.each false).out _ s _ (maps a).2.1,
    e.across false true _ (maps a).2.2⟩

theorem coordinates {s : C (single a)} (e : ThreeMaps s F U) (x : J → B × B) :
    U false x = (F _ s (fun j => (x j).1),F _ s (fun j => (x j).2)) :=
  Prod.ext (e.first x) (e.second x)

theorem reduction {s : C (single a)} (e : ThreeMaps s F U) (x : J → B × B) :
    forget (U false x) = U true (fun j => forget (x j)) :=
  e.erase x

theorem identified (s : C (single a)) {U' : Answers (duo a) J}
    (e : ThreeMaps s F U) (e' : ThreeMaps s F U') : U = U' := by
  have first : U false = U' false := funext fun x =>
    (coordinates e x).trans (coordinates e' x).symm
  funext i x
  cases i
  · exact congrFun first x
  · let z : J → B × B := fun j => liftBack (x j)
    have lift : (fun j => forget (z j)) = x := funext fun j => restore (x j)
    have h := reduction e z
    have h' := reduction e' z
    rw [first,lift] at h
    rw [lift] at h'
    exact h.symm.trans h'

theorem switch (x y : J → B) (sep : ∀ j, x j = 0 ∨ y j = 0) :
    (fun j => forget (0,x j + y j)) = fun j => forget (x j,y j) := by
  funext j
  by_cases h : x j = y j
  · have e := sep j
    rw [h,or_self] at e
    rw [h,e,zero_add]
  · have ne : 0 ≠ x j + y j := by
      intro q
      have v := congrArg (fun z => z + y j) q
      simp only [zero_add,add_assoc,twice,add_zero] at v
      exact h v.symm
    simp [forget,h,ne]

theorem only_one (s : C (single a)) (e : ThreeMaps s F U) {S : Finset J} {d : B}
    (law : ∀ x : J → B, F _ s x = d + ∑ j ∈ S, x j) : S.card ≤ 1 := by
  classical
  by_contra! h
  obtain ⟨i,hi,k,hk,diff⟩ := one_lt_card.mp h
  have sep (j : J) : delta i j = 0 ∨ delta k j = 0 := by
    by_cases q : j = i
    · exact Or.inr (by simp [delta,q,diff])
    · exact Or.inl (by simp [delta,q])
  let r : J → B × B := fun j => (0,delta i j + delta k j)
  let t : J → B × B := fun j => (delta i j,delta k j)
  have f : (fun j => forget (r j)) = fun j => forget (t j) :=
    switch (delta i) (delta k) sep
  have g : forget (U false r) = forget (U false t) := by
    rw [reduction e,reduction e,f]
  have read (j : J) (p : j ∈ S) : ∑ l ∈ S, delta j l = 1 := by
    simp [delta,p]
  rw [coordinates e,coordinates e] at g
  simp only [r,t,law,sum_add_distrib,read i hi,read k hk,twice,sum_const_zero,add_zero] at g
  simp [forget] at g

/-- Three maps suffice: answers compatible with them choose one input and translate it. -/
theorem three_maps_suffice [Nontrivial I] [Fintype J] (P : Panel C) (s : C (single a)) :
    ThreeMaps s F U ↔ Selects (duo a) F U := by
  refine ⟨?_,fun sel => toThreeMaps s (always sel)⟩
  intro e
  obtain ⟨S,v,odd,h⟩ := normal P e.base
  have le := only_one s e (S := S) (d := a v) (fun x => congrFun (h _ s) x)
  rw [Nat.odd_iff] at odd
  obtain ⟨j,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  have p : ∀ T t (x : J → T.X), F T t x = step T v (x j) := by
    intro T t x
    rw [h]
    simp [affine,step,add_comm]
  let U' : Answers (duo a) J := fun i x => (duo a i).run v (x j)
  have e' : ThreeMaps s F U' := toThreeMaps s (always ⟨j,v,p,fun _ _ => rfl⟩)
  have u := identified s e e'
  exact ⟨j,v,p,fun i x => congrFun (congrFun u i) x⟩

theorem upper [Nontrivial I] [Fintype J] (P : Panel C) (s : C (single a)) :
    Together (duo a) F U ↔ Selects (duo a) F U :=
  ⟨fun e => (three_maps_suffice P s).mp (toThreeMaps s e),always⟩

/-- Control: without the map erasing the anti-diagonal, naturality on the catalogue and the two
projections do not exclude the ternary sum. -/
theorem erase_needed [Nontrivial I] (P : Panel C) (s : C (single a)) :
    ∃ (F : Family C (Fin 3)) (U : Answers (duo a) (Fin 3)), Natural C F ∧
      Comm (U false) (F _ s) (Prod.fst : B × B → B) ∧
      Comm (U false) (F _ s) (Prod.snd : B × B → B) ∧ ¬ Selects (duo a) F U := by
  let G : Op (Fin 3) (B × B) := fun x => ∑ j, x j
  let H : Op (Fin 3) (Option B) := fun x => x 0
  refine ⟨fun T _ => affine univ 0 T,fun i => match i with
    | false => G
    | true => H, (Aridades.three P 0).1, ?_, ?_, ?_⟩
  · intro (x : Fin 3 → B × B)
    change (∑ j, x j).1 = affine univ (0 : V I) (single a) (fun j => (x j).1)
    simp only [affine,map_zero,zero_add]
    exact map_sum (AddMonoidHom.fst B B) x univ
  · intro (x : Fin 3 → B × B)
    change (∑ j, x j).2 = affine univ (0 : V I) (single a) (fun j => (x j).2)
    simp only [affine,map_zero,zero_add]
    exact map_sum (AddMonoidHom.snd B B) x univ
  · rintro ⟨j,w,h,_⟩
    refine (Aridades.three P 0).2 ⟨j,w,fun T t x => ?_⟩
    exact (h T t x).trans (add_comm _ _)

theorem blocks [Nontrivial I] (P : Panel C) (s : C (single a)) : Forces C (duo a) :=
  fun _ _ _ _ => (upper P s).mp

/- A cardinality fact for the lower bound. Two distinct orbits without fixed points in the source need at
least four states. -/
variable {m : V I → X → X} {n : V I → Y → Y}
variable {x y z : X} {f : X → Y}

theorem four_needed [Fintype X] (a : Action m)
    (sep : ¬ Linked m x y) (nx : ¬ Fixed m x) (ny : ¬ Fixed m y) :
    4 ≤ Fintype.card X := by
  classical
  obtain ⟨u,hu,xu⟩ := other nx
  obtain ⟨v,hv,yv⟩ := other ny
  have ne {i k : X} (l : Linked m x i) (q : Linked m y k) : i ≠ k := by
    rintro rfl
    exact sep (chain a l (rev a q))
  have xy := ne (again a x) (again a y)
  have xv := ne (again a x) hv
  have uy := ne hu (again a y)
  have uv := ne hu hv
  have bound := card_le_univ ({x,u,y,v} : Finset X)
  simpa [card_insert_of_notMem,xu,xy,xv,uy,uv,yv] using bound

/-- When every four-state source has at least one fixed point, the operation of the one-object bound works
for all arrows of the family. -/
theorem small_source [Fintype X] (small : Fintype.card X ≤ 4) (a : Action m)
    (noLarge : Live m → Fintype.card X ≤ 3) (b : Action n) (h : Respects m n f)
    (x y z : X) : f (ternary m x y z) = ternary n (f x) (f y) (f z) := by
  by_cases t : Touches m x y z
  · rw [on_fixed a t,on_fixed b (touches_map h t)]
  have nx : ¬ Fixed m x := fun p => t (Or.inl p)
  have ny : ¬ Fixed m y := fun p => t (Or.inr (Or.inl p))
  have nz : ¬ Fixed m z := fun p => t (Or.inr (Or.inr p))
  have link {w : X} (nw : ¬ Fixed m w) : Linked m x w := by
    by_contra sep
    have hi := four_needed a sep nx nw
    have lo := noLarge (full small a sep nx nw).1
    omega
  exact orbit_map a b h (link ny) (link nz)

def Rigid (m : V I → X → X) : Prop := ∀ x, Fixed m x

/-- At most two states and a fixed point force the trivial action. -/
theorem all_fixed [Fintype X] (small : Fintype.card X ≤ 2) (a : Action m)
    (nl : ¬ Live m) : Rigid m := by
  classical
  obtain ⟨u,nfu⟩ := not_forall.mp nl
  have fu : Fixed m u := not_not.mp nfu
  intro x
  by_contra nx
  obtain ⟨v,hv,xv⟩ := other nx
  have ux : u ≠ x := fun e => nx (e ▸ fu)
  have uv : u ≠ v := by
    rintro rfl
    exact ux (fixed_single fu (rev a hv))
  have count := (card_le_univ ({u,x,v} : Finset X)).trans small
  simp [card_insert_of_notMem,ux,uv,xv] at count

/-- This rule is only used on a domain of at most two points. -/
noncomputable def minor (x y z : X) : X := by
  classical
  exact if x = y then z else if x = z then y else x

theorem repeated (x y : X) :
    minor x x y = y ∧ minor x y x = y ∧ minor y x x = y := by
  by_cases e : x = y
  · simp [minor,e]
  · simp [minor,e,Ne.symm e]

theorem minor_map [Fintype X] (small : Fintype.card X ≤ 2)
    (f : X → Y) (x y z : X) : f (minor x y z) = minor (f x) (f y) (f z) := by
  classical
  by_cases e : x = y
  · rw [e,(repeated _ _).1,(repeated _ _).1]
  by_cases q : x = z
  · rw [q,(repeated _ _).2.1,(repeated _ _).2.1]
  by_cases r : y = z
  · rw [r,(repeated _ _).2.2,(repeated _ _).2.2]
  have count := (card_le_univ ({x,y,z} : Finset X)).trans small
  simp [card_insert_of_notMem,e,q,r] at count

noncomputable def minorOp (X : Type) : Op (Fin 3) X := fun s => minor (s 0) (s 1) (s 2)

theorem constant_orbit (h : Respects m n f) (p : Rigid n)
    (l : Linked m x y) : f x = f y :=
  fixed_single (p _) (link_map h l)

theorem twist_constant (h : Respects m n f) (p : Rigid n)
    (pz : PairAt m z) (x y : X) : f (twist m x y z) = f z := by
  classical
  have pair := pz
  obtain ⟨u,l,ne,_⟩ := pz
  by_cases q : x = y
  · simp [twist,q]
  · rw [twist,ite_eq_right q,flip_eq pair l ne]
    exact (constant_orbit h p l).symm

theorem mixed (a : Action m) (src : Live m) (h : Respects m n f)
    (rigid : Rigid n) (pz : PairAt m z) (l : Linked m x y) :
    f (ternary m x y z) = minor (f x) (f y) (f z) ∧
    f (ternary m x z y) = minor (f x) (f z) (f y) ∧
    f (ternary m z x y) = minor (f z) (f x) (f y) := by
  obtain ⟨u,v,w⟩ := order a src pz l
  have e := twist_constant h rigid pz x y
  rw [u,v,w,e,constant_orbit h rigid l]
  exact ⟨(repeated _ _).1.symm,(repeated _ _).2.1.symm,(repeated _ _).2.2.symm⟩

theorem from_live [Fintype X] (small : Fintype.card X ≤ 4) (a : Action m)
    (src : Live m) (h : Respects m n f) (rigid : Rigid n) (x y z : X) :
    f (ternary m x y z) = minor (f x) (f y) (f z) := by
  by_cases l : Linked m x y
  · by_cases q : Linked m x z
    · have eq := constant_orbit h rigid l
      obtain ⟨u,go⟩ := l
      rw [on_orbit a go q,h,rigid _,eq,(repeated _ _).1]
    have pz := (two_pairs small a q (src _) (src _)).2.2
    exact (mixed a src h rigid pz l).1
  obtain ⟨_,px,py⟩ := two_pairs small a l (src _) (src _)
  rcases (full small a l (src _) (src _)).2.2 z with q|q
  · exact (mixed a src h rigid py q).2.1
  · exact (mixed a src h rigid px q).2.2

abbrev triple (C : SetOf I) (v : V I) : Family C (Fin 3) := fun T _ => affine univ v T

theorem fixed_extra [Nontrivial I] [Fintype X] (P : Panel C) (v : V I)
    (small : Fintype.card X ≤ 2) (p : Rigid m) :
    CincoEstados.Extra (triple C v) m (minorOp X) := by
  refine ⟨(three P v).1,?_,?_,?_⟩
  · intro T t g hg s
    have tr := step_trans T (P.trans _ t)
    have h (x y : T.X) : g x = g y := constant_orbit hg p (tr x y)
    change g (triple C v T t s) = minor (g (s 0)) (g (s 1)) (g (s 2))
    rw [h (s 0) (s 1),(repeated _ _).1]
    exact h _ _
  · intro T t g hg s
    have sub := trans_small (step_trans T (P.trans _ t)) (fixed_map hg (p (s 0)))
    exact sub.elim _ _
  · intro g _ s
    exact minor_map small g _ _ _

noncomputable def adjusted (d : Device I) (v : V I) : Op (Fin 3) d.X := by
  classical
  exact if Live d.run then answer d.run v else minorOp d.X

def Allowed (d : Device I) : Prop := Live d.run ∨ count d ≤ 2

theorem adjusted_each [Nontrivial I] (P : Panel C) (v : V I) (d : Device I)
    (sm : count d ≤ 4) (ok : Allowed d) :
    CincoEstados.Extra (triple C v) d.run (adjusted d v) := by
  classical
  by_cases live : Live d.run
  · rw [adjusted,ite_eq_left live]
    exact four_states P sm d.law v
  · rw [adjusted,ite_eq_right live]
    have two := ok.resolve_left live
    exact fixed_extra P v two (all_fixed two d.law live)

theorem adjusted_maps (v : V I) (d e : Device I)
    (sm : count d ≤ 4) (ok : Allowed d) (ok' : Allowed e)
    (g : d.X → e.X) (hg : Respects d.run e.run g) :
    Comm (adjusted d v) (adjusted e v) g := by
  classical
  unfold adjusted
  by_cases se : Live e.run
  · have sd : Live d.run := fun x p => se _ (fixed_map hg p)
    rw [ite_eq_left sd,ite_eq_left se]
    exact transfer hg v (maintain sm d.law e.law hg (fun _ => Or.inl se))
  rw [ite_eq_right se]
  by_cases sd : Live d.run
  · rw [ite_eq_left sd]
    have fix := all_fixed (ok'.resolve_left se) e.law se
    intro x
    change g (d.run v (ternary d.run (x 0) (x 1) (x 2))) =
      minor (g (x 0)) (g (x 1)) (g (x 2))
    rw [hg,fix _,from_live sm d.law sd hg fix]
  rw [ite_eq_right sd]
  exact fun x => minor_map (ok.resolve_left sd) g (x 0) (x 1) (x 2)

theorem all_small [Nontrivial I] (P : Panel C) (v : V I)
    (sm : ∀ i, count (D i) ≤ 4)
    (ok : ∀ i, Live (D i).run → count (D i) ≤ 3) :
    Together D (triple C v) (fun i => answer (D i).run v) := by
  refine ⟨(three P v).1,fun i => four_states P (sm i) (D i).law v,?_⟩
  intro i k g hg
  exact transfer hg v (small_source (sm i) (D i).law (ok i) (D k).law hg)

/-- It suffices to bound the total size of two distinct objects. The index of the family is not assumed
finite. -/
theorem six [Nontrivial I] (P : Panel C) (v : V I)
    (sm : ∀ i, count (D i) ≤ 4)
    (budget : ∀ i k, i ≠ k → count (D i) + count (D k) ≤ 6) :
    ∃ G, Together D (triple C v) G := by
  by_cases big : ∃ i, 4 ≤ count (D i) ∧ Live (D i).run
  · obtain ⟨i,hi,live⟩ := big
    have ok (k) : Allowed (D k) := by
      by_cases eq : i = k
      · exact Or.inl (eq ▸ live)
      · have hk := budget i k eq
        exact Or.inr (by omega)
    exact ⟨fun i => adjusted (D i) v,(three P v).1,
      fun i => adjusted_each P v _ (sm i) (ok i),
      fun i k => adjusted_maps v _ _ (sm i) (ok i) (ok k)⟩
  · have ok (i) (p : Live (D i).run) : count (D i) ≤ 3 := by
      by_contra! lt
      exact big ⟨i,by omega,p⟩
    exact ⟨_,all_small P v sm ok⟩

theorem no_mixture [Nontrivial I] (P : Panel C) (good : Forces C D) (v : V I) :
    ¬ ∃ G, Together D (triple C v) G := by
  rintro ⟨U,e⟩
  obtain ⟨j,w,p,_⟩ := good (Fin 3) _ _ e
  exact (three P v).2 ⟨j,w,fun T t x => (p T t x).trans (add_comm _ _)⟩

theorem four_required [Nontrivial I] (P : Panel C) (good : Forces C D) :
    ∃ i, 4 ≤ count (D i) := by
  by_contra! small
  have sm (i) : count (D i) ≤ 4 := (small i).le
  have pay (i k) (_ : i ≠ k) : count (D i) + count (D k) ≤ 6 := by
    have hi := small i
    have hk := small k
    omega
  exact no_mixture P good 0 (six P 0 sm pay)

theorem two_required [Nontrivial I] (P : Panel C) (good : Forces C D)
    (sm : ∀ i, count (D i) ≤ 4) :
    ∃ i k, i ≠ k ∧ 7 ≤ count (D i) + count (D k) := by
  by_contra! bad
  exact no_mixture P good 0 (six P 0 sm fun i k ne => Nat.le_of_lt_succ (bad i k ne))

theorem seven_required [Nontrivial I] [Fintype K] (P : Panel C) (good : Forces C D)
    (sm : ∀ i, count (D i) ≤ 4) : 7 ≤ ∑ i, count (D i) := by
  classical
  obtain ⟨i,k,ne,pay⟩ := two_required P good sm
  have h : ∑ j ∈ ({i,k} : Finset K), count (D j) ≤ ∑ j, count (D j) :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (by simpa only [mem_singleton] using ne),sum_singleton] at h
  exact pay.trans h

theorem minimum_seven [Nontrivial I] (P : Panel C) (s : C (single a)) :
    Forces C (duo a) ∧
    (count (duo a false) = 4 ∧ count (duo a true) = 3 ∧ ∑ i, count (duo a i) = 7) ∧
    (∀ (L : Type) (E : L → Device I), Forces C E → ∃ i, 4 ≤ count (E i)) ∧
    ∀ (L : Type) [Fintype L] (E : L → Device I), Forces C E →
      (∀ i, count (E i) ≤ 4) → 7 ≤ ∑ i, count (E i) :=
  ⟨blocks P s,sizes _,fun _ _ => four_required P,fun _ _ _ => seven_required P⟩

end CuatroYTres
