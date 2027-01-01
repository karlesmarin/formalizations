/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.Aridades
public import Formalizations.AccionesFinitas.CincoEstados
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The minimum size of an object excluding the ternary sum

Binary panel as in `Aridades`. A single additional action on an arbitrary set is allowed, with all arrows in
both directions and all its endomorphisms. Below five states every translated sum of three inputs extends
explicitly. This bound is matched with the case of `CincoEstados`. The argument uses orbits and does not
enumerate types of groups. No uniqueness of every extension is claimed, nor is the cost of the initial objects
added.

## Main results

* `on_orbit`: the parallelogram is independent of the chosen displacement.
* `align`: a pair and a third state treated before or after the map.
* `maintain`: transport of the ternary operation in the four-state cases.
* `four_states`: extension to the new object for any number of switches.
* `minimum_five`: the minimum size of an obstruction to the translated ternary sum is five.
-/

@[expose] public section

namespace CuatroEstados

set_option warningAsError true

open Aridades CincoEstados Finset Function

variable {I X Y : Type}

structure Action (m : V I → X → X) : Prop where
  zero : ∀ x, m 0 x = x
  add : ∀ u v x, m u (m v x) = m (u+v) x

def Linked (m : V I → X → X) (x y : X) : Prop := ∃ v, m v x = y
def Fixed (m : V I → X → X) (x : X) : Prop := ∀ v, m v x = x
def Live (m : V I → X → X) : Prop := ∀ x, ¬ Fixed m x
def Transitive (m : V I → X → X) : Prop := ∀ x y, Linked m x y

variable {m : V I → X → X} {n : V I → Y → Y}
variable {x y z : X} {f : X → Y}

theorem again (a : Action m) (x : X) : Linked m x x := ⟨0,a.zero _⟩

theorem swap (a : Action m) (u v : V I) (x : X) : m u (m v x) = m v (m u x) := by
  rw [a.add,add_comm,a.add]

theorem cancel (a : Action m) (u : V I) (x : X) : m u (m u x) = x := by
  have two : u + u = 0 := funext fun _ => twice _
  rw [a.add,two,a.zero]

theorem rev (a : Action m) (h : Linked m x y) : Linked m y x := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨v,cancel a v x⟩

theorem chain (a : Action m) (h : Linked m x y) (k : Linked m y z) : Linked m x z := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨v+u,(a.add _ _ _).symm⟩

theorem other (h : ¬ Fixed m x) : ∃ y, Linked m x y ∧ x ≠ y := by
  obtain ⟨v,hv⟩ := not_forall.mp h
  exact ⟨m v x,⟨v,rfl⟩,Ne.symm hv⟩

theorem link_map (h : Respects m n f) (l : Linked m x y) : Linked n (f x) (f y) := by
  obtain ⟨v,rfl⟩ := l
  exact ⟨v,(h v x).symm⟩

theorem fixed_map (h : Respects m n f) (p : Fixed m x) : Fixed n (f x) :=
  fun v => (h v x).symm.trans (congrArg f (p v))

theorem fixed_single (p : Fixed m x) (l : Linked m x y) : x = y := by
  obtain ⟨v,rfl⟩ := l
  exact (p v).symm

theorem trans_small (t : Transitive m) (p : Fixed m x) : Subsingleton X :=
  ⟨fun y z => (fixed_single p (t x y)).symm.trans (fixed_single p (t x z))⟩

/- Four places taken by two moving pairs. -/
theorem fill [Fintype X] (small : Fintype.card X ≤ 4) (a : Action m)
    {u v : X} (sep : ¬ Linked m x y) (hu : Linked m x u) (hv : Linked m y v)
    (xu : x ≠ u) (yv : y ≠ v) (z : X) :
    z = x ∨ z = u ∨ z = y ∨ z = v := by
  classical
  have ne {i j : X} (l : Linked m x i) (q : Linked m y j) : i ≠ j := by
    rintro rfl
    exact sep (chain a l (rev a q))
  have xy := ne (again a x) (again a y)
  have xv := ne (again a x) hv
  have uy := ne hu (again a y)
  have uv := ne hu hv
  by_contra! h
  have count := card_le_univ ({z,x,u,y,v} : Finset X)
  have bound : ({z,x,u,y,v} : Finset X).card ≤ 4 := count.trans small
  simp [card_insert_of_notMem,h.1,h.2.1,h.2.2.1,h.2.2.2,xu,xy,xv,uy,uv,yv] at bound

/-- The orbit has exactly two points. -/
def PairAt (m : V I → X → X) (x : X) : Prop :=
  ∃ u, Linked m x u ∧ x ≠ u ∧ ∀ z, Linked m x z → z = x ∨ z = u

theorem full [Fintype X] (small : Fintype.card X ≤ 4) (a : Action m)
    (sep : ¬ Linked m x y) (nx : ¬ Fixed m x) (ny : ¬ Fixed m y) :
    Live m ∧ PairAt m x ∧ ∀ z, Linked m x z ∨ Linked m y z := by
  obtain ⟨u,hu,xu⟩ := other nx
  obtain ⟨v,hv,yv⟩ := other ny
  have cover := fill small a sep hu hv xu yv
  refine ⟨?_,⟨u,hu,xu,?_⟩,?_⟩
  · intro z hz
    rcases cover z with rfl | rfl | rfl | rfl
    · exact nx hz
    · exact xu (fixed_single hz (rev a hu)).symm
    · exact ny hz
    · exact yv (fixed_single hz (rev a hv)).symm
  · intro z l
    rcases cover z with e | e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact False.elim (sep (e ▸ l))
    · exact False.elim (sep (chain a (show Linked m x v from e ▸ l) (rev a hv)))
  · intro z
    rcases cover z with rfl | rfl | rfl | rfl
    · exact Or.inl (again a _)
    · exact Or.inl hu
    · exact Or.inr (again a _)
    · exact Or.inr hv

theorem two_pairs [Fintype X] (small : Fintype.card X ≤ 4) (a : Action m)
    (sep : ¬ Linked m x y) (nx : ¬ Fixed m x) (ny : ¬ Fixed m y) :
    Live m ∧ PairAt m x ∧ PairAt m y := by
  have p := full small a sep nx ny
  have q := full small a (fun l => sep (rev a l)) ny nx
  exact ⟨p.1,p.2.1,q.2.1⟩

theorem two_map (h : Respects m n f) (live : Live n) (p : PairAt m x) :
    PairAt n (f x) ∧ ∀ y, Linked m x y → (f x = f y ↔ x = y) := by
  obtain ⟨u,hu,xu,all⟩ := p
  have ne : f x ≠ f u := by
    intro eq
    apply live (f x)
    intro v
    rw [← h]
    rcases all _ ⟨v,rfl⟩ with e|e
    · rw [e]
    · rw [e,eq]
  refine ⟨⟨f u,link_map h hu,ne,?_⟩,?_⟩
  · rintro _ ⟨v,rfl⟩
    rw [← h]
    exact (all _ ⟨v,rfl⟩).imp (congrArg f) (congrArg f)
  · intro y l
    rcases all y l with rfl | rfl
    · exact iff_of_true rfl rfl
    · exact iff_of_false ne xu

noncomputable def flip (m : V I → X → X) (x : X) : X := by
  classical
  exact if h : ¬ Fixed m x then (other h).choose else x

theorem flip_eq (p : PairAt m x) (l : Linked m x y) (ne : x ≠ y) : flip m x = y := by
  classical
  have nf : ¬ Fixed m x := fun q => ne (fixed_single q l)
  obtain ⟨u,_,_,all⟩ := p
  rw [flip,dite_eq_left nf]
  have ok := (other nf).choose_spec
  exact ((all _ ok.1).resolve_left ok.2.symm).trans ((all y l).resolve_left ne.symm).symm

theorem flip_map (h : Respects m n f) (live : Live n) (p : PairAt m x) :
    f (flip m x) = flip n (f x) := by
  have p' := p
  obtain ⟨u,l,ne,_⟩ := p
  have t := two_map h live p'
  rw [flip_eq p' l ne,flip_eq t.1 (link_map h l) (fun e => ne ((t.2 _ l).mp e))]

noncomputable def twist (m : V I → X → X) (x y z : X) : X := by
  classical
  exact if x = y then z else flip m z

def Touches (m : V I → X → X) (x y z : X) : Prop :=
  Fixed m x ∨ Fixed m y ∨ Fixed m z

/-- On a single orbit the parallelogram is used. With a fixed point and distinct orbits the first entry is
kept. The last clause is used when a pair lies in one orbit and the other entry in another. -/
noncomputable def ternary (m : V I → X → X) (x y z : X) : X := by
  classical
  exact if h : Linked m x y ∧ Linked m x z then m h.1.choose z
    else if Touches m x y z then x
    else if Linked m x y then twist m x y z
    else if Linked m x z then twist m x z y
    else twist m y z x

theorem on_orbit (a : Action m) {u : V I} (go : m u x = y) (l : Linked m x z) :
    ternary m x y z = m u z := by
  classical
  have p : Linked m x y ∧ Linked m x z := ⟨⟨u,go⟩,l⟩
  rw [ternary,dite_eq_left p]
  obtain ⟨v,rfl⟩ := l
  rw [swap a,swap a u v,p.1.choose_spec,go]

theorem orbit_map (a : Action m) (b : Action n) (h : Respects m n f)
    (l : Linked m x y) (q : Linked m x z) :
    f (ternary m x y z) = ternary n (f x) (f y) (f z) := by
  obtain ⟨u,go⟩ := l
  rw [on_orbit a go q,on_orbit b ((h u x).symm.trans (congrArg f go)) (link_map h q),h]

theorem on_fixed (a : Action m) (t : Touches m x y z) : ternary m x y z = x := by
  classical
  by_cases g : Linked m x y ∧ Linked m x z
  · have fx : Fixed m x := by
      rcases t with p | p | p
      · exact p
      · exact (fixed_single p (rev a g.1)) ▸ p
      · exact (fixed_single p (rev a g.2)) ▸ p
    have e := fixed_single fx g.1
    rw [← e,on_orbit a (a.zero x) g.2,a.zero,← fixed_single fx g.2]
  · rw [ternary,dite_eq_right g,ite_eq_left t]

theorem touches_map (h : Respects m n f) (t : Touches m x y z) :
    Touches n (f x) (f y) (f z) := by
  rcases t with p | p | p
  · exact Or.inl (fixed_map h p)
  · exact Or.inr (Or.inl (fixed_map h p))
  · exact Or.inr (Or.inr (fixed_map h p))

theorem turn (a : Action m) (pz : PairAt m z) {u : V I} (u₁ : m u x = y)
    (l : Linked m x z) : m u z = twist m x y z := by
  classical
  by_cases e : x = y
  · rw [twist,ite_eq_left e]
    obtain ⟨v,rfl⟩ := l
    rw [swap a,u₁,← e]
  · rw [twist,ite_eq_right e]
    refine (flip_eq pz ⟨u,rfl⟩ ?_).symm
    intro bad
    obtain ⟨v,hv⟩ := rev a l
    apply e
    calc
      x = m v z := hv.symm
      _ = m v (m u z) := congrArg (m v) bad
      _ = m u (m v z) := swap a _ _ _
      _ = y := by rw [hv,u₁]

/-- The three possible positions of the pair, including the case where an arrow has identified the source
orbits. -/
theorem order (a : Action m) (live : Live m) (pz : PairAt m z) (l : Linked m x y) :
    ternary m x y z = twist m x y z ∧ ternary m x z y = twist m x y z ∧
    ternary m z x y = twist m x y z := by
  classical
  by_cases q : Linked m x z
  · obtain ⟨u,hu⟩ := l
    obtain ⟨v,hv⟩ := q
    have eq := turn a pz hu (show Linked m x z from ⟨v,hv⟩)
    have l' : Linked m x y := ⟨u,hu⟩
    have q' : Linked m x z := ⟨v,hv⟩
    have back : m v z = x := by rw [← hv,cancel a]
    have revEq : m v y = m u z := by rw [← hu,swap a, hv]
    exact ⟨(on_orbit a hu q').trans eq,(on_orbit a hv l').trans (revEq.trans eq),
      (on_orbit a back (chain a (rev a q') l')).trans (revEq.trans eq)⟩
  · have zx : ¬ Linked m z x := fun e => q (rev a e)
    have zy : ¬ Linked m z y := fun e => q (chain a l (rev a e))
    simp [ternary,Touches,live x,live y,live z,l,q,zx,zy]

theorem twist_map (h : Respects m n f) (live : Live n) (px : PairAt m x)
    (pz : PairAt m z) (l : Linked m x y) :
    f (twist m x y z) = twist n (f x) (f y) (f z) := by
  classical
  by_cases e : x = y
  · simp [twist,e]
  · have ne := mt ((two_map h live px).2 _ l).mp e
    simp [twist,e,ne,flip_map h live pz]

theorem align (a : Action m) (b : Action n) (h : Respects m n f)
    (src : Live m) (tgt : Live n) (px : PairAt m x) (pz : PairAt m z)
    (l : Linked m x y) :
    f (ternary m x y z) = ternary n (f x) (f y) (f z) ∧
    f (ternary m x z y) = ternary n (f x) (f z) (f y) ∧
    f (ternary m z x y) = ternary n (f z) (f x) (f y) := by
  obtain ⟨u,v,w⟩ := order a src pz l
  obtain ⟨r,s,t⟩ := order b tgt (two_map h tgt pz).1 (link_map h l)
  have e := twist_map h tgt px pz l
  rw [u,v,w,r,s,t]
  exact ⟨e,e,e⟩

theorem maintain [Fintype X] (small : Fintype.card X ≤ 4) (a : Action m)
    (b : Action n) (h : Respects m n f) (ok : Live m → Live n ∨ Subsingleton Y)
    (x y z : X) :
    f (ternary m x y z) = ternary n (f x) (f y) (f z) := by
  by_cases t : Touches m x y z
  · rw [on_fixed a t,on_fixed b (touches_map h t)]
  have nx : ¬ Fixed m x := fun p => t (Or.inl p)
  have ny : ¬ Fixed m y := fun p => t (Or.inr (Or.inl p))
  have nz : ¬ Fixed m z := fun p => t (Or.inr (Or.inr p))
  by_cases l : Linked m x y
  · by_cases q : Linked m x z
    · exact orbit_map a b h l q
    obtain ⟨src,px,pz⟩ := two_pairs small a q nx nz
    rcases ok src with tgt | _
    · exact (align a b h src tgt px pz l).1
    · exact Subsingleton.elim _ _
  obtain ⟨src,px,py⟩ := two_pairs small a l nx ny
  rcases ok src with tgt | _
  · rcases (full small a l nx ny).2.2 z with q|q
    · exact (align a b h src tgt px py q).2.1
    · exact (align a b h src tgt py px q).2.2
  · exact Subsingleton.elim _ _

theorem one_orbit (t : Transitive m) : Live m ∨ Subsingleton X := by
  by_cases h : Live m
  · exact Or.inl h
  · obtain ⟨x,p⟩ := not_forall.mp h
    exact Or.inr (trans_small t (not_not.mp p))

theorem step_action (T : Obj I) : Action (step T) := by
  constructor
  · simp [step]
  · intro u v x
    simp only [step,map_add]
    abel

theorem step_trans (T : Obj I) (surj : Surjective T.e) : Transitive (step T) := by
  intro x y
  obtain ⟨v,hv⟩ := surj (y - x)
  exact ⟨v,by rw [step,hv]; abel⟩

noncomputable def answer (m : V I → X → X) (v : V I) : Op (Fin 3) X :=
  fun x => m v (ternary m (x 0) (x 1) (x 2))

theorem transfer (h : Respects m n f) (v : V I)
    (p : ∀ x y z, f (ternary m x y z) = ternary n (f x) (f y) (f z)) :
    Comm (answer m v) (answer n v) f := by
  intro x
  simp only [answer,h v,p]

theorem on_panel (T : Obj I) (surj : Surjective T.e) (v : V I) :
    answer (step T) v = affine (univ : Finset (Fin 3)) v T := by
  funext x
  have t := step_trans T surj
  obtain ⟨u,hu⟩ := t (x 0) (x 1)
  have e : T.e u = x 1 - x 0 := by
    change x 0 + T.e u = x 1 at hu
    rw [← hu]
    abel
  have hx : x 0 = -x 0 := eq_neg_of_add_eq_zero_left (T.two _)
  rw [answer,on_orbit (step_action T) hu (t _ _)]
  simp only [affine,step,e,Fin.sum_univ_three]
  rw [sub_eq_add_neg,← hx]
  abel

variable {C : SetOf I}

theorem four_states [Nontrivial I] [Fintype X]
    (P : Panel C) (small : Fintype.card X ≤ 4) (a : Action m) (v : V I) :
    let F₃ : Family C (Fin 3) := fun T _ => affine univ v T
    Extra F₃ m (answer m v) := by
  intro F₃
  have eq (T : Obj I) (t : C T) : F₃ T t = answer (step T) v :=
    (on_panel T (P.trans _ t) v).symm
  refine ⟨(three P v).1,?_,?_,?_⟩
  · intro T t g hg
    rw [eq T t]
    have tr := step_trans T (P.trans _ t)
    exact transfer hg v (fun _ _ _ => orbit_map (step_action T) a hg (tr _ _) (tr _ _))
  · intro T t g hg
    rw [eq T t]
    exact transfer hg v (maintain small a (step_action T) hg
      (fun _ => one_orbit (step_trans T (P.trans _ t))))
  · intro g hg
    exact transfer hg v (maintain small a a hg Or.inl)

/-- The size of a single additional object is measured. All its endomorphisms and all its arrows with the
transitive panel are admitted. -/
theorem minimum_five [Nontrivial I] (P : Panel C) {a : V I →+ B}
    (s : C (single a)) (v : V I) :
    let F₃ : Family C (Fin 3) := fun T _ => affine univ v T
    Natural C F₃ ∧
    (¬ ∃ j w, ∀ T t (x : Fin 3 → T.X), F₃ T t x = T.e w + x j) ∧
    (Fintype.card W = 5 ∧ Action (act a) ∧ ¬ ∃ G, Extra F₃ (act a) G) ∧
    ∀ (Z : Type) [Fintype Z] (r : V I → Z → Z), Action r →
      (¬ ∃ G, Extra F₃ r G) → 5 ≤ Fintype.card Z := by
  intro F₃
  refine ⟨(three P v).1,(three P v).2,⟨size,⟨(action a).1,(action a).2⟩,
    (blocks_three P s v).2⟩,?_⟩
  intro Z _ r hr block
  by_contra! less
  exact block ⟨answer r v,four_states P (by omega) hr v⟩

end CuatroEstados
