/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.SegmentosCerrados
public import Mathlib.Data.Fintype.Prod

/-!
# The question that separates one turn from rest

We use the conditions for abstract circles of Caramello (2018), p. 307. Nine of them suffice to recognise the
null segment through a continuation. With the whole theory one obtains a criterion for any additional
reading. Two models representing points and segments are checked, as well as the failure of a complement to
be preserved by all homomorphisms. The semantics checked is set-theoretic; the categorical interpretation and
the application to coverings need further arguments.

## Main results

* `glue`: gluing follows from rotation and endpoints.
* `continue_iff_null`: a full turn can be appended exactly to the null segment.
* `criterion`: how much information is needed besides the endpoints.
* `distinguish`: the continuation test separates the two loops.
* `one_free`: the one-point circle and the choice of a point.
* `two_model`: a model with two points and six intervals.
* `two_free`: one homomorphism from that model for each chosen segment.
* `no_complement`: no complementary predicate is preserved forwards.
* `no_reading`: an invariant reading in a fixed set is constant.
-/

@[expose] public section

namespace Continuar

open SegmentosCerrados

variable {P S Q T : Type}

/-- The fragment needed for the continuation criterion. It assumes neither existence of segments between
points nor trichotomy of segments. -/
structure Core (C : Data P S) : Prop where
  invol : ∀ a, C.rev (C.rev a) = a
  reverse : ∀ a, C.src (C.rev a) = C.tgt a
  ends : ∀ x, C.src (C.z x) = x ∧ C.tgt (C.z x) = x
  opposite : ∀ x, C.rev (C.z x) = C.full x
  single : ∀ a b c d, C.cat a b c → C.cat a b d → c = d
  outer : ∀ a b c, C.cat a b c → C.src c = C.src a ∧ C.tgt c = C.tgt b
  rotate : ∀ a b c, C.cat a b c → C.cat (C.rev c) a (C.rev b)
  to_zero : ∀ a b x, C.cat a b (C.z x) → a = C.z x
  left : ∀ a x, C.src a = x → C.cat (C.z x) a a

def Can (C : Data P S) (a : S) : Prop := ∃ c, C.cat a (C.full (C.tgt a)) c

variable {C : Data P S} {D : Data Q T}

theorem core (h : Laws C) : Core C := ⟨h.invol,h.reverse,h.ends,h.opposite,h.single,
  h.outer,h.rotate,h.to_zero,h.left⟩

section
variable (h : Core C)
include h

theorem rev_end (a : S) : C.tgt (C.rev a) = C.src a :=
  (h.reverse (C.rev a)).symm.trans (congrArg C.src (h.invol a))

theorem rev_full (x : P) : C.rev (C.full x) = C.z x := by
  rw [← h.opposite,h.invol]

theorem full_start (x : P) : C.src (C.full x) = x := by
  rw [← h.opposite,h.reverse,(h.ends x).2]

theorem full_end (x : P) : C.tgt (C.full x) = x := by
  rw [← h.opposite,rev_end h,(h.ends x).1]

theorem glue {a b c : S} (p : C.cat a b c) : C.tgt a = C.src b :=
  ((h.outer _ _ _ (h.rotate _ _ _ p)).2.symm).trans (rev_end h b)

theorem right_unit (a : S) : C.cat a (C.z (C.tgt a)) a := by
  have t := h.rotate _ _ _ (h.left (C.rev a) (C.tgt a) (h.reverse _))
  rwa [h.invol] at t

theorem complete (a : S) : C.cat a (C.rev a) (C.full (C.src a)) := by
  have t := h.rotate _ _ _ (right_unit h (C.rev a))
  rwa [h.invol,rev_end h,h.opposite] at t

theorem null_can (x : P) : Can C (C.z x) := by
  unfold Can
  rw [(h.ends x).2]
  exact ⟨C.full x,h.left _ _ (full_start h _)⟩

theorem can_null {a : S} (p : Can C a) : a = C.z (C.src a) := by
  obtain ⟨c,q⟩ := p
  have r := h.rotate _ _ _ q
  rw [rev_full h] at r
  have z := h.to_zero _ _ _ r
  rw [z] at r
  have start : C.src a = C.tgt a := (glue h r).symm.trans (h.ends _).2
  rw [start]
  exact h.single _ _ _ _ (h.left _ _ start) r

theorem continue_iff_null (a : S) : Can C a ↔ a = C.z (C.src a) :=
  ⟨can_null h,fun eq => eq.symm ▸ null_can h (C.src a)⟩

theorem precise (a c : S) :
    C.cat a (C.full (C.tgt a)) c ↔ a = C.z (C.src a) ∧ c = C.full (C.tgt a) := by
  constructor
  · intro p
    have z := can_null h ⟨_,p⟩
    refine ⟨z,h.single _ _ _ _ p ?_⟩
    have loop : C.tgt a = C.src a := (congrArg C.tgt z).trans (h.ends _).2
    rw [loop]
    have unit := h.left _ _ (full_start h (C.src a))
    rwa [← z] at unit
  · rintro ⟨z,rfl⟩
    have loop : C.tgt a = C.src a := (congrArg C.tgt z).trans (h.ends _).2
    rw [loop]
    have unit := h.left _ _ (full_start h (C.src a))
    rwa [← z] at unit
end

theorem full_cannot (h : Laws C) (x : P) : ¬ Can C (C.full x) := by
  intro p
  have e := can_null (core h) p
  rw [full_start (core h)] at e
  exact h.distinct x e.symm

/-- The additional information only has to separate the two loops at each point. Different values at
different points are not required. -/
def Separates (C : Data P S) {A : Sort*} (q : S → A) : Prop :=
  ∀ a b, C.src a = C.src b → C.tgt a = C.tgt b → q a = q b → a = b

theorem criterion (h : Laws C) {A : Sort*} (q : S → A) :
    Separates C q ↔ ∀ x, q (C.z x) ≠ q (C.full x) := by
  constructor
  · intro test x e
    exact h.distinct x (test _ _ ((h.ends x).1.trans (full_ends h x).1.symm)
      ((h.ends x).2.trans (full_ends h x).2.symm) e)
  intro ne a b s t eq
  rcases alternatives h s t with e | ⟨u,v⟩ | ⟨u,v⟩
  · exact e
  · rw [u,v] at eq
    exact False.elim (ne _ eq)
  · rw [u,v] at eq
    exact False.elim (ne _ eq.symm)

theorem distinguish (h : Laws C) (a b : S) :
    a = b ↔ C.src a = C.src b ∧ C.tgt a = C.tgt b ∧ (Can C a ↔ Can C b) := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,Iff.rfl⟩
  rintro ⟨s,t,eq⟩
  rcases alternatives h s t with e | ⟨u,v⟩ | ⟨u,v⟩
  · exact e
  · rw [u,v] at eq
    exact False.elim (full_cannot h _ (eq.mp (null_can (core h) _)))
  · rw [u,v] at eq
    exact False.elim (full_cannot h _ (eq.mpr (null_can (core h) _)))

theorem loop_decision (h : Laws C) {a : S} (e : C.src a = C.tgt a) :
    Can C a ∨ ¬ Can C a := by
  rcases h.loops _ a rfl e.symm with p|p
  · exact Or.inl ((continue_iff_null (core h) _).mpr p)
  · rw [p]
    exact Or.inr (full_cannot h _)

/-- The maps preserve the five function symbols and send every valid triple to a valid triple. Reflection
is not assumed. -/
structure Hom (C : Data P S) (D : Data Q T) where
  pt : P → Q
  seg : S → T
  z : ∀ x, seg (C.z x) = D.z (pt x)
  full : ∀ x, seg (C.full x) = D.full (pt x)
  src : ∀ a, D.src (seg a) = pt (C.src a)
  tgt : ∀ a, D.tgt (seg a) = pt (C.tgt a)
  rev : ∀ a, seg (C.rev a) = D.rev (seg a)
  cat : ∀ a b c, C.cat a b c → D.cat (seg a) (seg b) (seg c)

theorem forward (f : Hom C D) {a : S} (p : Can C a) : Can D (f.seg a) := by
  obtain ⟨c,q⟩ := p
  have v := f.cat _ _ _ q
  rw [f.full,← f.tgt] at v
  exact ⟨_,v⟩

theorem hom_ext {f g : Hom C D} (p : ∀ x, f.pt x = g.pt x)
    (s : ∀ a, f.seg a = g.seg a) : f = g := by
  cases f
  cases g
  simp only [Hom.mk.injEq]
  exact ⟨funext p,funext s⟩

/-- The one-point circle represents the choice of a target point. -/
def fromOne (h : Core C) (x : P) : Hom one C where
  pt _ := x
  seg a := if a then C.full x else C.z x
  z _ := rfl
  full _ := rfl
  src a := by
    cases a
    · exact (h.ends x).1
    · exact full_start h _
  tgt a := by
    cases a
    · exact (h.ends x).2
    · exact full_end h _
  rev a := by
    cases a
    · exact (h.opposite _).symm
    · exact (rev_full h _).symm
  cat a b c := by
    have choices : ∀ u v w, one.cat u v w →
        (u = false ∧ v = w) ∨ (u = true ∧ v = false ∧ w = true) := by
      unfold one
      decide +kernel
    intro q
    rcases choices _ _ _ q with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · cases b
      · exact h.left _ _ (h.ends x).1
      · exact h.left _ _ (full_start h x)
    · have r := right_unit h (C.full x)
      rw [full_end h] at r
      exact r

theorem one_free (h : Core C) (x : P) : ∃! f : Hom one C, f.pt () = x := by
  refine ⟨fromOne h x,rfl,?_⟩
  intro f p
  apply hom_ext
  · intro y
    cases y
    exact p
  · intro a
    cases a
    · exact (f.z ()).trans (congrArg C.z p)
    · exact (f.full ()).trans (congrArg C.full p)

/-- Six segments. Those of length one change point. -/
abbrev Edge := Bool × Fin 3

def terminal (a : Edge) : Bool := if a.2 = 1 then !a.1 else a.1

def two : Data Bool Edge where
  z x := (x,0)
  full x := (x,2)
  src := Prod.fst
  tgt := terminal
  rev a := (terminal a,2-a.2)
  cat a b c := terminal a = b.1 ∧ a.1 = c.1 ∧ a.2.val + b.2.val = c.2.val

def generator : Edge := (false,1)

set_option maxHeartbeats 2000000 in
theorem two_model : Laws two := by
  constructor
  · exact ⟨false,rfl⟩
  · intro x y
    cases x <;> cases y
    · exact ⟨(false,0),rfl,rfl⟩
    · exact ⟨(false,1),rfl,rfl⟩
    · exact ⟨(true,1),rfl,rfl⟩
    · exact ⟨(true,0),rfl,rfl⟩
  · unfold two
    decide +kernel
  · unfold two
    decide +kernel
  · exact fun _ => rfl
  · unfold two
    decide +kernel
  · unfold two
    decide +kernel
  · unfold two
    decide +kernel
  · unfold two
    decide +kernel
  · unfold two
    decide +kernel
  · unfold two
    decide +kernel
  · unfold two
    decide +kernel
  · unfold two
    decide +kernel
  · unfold two
    decide +kernel
  · unfold two
    decide +kernel

theorem two_triples : ∀ a b c, two.cat a b c →
    (a = two.z (two.src b) ∧ c = b) ∨
    (b = two.z (two.tgt a) ∧ c = a) ∨
    (b = two.rev a ∧ c = two.full (two.src a)) := by
  unfold two
  decide +kernel

theorem two_names : ∀ b : Edge,
    b = generator ∨ b = two.rev generator ∨
    b = two.z (two.src b) ∨ b = two.full (two.src b) := by
  unfold two
  decide +kernel

theorem generator_open : two.src generator ≠ two.tgt generator := by
  decide +kernel

def points (C : Data P S) (a : S) (b : Bool) : P := if b then C.tgt a else C.src a

def arrows (C : Data P S) (a : S) (b : Edge) : S :=
  if b.2 = 0 then C.z (points C a b.1)
  else if b.2 = 1 then (if b.1 then C.rev a else a)
  else C.full (points C a b.1)

theorem ends_two (h : Core C) (a : S) (b : Edge) :
    C.src (arrows C a b) = points C a (two.src b) ∧
    C.tgt (arrows C a b) = points C a (two.tgt b) ∧
    arrows C a (two.rev b) = C.rev (arrows C a b) := by
  rcases b with ⟨x,l⟩
  have ls : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide +kernel
  cases x <;> rcases ls l with rfl|rfl|rfl
  · exact ⟨(h.ends _).1,(h.ends _).2,(h.opposite _).symm⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨full_start h _,full_end h _,(rev_full h _).symm⟩
  · exact ⟨(h.ends _).1,(h.ends _).2,(h.opposite _).symm⟩
  · exact ⟨h.reverse _,rev_end h _,(h.invol _).symm⟩
  · exact ⟨full_start h _,full_end h _,(rev_full h _).symm⟩

def fromTwo (h : Core C) (a : S) : Hom two C where
  pt := points C a
  seg := arrows C a
  z _ := rfl
  full _ := rfl
  src b := (ends_two h a b).1
  tgt b := (ends_two h a b).2.1
  rev b := (ends_two h a b).2.2
  cat x y z p := by
    rcases two_triples _ _ _ p with ⟨hx,hz⟩ | ⟨hy,hz⟩ | ⟨hy,hz⟩
    · rw [hz,hx]
      exact h.left _ _ (ends_two h a y).1
    · rw [hz,hy]
      have v := right_unit h (arrows C a x)
      rw [(ends_two h a x).2.1] at v
      exact v
    · rw [hz,hy]
      have v := complete h (arrows C a x)
      rw [(ends_two h a x).1,← (ends_two h a x).2.2] at v
      exact v

theorem two_free (h : Core C) (a : S) : ∃! f : Hom two C, f.seg generator = a := by
  refine ⟨fromTwo h a,rfl,?_⟩
  intro f fa
  have start := f.src generator
  have stop := f.tgt generator
  rw [fa] at start stop
  have pts : ∀ b, f.pt b = (fromTwo h a).pt b := by
    intro b
    cases b
    · exact start.symm
    · exact stop.symm
  apply hom_ext pts
  intro b
  rcases two_names b with e|e|e|e
  · rw [e]
    exact fa
  · rw [e,f.rev,fa,(fromTwo h a).rev]
    rfl
  · rw [e,f.z,(fromTwo h a).z,pts]
  · rw [e,f.full,(fromTwo h a).full,pts]

theorem open_cannot : ¬ Can two generator := by
  intro p
  have e := can_null (core two_model) p
  exact generator_open ((two_model.ends _).2.symm.trans (congrArg two.tgt e.symm))

theorem collapse :
    (¬ Can two generator) ∧ ∃ f g : Hom two one,
      f.seg generator = one.z () ∧ g.seg generator = one.full () ∧
      Can one (f.seg generator) ∧ ¬ Can one (g.seg generator) :=
  ⟨open_cannot,fromTwo (core one_model) false,fromTwo (core one_model) true,
    rfl,rfl,null_can (core one_model) (),full_cannot one_model ()⟩

/-- The two-point model contains two segments going between different points. The list of p. 309 without
the complement does not close them. -/
theorem missing :
    two.rev generator ≠ generator ∧
    ∀ x, two.rev generator ≠ two.z x ∧ two.rev generator ≠ two.full x := by
  unfold two
  decide +kernel

abbrev Test := ∀ {P S : Type}, Data P S → S → Prop

def Positive (q : Test) : Prop :=
  ∀ {P S Q T : Type} {C : Data P S} {D : Data Q T}, Laws C → Laws D →
    ∀ f : Hom C D, ∀ a, q C a → q D (f.seg a)

theorem positive_can : Positive Can :=
  fun _ _ f _ p => forward f p

theorem no_complement (q : Test) (pos : Positive q) :
    ¬ (∀ {P S : Type} (C : Data P S), Laws C →
      ∀ a, (Can C a ∨ q C a) ∧ ¬ (Can C a ∧ q C a)) := by
  intro all
  have h := (all _ two_model generator).1.resolve_left open_cannot
  have r := pos two_model one_model (fromTwo (core one_model) false) generator h
  exact (all _ one_model false).2 ⟨null_can (core one_model) (),r⟩

/-- If the answer is given in a fixed set and must be kept literally along all translations, it is
constant. -/
abbrev Reading (A : Type) := ∀ {P S : Type}, Data P S → S → A

def Uniform {A : Type} (q : Reading A) : Prop :=
  ∀ {P S Q T : Type} {C : Data P S} {D : Data Q T}, Laws C → Laws D →
    ∀ f : Hom C D, ∀ a, q C a = q D (f.seg a)

theorem all_equal {A : Type} (q : Reading A) (u : Uniform q) (h : Laws C) (a : S) :
    q C a = q two generator :=
  (u two_model h (fromTwo (core h) a) generator).symm

theorem no_reading {A : Type} (q : Reading A) (u : Uniform q) (h : Laws C) :
    ¬ Separates C (q C) := by
  intro e
  obtain ⟨x,_⟩ := h.inhabited
  exact (criterion h _).mp e x
    ((all_equal q u h _).trans (all_equal q u h _).symm)

end Continuar
