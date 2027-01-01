/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.SegmentosCerrados
public import Formalizations.AccionesFinitas.Continuar
public import Formalizations.AccionesFinitas.Sierpinski

/-!
# Which information is preserved when segments are translated

In two set models of the fifteen axioms of Caramello (2018), p. 307, a homomorphism is injective on points if
and only if it is injective on segments, reflects the possibility of an extra turn, or reflects
concatenation. This condition is related to excluded middle for a particular subobject of the arrow of sets.
The first sixteen statements work with witnesses and cases supplied by the axioms. The controls on the arrow
and the finite examples use classical external semantics. The geometric logic of a general topos is not
formalized.

## Main results

* `overlap_iff`: when both concatenations of 3.7 can be performed.
* `one_question`: one question on each segment controls the triples.
* `excluded_iff_injective`: for this subobject, excluded middle is equivalent to injectivity.
* `which`: the generator or its complement detects every identification of two marks into one.
* `identity_control`: a translation preserving the triples and allowing the internal decision.
-/

@[expose] public section

namespace Reflejar

open SegmentosCerrados Continuar Function

variable {P S Q T : Type} {C : Data P S} {D : Data Q T}

/-- The quantifier is over all segments. The other direction holds for every homomorphism, by
`Continuar.forward`. -/
def ReflectsCan (f : Hom C D) : Prop :=
  ∀ a, Can D (f.seg a) → Can C a

def ReflectsCat (f : Hom C D) : Prop :=
  ∀ a b c, D.cat (f.seg a) (f.seg b) (f.seg c) → C.cat a b c

/-- The product with the complement already exists by rotation of the right unit. Uniqueness fixes the
result of any witness. -/
theorem complement (h : Core C) {a c : S} (p : C.cat a (C.rev a) c) :
    c = C.full (C.src a) :=
  h.single _ _ _ _ p (complete h a)

/-- The two alternatives of 3.7 may overlap. The only situation allowing this is a full turn starting from
two complementary segments. -/
theorem overlap (h : Laws C) {u v w d : S} (p : C.cat u v w)
    (q : C.cat (C.rev v) (C.rev u) d) :
    v = C.rev u ∧ w = C.full (C.src u) := by
  have hc := core h
  have rot := h.rotate _ _ _ p
  obtain ⟨k,first,last⟩ := h.assoc _ _ _ _ _ rot q
  have glueEnd : C.tgt (C.rev w) = C.src u :=
    (turn h w).trans (h.outer _ _ _ p).1
  rw [complement hc first,← glueEnd] at last
  have z : C.rev w = C.z (C.src (C.rev w)) :=
    can_null hc ⟨d,last⟩
  have loop : C.tgt (C.rev w) = C.src (C.rev w) :=
    (congrArg C.tgt z).trans (h.ends _).2
  have zu : C.rev w = C.z (C.src u) :=
    z.trans (congrArg C.z (loop.symm.trans glueEnd))
  rw [zu] at rot
  have r : C.rev v = u := h.single _ _ _ _ rot (h.left u _ rfl)
  exact ⟨(h.invol v).symm.trans (congrArg C.rev r),
    (h.invol w).symm.trans ((congrArg C.rev zu).trans (h.opposite _))⟩

theorem overlap_iff (h : Laws C) (u v w d : S) :
    C.cat u v w ∧ C.cat (C.rev v) (C.rev u) d ↔
    v = C.rev u ∧ w = C.full (C.src u) ∧ d = C.full (C.src u) := by
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨e,g⟩ := overlap h p q
    rw [e,h.invol] at q
    exact ⟨e,g,complement (core h) q⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rw [h.invol]
    exact ⟨complete (core h) _, complete (core h) _⟩

theorem same_ends (h : Core C) {a : S} (p : Can C a) : C.src a = C.tgt a :=
  ((congrArg C.tgt (can_null h p)).trans (h.ends _).2).symm

/-- With both orientations, continuation detects that the two endpoints are equal. It is a disjunction, not
a test of inequality. -/
theorem loop_iff (h : Laws C) (a : S) :
    C.src a = C.tgt a ↔ Can C a ∨ Can C (C.rev a) := by
  constructor
  · intro e
    rcases h.loops _ a rfl e.symm with z|w
    · exact Or.inl ((continue_iff_null (core h) a).mpr z)
    · right
      rw [w,rev_full (core h)]
      exact null_can (core h) _
  · rintro (p|p)
    · exact same_ends (core h) p
    · have e := same_ends (core h) p
      rw [h.reverse,turn h] at e
      exact e.symm

theorem images_coincide (k : Laws D) (f : Hom C D) (a : S) :
    f.pt (C.src a) = f.pt (C.tgt a) ↔
      Can D (f.seg a) ∨ Can D (f.seg (C.rev a)) := by
  rw [← f.src,← f.tgt,f.rev]
  exact loop_iff k _

theorem point_to_segment (h : Laws C) (k : Laws D) (f : Hom C D)
    (inj : Injective f.pt) : Injective f.seg := by
  have sep : Separates C f.seg := by
    refine (criterion h f.seg).2 ?_
    intro x e
    rw [f.z,f.full] at e
    exact k.distinct _ e
  intro a b e
  exact sep _ _ (inj ((f.src _).symm.trans ((congrArg D.src e).trans (f.src _))))
    (inj ((f.tgt _).symm.trans ((congrArg D.tgt e).trans (f.tgt _)))) e

theorem segment_to_point (h : Core C) (f : Hom C D)
    (inj : Injective f.seg) : Injective f.pt := by
  intro x y e
  have a : C.z x = C.z y := inj ((f.z x).trans ((congrArg D.z e).trans (f.z y).symm))
  exact (h.ends x).1.symm.trans ((congrArg C.src a).trans (h.ends y).1)

theorem segment_to_can (h : Core C) (k : Core D) (f : Hom C D)
    (inj : Injective f.seg) : ReflectsCan f := by
  intro a p
  apply (continue_iff_null h a).mpr
  apply inj
  rw [f.z,← f.src]
  exact can_null k p

theorem can_to_point (h : Laws C) (k : Laws D) (f : Hom C D)
    (back : ReflectsCan f) : Injective f.pt := by
  intro x y e
  obtain ⟨a,u,v⟩ := h.joining x y
  have eq : f.pt (C.src a) = f.pt (C.tgt a) := by rwa [u,v]
  have loop := ((images_coincide k f a).mp eq).imp (back a) (back (C.rev a))
  exact u.symm.trans (((loop_iff h a).mpr loop).trans v)

theorem cat_to_can (k : Core D) (f : Hom C D) (back : ReflectsCat f) :
    ReflectsCan f := by
  intro a p
  refine ⟨C.full (C.tgt a),back _ _ _ ?_⟩
  rw [f.full,← f.tgt]
  exact (precise k _ _).mpr ⟨can_null k p,rfl⟩

theorem segment_to_cat (h : Laws C) (k : Laws D) (f : Hom C D)
    (inj : Injective f.seg) : ReflectsCat f := by
  intro a b c p
  have e := glue (core k) p
  rw [f.tgt,f.src] at e
  have meet := segment_to_point (core h) f inj e
  rcases h.compare a b meet with ⟨u,q⟩ | ⟨d,q⟩
  · have eq := inj (k.single _ _ _ _ (f.cat _ _ _ q) p)
    exact eq ▸ q
  · have t := f.cat _ _ _ q
    rw [f.rev,f.rev] at t
    obtain ⟨e1,e2⟩ := overlap k p t
    have rb : b = C.rev a := inj (e1.trans (f.rev a).symm)
    have rc : c = C.full (C.src a) :=
      inj (e2.trans ((congrArg D.full (f.src a)).trans (f.full _).symm))
    rw [rb,rc]
    exact complete (core h) a

theorem points_iff (h : Laws C) (k : Laws D) (f : Hom C D) :
    Injective f.pt ↔ Injective f.seg :=
  ⟨point_to_segment h k f,segment_to_point (core h) f⟩

theorem continuation_iff (h : Laws C) (k : Laws D) (f : Hom C D) :
    ReflectsCan f ↔ Injective f.pt :=
  ⟨can_to_point h k f,fun inj =>
    segment_to_can (core h) (core k) f (point_to_segment h k f inj)⟩

theorem cat_iff (h : Laws C) (k : Laws D) (f : Hom C D) :
    ReflectsCat f ↔ Injective f.pt :=
  ⟨fun r => can_to_point h k f (cat_to_can (core k) f r),fun inj =>
    segment_to_cat h k f (point_to_segment h k f inj)⟩

theorem one_question (h : Laws C) (k : Laws D) (f : Hom C D) :
    (∀ a, Can C a ↔ Can D (f.seg a)) ↔
      (∀ a b c, C.cat a b c ↔ D.cat (f.seg a) (f.seg b) (f.seg c)) := by
  constructor
  · intro test
    have r := (cat_iff h k f).mpr (can_to_point h k f (fun a => (test a).mpr))
    exact fun a b c => ⟨f.cat a b c,r a b c⟩
  · intro test
    have r := cat_to_can (core k) f (fun a b c => (test a b c).mpr)
    exact fun a => ⟨forward f,r a⟩

/-- The subobject of the arrow of sets f.seg with the same continuation question before and after the
translation. -/
def query (f : Hom C D) : Sierpinski.Piece f.seg where
  here := Can C
  there := Can D
  stable _ := forward f

theorem excluded_iff (f : Hom C D) :
    ((query f).join (query f).neg).full ↔ ReflectsCan f :=
  (query f).excludedMiddle_iff

theorem excluded_iff_injective (h : Laws C) (k : Laws D) (f : Hom C D) :
    ((query f).join (query f).neg).full ↔ Injective f.pt :=
  (excluded_iff f).trans (continuation_iff h k f)

theorem de_morgan (f : Hom C D) :
    ((query f).neg.join (query f).neg.neg).full :=
  (query f).deMorgan

/-- Every translation from two marks to one preserves continuation but creates at least one positive
answer. -/
theorem diagnostic (f : Hom two one) :
    ¬ Injective f.pt ∧ ¬ Injective f.seg ∧ ¬ ReflectsCan f ∧ ¬ ReflectsCat f ∧
    ¬ ((query f).join (query f).neg).full ∧
    ((query f).neg.join (query f).neg.neg).full := by
  have h : f.pt false = f.pt true := Subsingleton.elim _ _
  have p : ¬ Injective f.pt := fun i => Bool.false_ne_true (i h)
  exact ⟨p,fun b => p ((points_iff two_model one_model f).mpr b),
    fun b => p ((continuation_iff two_model one_model f).mp b),
    fun b => p ((cat_iff two_model one_model f).mp b),
    fun b => p ((excluded_iff_injective two_model one_model f).mp b),de_morgan f⟩

/-- The witness can be built without assuming a choice among all failing triples: it is the generator or
its complement. -/
theorem which (f : Hom two one) :
    (¬ Can two generator ∧ Can one (f.seg generator)) ∨
    (¬ Can two (two.rev generator) ∧ Can one (f.seg (two.rev generator))) := by
  have e := (images_coincide one_model f generator).mp (Subsingleton.elim _ _)
  have no : ¬ Can two (two.rev generator) :=
    fun p => generator_open ((loop_iff two_model _).mpr (Or.inr p))
  exact e.imp (fun v => ⟨open_cannot,v⟩) (fun v => ⟨no,v⟩)

theorem realizable_failure : ∃ f : Hom two one, ¬ ReflectsCat f :=
  ⟨fromTwo (core one_model) false,(diagnostic (fromTwo (core one_model) false)).2.2.2.1⟩

def same (C : Data P S) : Hom C C where
  pt := id
  seg := id
  z _ := rfl
  full _ := rfl
  src _ := rfl
  tgt _ := rfl
  rev _ := rfl
  cat _ _ _ a := a

theorem identity_control (h : Laws C) :
    ReflectsCat (same C) ∧ ((query (same C)).join (query (same C)).neg).full :=
  ⟨(cat_iff h h _).mpr injective_id,(excluded_iff_injective h h _).mpr injective_id⟩

end Reflejar
