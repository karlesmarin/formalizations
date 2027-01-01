/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# What the endpoints of an oriented segment forget

A control on Caramello (2018), pp. 307–308. The fifteen semantic conditions are formalized together with an
exact alternative for two segments with the same endpoints, and a model is checked. Neither the geometric
logic nor the classifying topos is formalized. Local controls from pp. 310, 317 and 320 are checked at the
end; the last one only uses the equations of the mediating maps.

## Main results

* `not_separate`: the two compulsory closed segments prevent uniqueness in general.
* `open_separate`, `alternatives`: the sharper statement obtained without deciding equality.
* `finite_test`: a disjunctive selection among three candidates with known endpoints.
* `failed_substitutions`: two literal substitutions fail in the smallest example.
* `one_model`: one point and two segments satisfy all axioms.
* `two_cocones`: there are no mediating maps for the two configurations of injections.
-/

@[expose] public section

namespace SegmentosCerrados

/-- Two sorts, oriented segments, inversion and partial composition. -/
structure Data (P S : Type*) where
  z : P → S
  full : P → S
  src : S → P
  tgt : S → P
  rev : S → S
  cat : S → S → S → Prop

variable {P S : Type*}

/-- The three groups of conditions of p. 307 in the set semantics. Existence of a segment between any two
    points is kept. -/
structure Laws (C : Data P S) : Prop where
  inhabited : ∃ x : P, x = x
  joining : ∀ x y, ∃ a, C.src a = x ∧ C.tgt a = y
  distinct : ∀ x, C.z x ≠ C.full x
  invol : ∀ a, C.rev (C.rev a) = a
  reverse : ∀ a, C.src (C.rev a) = C.tgt a
  ends : ∀ x, C.src (C.z x) = x ∧ C.tgt (C.z x) = x
  opposite : ∀ x, C.rev (C.z x) = C.full x
  loops : ∀ x a, C.src a = x → C.tgt a = x → a = C.z x ∨ a = C.full x
  single : ∀ a b c d, C.cat a b c → C.cat a b d → c = d
  outer : ∀ a b c, C.cat a b c → C.src c = C.src a ∧ C.tgt c = C.tgt b
  rotate : ∀ a b c, C.cat a b c → C.cat (C.rev c) a (C.rev b)
  assoc : ∀ a b c d e, C.cat a b d → C.cat d c e →
    ∃ f, C.cat b c f ∧ C.cat a f e
  to_zero : ∀ a b x, C.cat a b (C.z x) → a = C.z x
  left : ∀ a x, C.src a = x → C.cat (C.z x) a a
  compare : ∀ a b, C.tgt a = C.src b →
    (∃ c, C.cat a b c) ∨ ∃ d, C.cat (C.rev b) (C.rev a) d

variable {C : Data P S} (H : Laws C)

include H in
theorem turn (a : S) : C.tgt (C.rev a) = C.src a :=
  (H.reverse (C.rev a)).symm.trans (congrArg C.src (H.invol a))

include H in
theorem full_ends (x : P) : C.src (C.full x) = x ∧ C.tgt (C.full x) = x := by
  rw [← H.opposite, H.reverse, turn H]
  exact ⟨(H.ends x).2, (H.ends x).1⟩

def EndpointsSeparate (C : Data P S) : Prop :=
  ∀ a b : S, C.src a = C.src b → C.tgt a = C.tgt b → a = b

include H in
/-- The unrestricted uniqueness conclusion is incompatible with every model. -/
theorem not_separate : ¬ EndpointsSeparate C := by
  intro sep
  obtain ⟨x, _⟩ := H.inhabited
  exact H.distinct x (sep (C.z x) (C.full x)
    ((H.ends x).1.trans (full_ends H x).1.symm)
    ((H.ends x).2.trans (full_ends H x).2.symm))

include H in
theorem via_loop {a b c : S} (src : C.src a = C.src b)
    (openArc : C.src a ≠ C.tgt a) (cat : C.cat a (C.rev b) c) : a = b := by
  obtain ⟨start, finish⟩ := H.outer _ _ _ cat
  have stop : C.tgt c = C.src a := finish.trans ((turn H b).trans src.symm)
  rcases H.loops (C.src a) c start stop with empty | full
  · rw [empty] at cat
    have eq := H.to_zero _ _ _ cat
    exact (openArc ((H.ends _).2.symm.trans (congrArg C.tgt eq.symm))).elim
  · have rot := H.rotate _ _ _ cat
    rw [full, ← H.opposite, H.invol, H.invol] at rot
    exact H.single _ _ _ _ (H.left a (C.src a) rfl) rot

include H in
/-- With distinct initial and final endpoints there is uniqueness. -/
theorem open_separate {a b : S} (src : C.src a = C.src b)
    (tgt : C.tgt a = C.tgt b) (openArc : C.src a ≠ C.tgt a) : a = b := by
  rcases H.compare a (C.rev b) (tgt.trans (H.reverse b).symm) with ⟨c, cat⟩ | ⟨c, cat⟩
  · exact via_loop H src openArc cat
  · rw [H.invol] at cat
    have ne : C.src b ≠ C.tgt b := by rw [← src, ← tgt]; exact openArc
    exact (via_loop H src.symm ne cat).symm

include H in
/-- Constructive version of the alternative. Comparing the two segments gives a composite whose length is 0
    or one turn. Equality of points is not decided. -/
theorem alternatives {a b : S} (src : C.src a = C.src b)
    (tgt : C.tgt a = C.tgt b) :
    a = b ∨ (a = C.z (C.src a) ∧ b = C.full (C.src a)) ∨
      (a = C.full (C.src a) ∧ b = C.z (C.src a)) := by
  have side (u v c : S) (s : C.src u = C.src v) (t : C.tgt u = C.tgt v)
      (cat : C.cat u (C.rev v) c) :
      u = v ∨ (u = C.z (C.src u) ∧ v = C.full (C.src u)) := by
    obtain ⟨first, last⟩ := H.outer _ _ _ cat
    have stop := last.trans ((turn H v).trans s.symm)
    rcases H.loops (C.src u) c first stop with empty | full
    · rw [empty] at cat
      have uz := H.to_zero _ _ _ cat
      have endv := t.symm.trans ((congrArg C.tgt uz).trans (H.ends _).2)
      rcases H.loops (C.src u) v s.symm endv with same | diff
      · exact .inl (uz.trans same.symm)
      · exact .inr ⟨uz, diff⟩
    · have r := H.rotate _ _ _ cat
      rw [full, ← H.opposite, H.invol, H.invol] at r
      exact .inl (H.single _ _ _ _ (H.left u (C.src u) rfl) r)
  rcases H.compare a (C.rev b) (tgt.trans (H.reverse b).symm) with ⟨c, cat⟩ | ⟨c, cat⟩
  · rcases side a b c src tgt cat with same | opposite
    · exact .inl same
    · exact .inr (.inl opposite)
  · rw [H.invol] at cat
    rcases side b a c src.symm tgt.symm cat with same | opposite
    · exact .inl same.symm
    · rw [← src] at opposite
      exact .inr (.inr opposite.symm)

/-- A test with the given segment or, if it is a loop, one of the two special segments. It does not need to
    decide whether the points coincide. -/
def Screen (D : Data P S) (u : S) (F : S → Prop) : Prop :=
  F u ∨ (D.src u = D.tgt u ∧ (F (D.z (D.src u)) ∨ F (D.full (D.src u))))

include H in
/-- Every witness can be replaced by one of the three candidates. -/
theorem screen_of_segment (u a : S) (F : S → Prop)
    (s : C.src a = C.src u) (t : C.tgt a = C.tgt u) (ha : F a) :
    Screen C u F := by
  rcases alternatives H s.symm t.symm with rfl | ⟨loop, h⟩ | ⟨loop, h⟩
  · exact .inl ha
  · have eq := (H.ends (C.src u)).2.symm.trans (congrArg C.tgt loop.symm)
    exact .inr ⟨eq, .inr (h ▸ ha)⟩
  · have eq := (full_ends H (C.src u)).2.symm.trans (congrArg C.tgt loop.symm)
    exact .inr ⟨eq, .inl (h ▸ ha)⟩

/-- The turn only needs existence between two points and the endpoint rules of the two loops. Laws 3.4 and
    3.7 are not assumed. -/
theorem segment_of_screens
    (join : ∀ x y, ∃ a, C.src a = x ∧ C.tgt a = y)
    (ze : ∀ x, C.src (C.z x) = x ∧ C.tgt (C.z x) = x)
    (fe : ∀ x, C.src (C.full x) = x ∧ C.tgt (C.full x) = x)
    (x y : P) (F : S → Prop)
    (tests : ∀ u, C.src u = x → C.tgt u = y → Screen C u F) :
    ∃ a, C.src a = x ∧ C.tgt a = y ∧ F a := by
  obtain ⟨u, s, t⟩ := join x y
  rcases tests u s t with pass | ⟨eq, pass | pass⟩
  · exact ⟨u, s, t, pass⟩
  · exact ⟨_, (ze _).1.trans s, (ze _).2.trans (eq.trans t), pass⟩
  · exact ⟨_, (fe _).1.trans s, (fe _).2.trans (eq.trans t), pass⟩

include H in
theorem finite_test (x y : P) (F : S → Prop) :
    (∃ a, C.src a = x ∧ C.tgt a = y ∧ F a) ↔
      ∀ u, C.src u = x → C.tgt u = y → Screen C u F := by
  constructor
  · rintro ⟨a, sa, ta, ha⟩ u su tu
    exact screen_of_segment H u a F (sa.trans su.symm) (ta.trans tu.symm) ha
  · exact segment_of_screens H.joining H.ends (full_ends H) x y F

/-- One point, two segments adding up without exceeding a turn. -/
def one : Data Unit Bool where
  z := fun _ => false
  full := fun _ => true
  src := fun _ => ()
  tgt := fun _ => ()
  rev := Bool.not
  cat := fun a b c => a.toNat + b.toNat = c.toNat

theorem one_model : Laws one := by
  constructor
  · exact ⟨(), rfl⟩
  · intro x y
    cases x
    cases y
    exact ⟨false, rfl, rfl⟩
  · intro x
    exact Bool.false_ne_true
  · change ∀ a : Bool, (!(!a)) = a
    decide +kernel
  · exact fun _ => rfl
  · intro x
    cases x
    exact ⟨rfl, rfl⟩
  · exact fun _ => rfl
  · intro x a
    cases a
    · exact fun _ _ => .inl rfl
    · exact fun _ _ => .inr rfl
  · unfold one
    decide +kernel
  · exact fun _ _ _ _ => ⟨rfl, rfl⟩
  · unfold one
    decide +kernel
  · unfold one
    decide +kernel
  · intro a b x
    cases a <;> cases b <;> cases x <;> unfold one <;> decide +kernel
  · intro a x
    cases a <;> cases x <;> unfold one <;> decide +kernel
  · unfold one
    decide +kernel

theorem one_ambiguous : ¬ EndpointsSeparate one := not_separate one_model

theorem trace : one.src false = one.src true ∧ one.tgt false = one.tgt true ∧
    false ≠ true ∧ one.cat false true true ∧ ¬ one.cat true true false := by
  refine ⟨rfl, rfl, Bool.false_ne_true, ?_, ?_⟩ <;> unfold one <;> decide +kernel

/-- The two literal substitutions of page 308, without alternatives. -/
def StrictAssoc (D : Data P S) : Prop :=
  ∀ a b c d e u, D.src u = D.src b → D.tgt u = D.tgt c →
    D.cat a b d → D.cat d c e → D.cat b c u ∧ D.cat a u e

def StrictCompare (D : Data P S) : Prop :=
  ∀ a b c, D.src c = D.src a → D.tgt c = D.tgt b → D.tgt a = D.src b →
    D.cat a b c ∨ D.cat (D.rev b) (D.rev a) (D.rev c)

theorem failed_substitutions : ¬ StrictAssoc one ∧ ¬ StrictCompare one := by
  have zz : one.cat false false false := by unfold one; decide +kernel
  constructor
  · intro test
    have h := (test false false false false false true rfl rfl zz zz).1
    have neg : ¬ one.cat false false true := by unfold one; decide +kernel
    exact neg h
  · intro test
    have h := test false false true rfl rfl rfl
    have neg : ¬ (one.cat false false true ∨ one.cat (one.rev false)
        (one.rev false) (one.rev true)) := by unfold one; decide +kernel
    exact neg h

/-- p. 310. Changing the context of the empty conclusion changes the model. -/
theorem nullary :
    (True → ∀ _ : Empty, False) ∧ ¬ (True → False) ∧ ¬ (True → ∀ _ : Unit, False) :=
  ⟨fun _ => Empty.elim, fun e => e trivial, fun e => e trivial ()⟩

/-- p. 317. A rational instance of a disjunction allowing the zero polynomial. -/
theorem polynomial (K : Type) [Field K] :
    (∀ x : RatFunc K, ∃ p : Polynomial K, Polynomial.aeval x p = 0) ∧
    ¬ IsAlgebraic K (RatFunc.X : RatFunc K) :=
  ⟨fun _ => ⟨0, map_zero _⟩, RatFunc.transcendental_X⟩

/-- p. 320. For groups with injections, a supposed pushout of G and G over the trivial group would have to
    mediate to G through two identities and to G × G through its two factors. The equations alone already give
    a contradiction; injectivity of the second mediating map is not even required. -/
theorem two_cocones {G D : Type} [Zero G] (g : G) (nonzero : g ≠ 0)
    (i j : G → D) (f : D → G) (k : D → G × G) (inj : Function.Injective f)
    (fi : ∀ x, f (i x) = x) (fj : ∀ x, f (j x) = x)
    (ki : ∀ x, k (i x) = (x, 0)) (kj : ∀ x, k (j x) = (0, x)) : False := by
  have eq := inj ((fi g).trans (fj g).symm)
  have impossible := (ki g).symm.trans ((congrArg k eq).trans (kj g))
  exact nonzero (congrArg Prod.fst impossible)

end SegmentosCerrados
