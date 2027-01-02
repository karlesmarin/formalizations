/-
Copyright (c) 2027 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.CuatroCiclico

/-!
# Two copies of each quotient and a fixed point

Idea: folding two copies onto one with label-dependent shifts, and sending a copy to the fixed point, show that
at each tuple the value read in a quotient is decided by the arguments of one copy. This leaves one variable
for each quotient, and the fixed point forces the variables of different quotients to coincide.

Scope: any abelian group `G` whose regular action belongs to the panel, together with any family of nonempty
single orbits `Q` (possibly empty). The added object is a fixed point and two copies of each of a nonempty
family of nontrivial quotients `φ l : G →+ H l` with trivial common kernel. All arities are finite and the
arrows are all equivariant maps.

Open: whether `2 * (a + b) + 1` is the least size for `ZMod (a * b)`. Only the upper bound is proved here.

## Main results

* `single_of_local`: the combinatorial step, valid for every nontrivial abelian group.
* `recovers_fold`: the added object recovers the terms.
* `card_fold`: it has `1 + ∑ l, 2 * |H l|` points.
* `recovers_coprime`: for `ZMod (a * b)` with `a`, `b` coprime and greater than one, `2 * a + 2 * b + 1`
  points suffice, fewer than the `2 * (a * b)` points of two regular orbits.
* `recovers_six`, `two_regular_not_least_six`: eleven points suffice for `ZMod 6`.
-/

@[expose] public section

namespace CopiasYPunto

open Finset
open UnarioPrimo (IsNatural term Recovers)

/-! ### One variable from local information -/

/-- If at each tuple, and for each splitting of the arguments in two classes, one class `s` decides the value
    and receives the label-dependent shifts, then the operation is a translated projection. -/
theorem single_of_local {J H : Type} [Finite J] [AddCommGroup H] [Nontrivial H] (f : (J → H) → H)
    (shift : ∀ x h, f (fun j => x j + h) = f x + h)
    (loc : ∀ (y : J → H) (c : J → Bool), ∃ s, (∀ r : Bool → H, f (fun j => y j + r (c j)) = f y + r s) ∧
      ∀ z, (∀ j, c j = s → z j = y j) → f z = f y) :
    ∃ i, ∀ x, f x = f 0 + x i := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨h, h0⟩ := exists_ne (0 : H)
  have claim (S : Finset J) : (∀ z, (∀ j ∈ S, z j = 0) → f z = f 0) → ∃ i, ∀ z, z i = 0 → f z = f 0 := by
    induction S using Finset.induction_on with
    | empty =>
      intro cert
      have e := shift 0 h
      rw [cert _ (fun j hj => absurd hj (notMem_empty j)), left_eq_add] at e
      exact absurd e h0
    | insert i S hi ih =>
      intro cert
      obtain ⟨s, hs, zs⟩ := loc 0 (fun j => decide (j = i))
      cases s with
      | true =>
        refine ⟨i, fun z hz => zs z fun j hj => ?_⟩
        rw [of_decide_eq_true hj, hz]
        rfl
      | false =>
        have e1 := hs (fun b => if b then h else 0)
        set y1 : J → H := fun j => (0 : J → H) j + (if decide (j = i) then h else 0) with hy1
        have e1' : f y1 = f 0 := by simpa using e1
        obtain ⟨s', hs', zs'⟩ := loc y1 (fun j => decide (j ∈ S))
        cases s' with
        | true =>
          refine ih fun z hz => (zs' z fun j hj => ?_).trans e1'
          have jS : j ∈ S := of_decide_eq_true hj
          have ne : j ≠ i := fun e => hi (e ▸ jS)
          rw [hz j jS, hy1]
          simp [ne]
        | false =>
          have e2 := hs' (fun b => if b then h else 0)
          have w := shift (fun j => if j ∈ insert i S then 0 else -h) h
          rw [cert (fun j => if j ∈ insert i S then 0 else -h) fun j hj => ite_eq_left hj] at w
          have same : (fun j => y1 j + (if decide (j ∈ S) then h else 0)) =
              fun j => (if j ∈ insert i S then 0 else -h) + h := by
            funext j
            by_cases ji : j = i
            · subst ji
              simp [hy1, hi]
            · by_cases jS : j ∈ S <;> simp [hy1, ji, jS]
          simp only [same] at e2
          rw [w, e1'] at e2
          exact absurd (by simpa using e2) h0
  obtain ⟨i, hi⟩ := claim univ fun z hz => congrArg f (funext fun j => hz j (mem_univ j))
  refine ⟨i, fun x => ?_⟩
  have e := shift (fun j => x j - x i) (x i)
  simp only [sub_add_cancel] at e
  rw [e, hi _ (sub_self _)]

/-! ### The panel and the added object -/

variable {G K L M : Type} [AddCommGroup G] {Q : K → Type} {Y : M → Type} {H : L → Type}
  [∀ l, AddCommGroup (H l)]

/-- The regular action, the other panel orbits `Q`, and the added objects `Y`. -/
@[reducible] def Fam (G : Type) (Q : K → Type) (Y : M → Type) : Unit ⊕ (K ⊕ M) → Type
  | .inl _ => G
  | .inr (.inl k) => Q k
  | .inr (.inr l) => Y l

instance famAction [∀ k, AddAction G (Q k)] [∀ l, AddAction G (Y l)] : ∀ o, AddAction G (Fam G Q Y o)
  | .inl _ => inferInstanceAs (AddAction G G)
  | .inr (.inl k) => inferInstanceAs (AddAction G (Q k))
  | .inr (.inr l) => inferInstanceAs (AddAction G (Y l))

/-- A fixed point and two copies of each `H l`. -/
abbrev Pts (H : L → Type) : Type := Option (Σ l, Bool × H l)

/-- Translation by `φ l g` on the copies of `H l`. -/
def mv (φ : ∀ l, G →+ H l) (g : G) : Pts H → Pts H
  | none => none
  | some ⟨l, c, y⟩ => some ⟨l, c, φ l g + y⟩

/-- The added object. -/
def Fold (_φ : ∀ l, G →+ H l) : Type := Pts H

instance (φ : ∀ l, G →+ H l) : AddAction G (Fold φ) where
  vadd := mv φ
  zero_vadd x := by
    change mv φ 0 x = x
    rcases x with _ | ⟨l, c, y⟩
    · rfl
    · simp [mv]
  add_vadd u v x := by
    change mv φ (u + v) x = mv φ u (mv φ v x)
    rcases x with _ | ⟨l, c, y⟩
    · rfl
    · simp [mv, add_assoc]

instance [Fintype L] [∀ l, Fintype (H l)] (φ : ∀ l, G →+ H l) : Fintype (Fold φ) :=
  inferInstanceAs (Fintype (Option (Σ l, Bool × H l)))

theorem card_fold [Fintype L] [∀ l, Fintype (H l)] (φ : ∀ l, G →+ H l) :
    Fintype.card (Fold φ) = (∑ l, 2 * Fintype.card (H l)) + 1 := by
  change Fintype.card (Option (Σ l, Bool × H l)) = _
  simp [Fintype.card_sigma]

/-- Put both copies on the first one, with shifts depending on the copy. -/
def onto (q : ∀ l, Bool → H l) : Pts H → Pts H
  | none => none
  | some ⟨l, c, y⟩ => some ⟨l, false, y + q l c⟩

open scoped Classical in
/-- Keep the copy `s` of `H l` and send everything else to the fixed point. -/
noncomputable def keep (l : L) (s : Bool) : Pts H → Pts H
  | none => none
  | some x => if x.1 = l ∧ x.2.1 = s then some x else none

theorem onto_mv (φ : ∀ l, G →+ H l) (q : ∀ l, Bool → H l) (g : G) (x : Pts H) :
    onto q (mv φ g x) = mv φ g (onto q x) := by
  rcases x with _ | ⟨l, c, y⟩
  · rfl
  · simp [mv, onto, add_assoc]

theorem keep_mv (φ : ∀ l, G →+ H l) (l : L) (s : Bool) (g : G) (x : Pts H) :
    keep l s (mv φ g x) = mv φ g (keep l s x) := by
  classical
  rcases x with _ | ⟨l', c, y⟩
  · rfl
  · by_cases h : l' = l ∧ c = s
    · simp [mv, keep, h]
    · simp [mv, keep, h]

omit [∀ l, AddCommGroup (H l)] in
theorem keep_self (l : L) (s : Bool) (y : H l) :
    keep l s (some ⟨l, s, y⟩ : Pts H) = some ⟨l, s, y⟩ := by
  simp [keep]

omit [∀ l, AddCommGroup (H l)] in
theorem keep_other (l : L) {s c : Bool} (h : c ≠ s) (y : H l) :
    keep l s (some ⟨l, c, y⟩ : Pts H) = none := by
  simp [keep, h]

omit [∀ l, AddCommGroup (H l)] in
theorem of_keep {l : L} {s : Bool} {x : Pts H} {z : Σ l, Bool × H l} (h : keep l s x = some z) :
    x = some z ∧ z.1 = l ∧ z.2.1 = s := by
  classical
  rcases x with _ | x
  · simp [keep] at h
  · by_cases c : x.1 = l ∧ x.2.1 = s
    · simp only [keep, ite_eq_left c, Option.some.injEq] at h
      subst h
      exact ⟨rfl, c⟩
    · simp [keep, c] at h

omit [∀ l, AddCommGroup (H l)] in
theorem keep_sep {x y : Pts H} (h : ∀ l s, keep l s x = keep l s y) : x = y := by
  rcases x with _ | ⟨l, c, x⟩
  · rcases y with _ | ⟨l, c, y⟩
    · rfl
    · have e := h l c
      rw [keep_self] at e
      exact e
  · have e := h l c
    rw [keep_self] at e
    exact (of_keep e.symm).1.symm

/-- Every point, seen from the copy `s` of `H l`, comes from a point of the two copies of `H l`. -/
theorem exists_lift (l : L) (s : Bool) (x : Pts H) :
    ∃ p : Bool × H l, keep l s (some ⟨l, p⟩ : Pts H) = keep l s x := by
  classical
  have out : ∃ p : Bool × H l, keep l s (some ⟨l, p⟩ : Pts H) = none :=
    ⟨(!s, 0), keep_other l (by cases s <;> decide) 0⟩
  rcases x with _ | ⟨l', c, y⟩
  · exact out
  · by_cases e : l' = l
    · subst e
      exact ⟨(c, y), rfl⟩
    · obtain ⟨p, hp⟩ := out
      exact ⟨p, by rw [hp]; simp [keep, e]⟩

/-! ### Recovery -/

variable [∀ k, AddAction G (Q k)]

theorem term_inj [Nontrivial G] [∀ l, AddAction G (Y l)] {J : Type} (z z' : J × G)
    (h : term (Fam G Q Y) z.1 z.2 = term (Fam G Q Y) z'.1 z'.2) : z = z' := by
  classical
  have at_ (t : J → G) : z.2 + t z.1 = z'.2 + t z'.1 := congrFun (congrFun h (.inl ())) t
  have hv : z.2 = z'.2 := by simpa only [Pi.zero_apply, add_zero] using at_ 0
  obtain ⟨g, g0⟩ := exists_ne (0 : G)
  have hi : z.1 = z'.1 := by
    by_contra c
    have := at_ (Pi.single z.1 g)
    rw [hv, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm c)] at this
    exact g0 (add_left_cancel this)
  exact Prod.ext hi hv

/-- From a translated projection on the regular action to every panel orbit. -/
theorem on_orbits {J : Type} (orbit : ∀ k (x y : Q k), ∃ g : G, g +ᵥ x = y) [∀ k, Nonempty (Q k)]
    {F : ∀ o, (J → Fam G Q Y o) → Fam G Q Y o}
    (hF : ∀ k (h : G → Q k), Function.Surjective h → (∀ (g : G) x, h (g +ᵥ x) = g +ᵥ h x) →
      ∀ t : J → G, h (F (.inl ()) t) = F (.inr (.inl k)) (h ∘ t))
    {i : J} {d : G} (hi : ∀ x : J → G, F (.inl ()) x = d + x i) (k : K) (t : J → Q k) :
    F (.inr (.inl k)) t = d +ᵥ t i := by
  obtain ⟨x0⟩ : Nonempty (Q k) := inferInstance
  choose a ha using fun j => orbit k x0 (t j)
  have h := hF k (fun a : G => a +ᵥ x0) (orbit k x0) (fun u y => add_vadd u (y : G) x0) a
  have e : (fun a : G => a +ᵥ x0) ∘ a = t := funext ha
  rw [e] at h
  rw [← h]
  change F (.inl ()) a +ᵥ x0 = d +ᵥ t i
  rw [hi, add_vadd, ha]

/-- A fixed point and two copies of each quotient recover the terms, if the quotients are nontrivial and
    separate the points of the group. -/
theorem recovers_fold [Nonempty L] [∀ l, Nontrivial (H l)] (φ : ∀ l, G →+ H l)
    (sur : ∀ l, Function.Surjective (φ l)) (sep : ∀ g, (∀ l, φ l g = 0) → g = 0)
    (orbit : ∀ k (x y : Q k), ∃ g : G, g +ᵥ x = y) [∀ k, Nonempty (Q k)] :
    Recovers G (Fam G Q (fun _ : Unit => Fold φ)) := by
  classical
  have : Nontrivial G := by
    obtain ⟨l⟩ := ‹Nonempty L›
    exact (sur l).nontrivial
  intro J _
  refine ⟨fun z z' h => term_inj z z' h, fun F hF => ?_⟩
  let A : Unit ⊕ (K ⊕ Unit) := .inl ()
  let D : Unit ⊕ (K ⊕ Unit) := .inr (.inr ())
  let f : (J → G) → G := F A
  let R : (J → Pts H) → Pts H := F D
  have shiftG (x : J → G) (c : G) : f (fun j => x j + c) = f x + c :=
    (hF A A (fun y : G => y + c) (fun u y => add_assoc u (y : G) c) x).symm
  have self (h : Pts H → Pts H) (e : ∀ g x, h (mv φ g x) = mv φ g (h x)) (t : J → Pts H) :
      h (R t) = R (fun j => h (t j)) := hF D D h e t
  have inc (l : L) (x : J → G) : R (fun j => some ⟨l, false, φ l (x j)⟩) = some ⟨l, false, φ l (f x)⟩ :=
    (hF A D (fun y : G => (some ⟨l, false, φ l y⟩ : Pts H))
      (fun u y => show (some ⟨l, false, φ l (u + y)⟩ : Pts H) = some ⟨l, false, φ l u + φ l y⟩ by
        rw [map_add]) x).symm
  -- the operation read in each quotient
  choose σ hσ using sur
  let fl (l : L) (y : J → H l) : H l := φ l (f fun j => σ l (y j))
  have base (l : L) (y : J → H l) : R (fun j => some ⟨l, false, y j⟩) = some ⟨l, false, fl l y⟩ := by
    have h := inc l (fun j => σ l (y j))
    simpa only [hσ] using h
  have down (l : L) (x : J → G) : φ l (f x) = fl l (fun j => φ l (x j)) := by
    have h := (inc l x).symm.trans (base l _)
    simpa using h
  have shiftH (l : L) (y : J → H l) (h : H l) : fl l (fun j => y j + h) = fl l y + h := by
    have e := down l (fun j => σ l (y j) + σ l h)
    rw [shiftG, map_add, hσ] at e
    simp only [map_add, hσ] at e
    exact e.symm
  -- tuples inside the two copies of one quotient
  have part (l : L) (c : J → Bool) (y : J → H l) : ∃ s v, R (fun j => some ⟨l, c j, y j⟩) = some ⟨l, s, v⟩ ∧
      ∀ r : Bool → H l, v + r s = fl l (fun j => y j + r (c j)) := by
    have read (r : Bool → H l) : onto (Function.update (fun _ _ => 0) l r) (R fun j => some ⟨l, c j, y j⟩) =
        some ⟨l, false, fl l (fun j => y j + r (c j))⟩ := by
      rw [self _ (onto_mv φ _), ← base]
      simp [onto]
    have r0 := read 0
    rcases hR : R (fun j => some ⟨l, c j, y j⟩) with _ | ⟨l', s, v⟩
    · rw [hR] at r0
      simp [onto] at r0
    · rw [hR] at r0
      have e : l' = l := congrArg Sigma.fst (Option.some.inj r0)
      subst e
      refine ⟨s, v, rfl, fun r => ?_⟩
      have h := read r
      rw [hR] at h
      simpa [onto] using h
  have proj (l : L) : ∃ i, ∀ x, fl l x = fl l 0 + x i := by
    refine single_of_local (fl l) (shiftH l) fun y c => ?_
    obtain ⟨s, v, hv, rd⟩ := part l c y
    have v0 : v = fl l y := by simpa using rd 0
    refine ⟨s, fun r => by rw [← rd r, v0], fun z hz => ?_⟩
    obtain ⟨s', v', hv', rd'⟩ := part l c z
    have same : (fun j => keep l s (some ⟨l, c j, y j⟩ : Pts H)) = fun j => keep l s (some ⟨l, c j, z j⟩) := by
      funext j
      by_cases cj : c j = s
      · rw [hz j cj]
      · rw [keep_other l cj, keep_other l cj]
    have k1 := self (keep l s) (keep_mv φ l s) fun j => some ⟨l, c j, y j⟩
    have k2 := self (keep l s) (keep_mv φ l s) fun j => some ⟨l, c j, z j⟩
    rw [hv, keep_self, same, ← k2, hv'] at k1
    have e := (of_keep k1.symm).1
    have e' : s' = s ∧ v' = v := by simpa using e
    have v0' : v' = fl l z := by simpa using rd' 0
    rw [← v0', e'.2, v0]
  choose i hi using proj
  set d : G := f 0 with hd
  have fl0 (l : L) : fl l 0 = φ l d := by
    have h := down l 0
    simp only [Pi.zero_apply, map_zero] at h
    exact h.symm
  have value (l : L) (c : J → Bool) (y : J → H l) :
      R (fun j => some ⟨l, c j, y j⟩) = mv φ d (some ⟨l, c (i l), y (i l)⟩) := by
    obtain ⟨s, v, hv, rd⟩ := part l c y
    have v0 : v = fl l 0 + y (i l) := by
      have h := rd 0
      rw [hi] at h
      simpa using h
    have same : s = c (i l) := by
      obtain ⟨h, h0⟩ := exists_ne (0 : H l)
      by_contra ne
      have e := rd (fun b => if b = s then h else 0)
      rw [hi, v0, ← add_assoc] at e
      have e' := add_left_cancel e
      simp only [ite_true, ite_eq_right (Ne.symm ne)] at e'
      exact h0 e'
    rw [hv, v0, same, fl0]
    rfl
  -- every tuple, seen from one copy
  have seen (l : L) (s : Bool) (t : J → Pts H) : keep l s (R t) = keep l s (mv φ d (t (i l))) := by
    choose p hp using fun j => exists_lift l s (t j)
    have h := self (keep l s) (keep_mv φ l s) fun j => some ⟨l, p j⟩
    simp only [hp] at h
    rw [← self (keep l s) (keep_mv φ l s)] at h
    rw [← h, value l (fun j => (p j).1) (fun j => (p j).2), keep_mv, keep_mv, ← hp]
  have agree (l l' : L) : i l = i l' := by
    by_contra ne
    have ll : l ≠ l' := fun e => ne (congrArg i e)
    let t : J → Pts H := fun j => if j = i l then some ⟨l, false, 0⟩ else some ⟨l', false, 0⟩
    have a := seen l false t
    have b := seen l' false t
    simp only [t, ite_true, ite_eq_right (Ne.symm ne), mv, keep_self] at a b
    have a' := (of_keep a).1
    have b' := (of_keep b).1
    rw [a'] at b'
    exact ll (congrArg Sigma.fst (Option.some.inj b'))
  obtain ⟨l0⟩ := ‹Nonempty L›
  have onA (x : J → G) : f x = d + x (i l0) := by
    refine sub_eq_zero.mp (sep _ fun l => ?_)
    rw [map_sub, down, hi, fl0, agree l l0, map_add, sub_self]
  refine ⟨(i l0, d), ?_⟩
  funext o t
  rcases o with u | k | u
  · exact (onA t).symm
  · exact (on_orbits orbit (fun k h _ e t => hF A (.inr (.inl k)) h e t) onA k t).symm
  · change mv φ d (t (i l0)) = R t
    refine keep_sep fun l s => ?_
    have h := seen l s t
    rw [agree l l0] at h
    exact h.symm

/-! ### Cyclic groups -/

section Cyclic

/-- The moduli `a` and `b`. -/
abbrev md (a b : ℕ) (s : Bool) : ℕ := if s then a else b

theorem md_dvd (a b : ℕ) (s : Bool) : md a b s ∣ a * b := by
  cases s
  · exact dvd_mul_left b a
  · exact dvd_mul_right a b

/-- Reduction modulo `a` and modulo `b`. -/
def red (a b : ℕ) (s : Bool) : ZMod (a * b) →+ ZMod (md a b s) :=
  (ZMod.castHom (md_dvd a b s) (ZMod (md a b s))).toAddMonoidHom

/-- A fixed point, two orbits of `a` points and two orbits of `b` points. -/
abbrev Mix (a b : ℕ) : Type := Fold (red a b)

instance (a b : ℕ) [NeZero a] [NeZero b] (s : Bool) : NeZero (md a b s) := by
  cases s
  · exact inferInstanceAs (NeZero b)
  · exact inferInstanceAs (NeZero a)

theorem card_mix (a b : ℕ) [NeZero a] [NeZero b] : Fintype.card (Mix a b) = 2 * a + 2 * b + 1 := by
  rw [card_fold, Fintype.sum_bool, ZMod.card, ZMod.card]
  rfl

theorem recovers_coprime {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (co : a.Coprime b)
    [∀ k, AddAction (ZMod (a * b)) (Q k)] (orbit : ∀ k (x y : Q k), ∃ g : ZMod (a * b), g +ᵥ x = y)
    [∀ k, Nonempty (Q k)] :
    Recovers (ZMod (a * b)) (Fam (ZMod (a * b)) Q (fun _ : Unit => Mix a b)) := by
  have : NeZero (a * b) := ⟨by positivity⟩
  have nt : ∀ s, Nontrivial (ZMod (md a b s)) := by
    intro s
    have : Fact (1 < md a b s) := ⟨by cases s <;> assumption⟩
    infer_instance
  refine recovers_fold (red a b) (fun s => ZMod.castHom_surjective (md_dvd a b s)) (fun g hg => ?_) orbit
  have ea : (ZMod.castHom (md_dvd a b true) (ZMod (md a b true))) g = 0 := hg true
  have eb : (ZMod.castHom (md_dvd a b false) (ZMod (md a b false))) g = 0 := hg false
  rw [← ZMod.natCast_zmod_val g, map_natCast, ZMod.natCast_eq_zero_iff] at ea eb
  rw [← ZMod.natCast_zmod_val g, ZMod.natCast_eq_zero_iff]
  exact co.mul_dvd_of_dvd_of_dvd ea eb

/-- Fewer points than two regular orbits. -/
theorem mix_lt {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (co : a.Coprime b) :
    2 * a + 2 * b + 1 < 2 * (a * b) := by
  have ne : a ≠ b := by
    rintro rfl
    exact ha.ne' ((Nat.coprime_self a).mp co)
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hb
  have : 0 < u + v := by omega
  nlinarith [Nat.zero_le (u * v)]

/-- For `ZMod 6`, two orbits of three points, two of two points and a fixed point recover the terms; the object
    has eleven points. -/
theorem recovers_six [∀ k, AddAction (ZMod 6) (Q k)] (orbit : ∀ k (x y : Q k), ∃ g : ZMod 6, g +ᵥ x = y)
    [∀ k, Nonempty (Q k)] :
    Fintype.card (Mix 3 2) = 11 ∧
      Recovers (ZMod (3 * 2)) (Fam (ZMod (3 * 2)) Q (fun _ : Unit => Mix 3 2)) :=
  ⟨card_mix 3 2, recovers_coprime (a := 3) (b := 2) (by decide) (by decide) (by decide) orbit⟩

/-- The twelve points of two regular orbits are not the least size for `ZMod 6`. -/
theorem two_regular_not_least_six [∀ k, AddAction (ZMod 6) (Q k)]
    (orbit : ∀ k (x y : Q k), ∃ g : ZMod 6, g +ᵥ x = y) [∀ k, Nonempty (Q k)] :
    ¬ IsLeast {n | ∃ (Z : Type) (_ : Fintype Z) (_ : AddAction (ZMod 6) Z), Fintype.card Z = n ∧
      Recovers (ZMod 6) (Fam (ZMod 6) Q (fun _ : Unit => Z))} 12 := by
  intro least
  obtain ⟨card, rec⟩ := recovers_six orbit
  have : 12 ≤ 11 := least.2 ⟨Mix 3 2, inferInstance,
    inferInstanceAs (AddAction (ZMod (3 * 2)) (Mix 3 2)), card, rec⟩
  omega

end Cyclic

end CopiasYPunto

#print axioms CopiasYPunto.single_of_local
#print axioms CopiasYPunto.recovers_fold
#print axioms CopiasYPunto.card_fold
#print axioms CopiasYPunto.recovers_coprime
#print axioms CopiasYPunto.recovers_six
#print axioms CopiasYPunto.two_regular_not_least_six
