/-
Copyright (c) 2027 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.Sobreyecciones
public import Mathlib.Tactic.DeriveFintype

/-!
# Which surjective arrows of the pair four and three recover the terms

Idea: one reading and one erasing map leave the ternary sum compatible. A second slope, a second kept copy or
an automorphism that changes one of them removes it.

Scope: the added objects are two copies of a one-bit action, written as pairs `(copy, bit)`, and one copy
plus a fixed point. The eighteen surjective arrows among them and onto the one-bit panel object are
coded by `Cod`. The two surjections of the panel object onto itself belong to the panel and are not counted.

Open: the same question for other pairs of added objects.

## Main results

* `exhaustive_across`, `exhaustive_out`, `no_into`: the codes list every valid arrow among these
  objects.
* `recovers_iff`: a set of coded arrows recovers the terms exactly when it satisfies `Crit`.
* `count_three`, `minimal_iff`: the minimal recovering sets are the 128 triples satisfying `Crit`.
* `two_never`: no two valid arrows suffice, whatever panel objects they reach.
-/

@[expose] public section

namespace SobreyeccionesCuatroTres

open Aridades CuatroEstados CuatroYTres Sobreyecciones Finset Function

variable {I J : Type} {C : SetOf I} {a : V I →+ B}

def pairs (a : V I →+ B) : Device I where
  X := B × B
  run := move a
  law := by
    constructor
    · rintro ⟨c, b⟩
      simp [move]
    · rintro u w ⟨c, b⟩
      simp [move, add_assoc, add_comm (a w)]

def duoC (a : V I →+ B) : Bool → Device I
  | false => pairs a
  | true => threePlus a

inductive Cod
  | g (d α β : B)
  | h (β : B)
  | p (s t : B)
  | e (k c : B)
  deriving DecidableEq, Fintype

def gmap (d α β : B) (z : B × B) : B × B := (z.1 + d, z.2 + α * z.1 + β)

def hmap (β : B) : Option B → Option B := Option.map (· + β)

def pmap (s t : B) (z : B × B) : B := z.2 + s + t * z.1

def emap (k c : B) (z : B × B) : Option B := if z.1 = c then some (z.2 + k) else none

def flecha (s : C (single a)) : Cod → Flecha C (duoC a)
  | .g d α β => .across false false (gmap d α β)
  | .h β => .across true true (hmap β)
  | .p s' t => .out false (single a) s (pmap s' t)
  | .e k c => .across false true (emap k c)

def arrows (s : C (single a)) (T : Finset Cod) : Set (Flecha C (duoC a)) := flecha s '' ↑T

theorem eighteen : Fintype.card Cod = 18 := by decide +kernel

theorem gmap_move (d α β u : B) (z : B × B) :
    gmap d α β (z.1, z.2 + u) = ((gmap d α β z).1, (gmap d α β z).2 + u) := by
  revert d α β u z; decide +kernel

theorem hmap_move (β u : B) (y : Option B) :
    hmap β (y.map (· + u)) = (hmap β y).map (· + u) := by
  revert β u y; decide +kernel

theorem pmap_move (s t u : B) (z : B × B) : pmap s t (z.1, z.2 + u) = pmap s t z + u := by
  revert s t u z; decide +kernel

theorem emap_move (k c u : B) (z : B × B) :
    emap k c (z.1, z.2 + u) = (emap k c z).map (· + u) := by
  revert k c u z; decide +kernel

theorem flecha_valid (s : C (single a)) (c : Cod) : Valid (flecha s c) := by
  cases c with
  | g d α β =>
    have sur : ∀ d α β : B, Surjective (gmap d α β) := by decide +kernel
    exact ⟨fun v z => gmap_move d α β (a v) z, sur d α β⟩
  | h β =>
    have sur : ∀ β : B, Surjective (hmap β) := by decide +kernel
    exact ⟨fun v y => hmap_move β (a v) y, sur β⟩
  | p s' t =>
    have sur : ∀ s t : B, Surjective (pmap s t) := by decide +kernel
    exact ⟨fun v z => pmap_move s' t (a v) z, sur s' t⟩
  | e k c =>
    have sur : ∀ k c : B, Surjective (emap k c) := by decide +kernel
    exact ⟨fun v z => emap_move k c (a v) z, sur k c⟩

/-! ### The list is exhaustive -/

theorem list_g : ∀ f : B × B → B × B,
    (∀ (u : B) z, f (z.1, z.2 + u) = ((f z).1, (f z).2 + u)) → Surjective f →
    ∃ d α β : B, ∀ z, gmap d α β z = f z := by
  intro f eq sur
  have h (z : B × B) : f z = ((f (z.1, 0)).1, (f (z.1, 0)).2 + z.2) := by
    have e := eq z.2 (z.1, 0)
    rwa [zero_add] at e
  have ne : (f (0, 0)).1 ≠ (f (1, 0)).1 := by
    intro e
    obtain ⟨x, hx⟩ := sur ((f (0, 0)).1 + 1, 0)
    have q : (f x).1 = (f (0, 0)).1 + 1 := congrArg Prod.fst hx
    rw [h x] at q
    have same : (f (x.1, 0)).1 = (f (0, 0)).1 := by
      rcases bits x.1 with k | k <;> rw [k]
      exact e.symm
    change (f (x.1, 0)).1 = (f (0, 0)).1 + 1 at q
    rw [same] at q
    have no : ∀ t : B, t ≠ t + 1 := by decide +kernel
    exact no _ q
  refine ⟨(f (0, 0)).1, (f (0, 0)).2 + (f (1, 0)).2, (f (0, 0)).2, fun z => ?_⟩
  have first : ∀ x y : B, x ≠ y → 1 + x = y := by decide +kernel
  have second : ∀ b k m : B, b + (k + m) + k = m + b := by decide +kernel
  rw [h z]
  rcases z with ⟨c, b⟩
  rcases bits c with rfl | rfl
  · refine Prod.ext (zero_add _) ?_
    change b + (_ + _) * 0 + (f (0, 0)).2 = (f (0, 0)).2 + b
    rw [mul_zero, add_zero, add_comm]
  · refine Prod.ext (first _ _ ne) ?_
    change b + (_ + _) * 1 + (f (0, 0)).2 = (f (1, 0)).2 + b
    rw [mul_one]
    exact second _ _ _

theorem list_h : ∀ f : Option B → Option B,
    (∀ (u : B) y, f (y.map (· + u)) = (f y).map (· + u)) → Surjective f →
    ∃ β : B, ∀ y, hmap β y = f y := by decide +kernel

theorem list_p : ∀ f : B × B → B,
    (∀ (u : B) z, f (z.1, z.2 + u) = f z + u) → ∃ s t : B, ∀ z, pmap s t z = f z := by
  decide +kernel

theorem list_e : ∀ f : B × B → Option B,
    (∀ (u : B) z, f (z.1, z.2 + u) = (f z).map (· + u)) → Surjective f →
    ∃ k c : B, ∀ z, emap k c z = f z := by decide +kernel

theorem no_grow : ¬ ∃ f : Option B → B × B, Surjective f := by
  rintro ⟨f, hf⟩
  have h := Fintype.card_le_of_surjective f hf
  simp [B, ZMod.card] at h

theorem onto_bit (P : Panel C) (s : C (single a)) (u : B) : ∃ v, a v = u := P.trans _ s u

theorem exhaustive_emap (P : Panel C) (s : C (single a)) (f : B × B → Option B)
    (r : Respects (move (K := B) a) (threePlus a).run f) (sur : Surjective f) :
    ∃ k c : B, f = emap k c := by
  obtain ⟨k, c, h⟩ := list_e f (fun u z => by
    obtain ⟨v, rfl⟩ := onto_bit P s u
    exact r v z) sur
  exact ⟨k, c, (funext h).symm⟩

theorem exhaustive_across (P : Panel C) (s : C (single a)) (i k : Bool)
    (f : (duoC a i).X → (duoC a k).X) (v : Valid (C := C) (.across i k f)) :
    ∃ c, flecha s c = .across i k f := by
  obtain ⟨r, sur⟩ := v
  cases i <;> cases k
  · obtain ⟨d, α, β, h⟩ := list_g f (fun u z => by
      obtain ⟨w, rfl⟩ := onto_bit P s u
      exact r w z) sur
    exact ⟨.g d α β, congrArg (Flecha.across false false) (funext h)⟩
  · obtain ⟨k, c, h⟩ := exhaustive_emap P s f r sur
    exact ⟨.e k c, by rw [h]; rfl⟩
  · exact (no_grow ⟨f, sur⟩).elim
  · obtain ⟨β, h⟩ := list_h f (fun u y => by
      obtain ⟨w, rfl⟩ := onto_bit P s u
      exact r w y) sur
    exact ⟨.h β, congrArg (Flecha.across true true) (funext h)⟩

/-- An equivariant map out of the three-state object sends everything to a panel object on which the
fixed point stays fixed, so that object is trivial. -/
theorem out_true (P : Panel C) (T : Obj I) (t : C T) (f : Option B → T.X)
    (r : Respects (threePlus a).run (step T) f) : Subsingleton T.X := by
  have fx : Fixed (threePlus a).run none := fun _ => rfl
  exact trans_small (step_trans T (P.trans _ t)) (fixed_map r fx)

theorem exhaustive_out (P : Panel C) (s : C (single a)) (i : Bool)
    (f : (duoC a i).X → B) (v : Valid (C := C) (D := duoC a) (.out i (single a) s f)) :
    ∃ c, flecha s c = .out i (single a) s f := by
  obtain ⟨r, _⟩ := v
  cases i
  · obtain ⟨k, t, h⟩ := list_p f (fun u z => by
      obtain ⟨w, rfl⟩ := onto_bit P s u
      exact r w z)
    exact ⟨.p k t, congrArg (Flecha.out false (single a) s) (funext h)⟩
  · have : Subsingleton B := out_true P (single a) s f r
    exact absurd (Subsingleton.elim (0 : B) 1) zero_ne_one

theorem no_into_true (P : Panel C) (T : Obj I) (t : C T) (f : T.X → Option B)
    (r : Respects (step T) (threePlus a).run f) (sur : Surjective f) : False := by
  have fx : Fixed (threePlus a).run none := fun _ => rfl
  have : Subsingleton (Option B) := trans_small (transitive_of (P.trans _ t) r sur) fx
  exact Option.some_ne_none (0 : B) (Subsingleton.elim _ _)

theorem no_into_false (P : Panel C) (T : Obj I) (t : C T) (f : T.X → B × B)
    (r : Respects (step T) (move (K := B) a) f) (sur : Surjective f) : False := by
  obtain ⟨v, hv⟩ := transitive_of (P.trans _ t) r sur (0, 0) (1, 0)
  exact zero_ne_one (congrArg Prod.fst hv)

theorem no_into (P : Panel C) (T : Obj I) (t : C T) (i : Bool) (f : T.X → (duoC a i).X) :
    ¬ Valid (C := C) (D := duoC a) (.into T t i f) := by
  rintro ⟨r, sur⟩
  cases i
  · exact no_into_false P T t f r sur
  · exact no_into_true P T t f r sur

/-! ### The criterion -/

def slope : Cod → Option B
  | .p _ t => some t
  | _ => none

def kept : Cod → Option B
  | .e _ c => some c
  | _ => none

def moves : Cod → Bool
  | .g d α _ => decide (d = 1 ∨ α = 1)
  | _ => false

def Crit (T : Finset Cod) : Prop :=
  (∃ x ∈ T, (slope x).isSome) ∧ (∃ x ∈ T, (kept x).isSome) ∧
    (((∃ x ∈ T, slope x = some 0) ∧ (∃ x ∈ T, slope x = some 1)) ∨
      ((∃ x ∈ T, kept x = some 0) ∧ (∃ x ∈ T, kept x = some 1)) ∨
      ∃ x ∈ T, moves x = true)

instance : DecidablePred Crit := fun T => by
  unfold Crit
  infer_instance

theorem slope_some {x : Cod} {t : B} (h : slope x = some t) : ∃ s, x = .p s t := by
  cases x <;> simp [slope] at h
  subst h
  exact ⟨_, rfl⟩

theorem kept_some {x : Cod} {c : B} (h : kept x = some c) : ∃ k, x = .e k c := by
  cases x <;> simp [kept] at h
  subst h
  exact ⟨_, rfl⟩

theorem moves_true {x : Cod} (h : moves x = true) : ∃ d α β, x = .g d α β ∧ (d = 1 ∨ α = 1) := by
  cases x <;> simp [moves] at h
  exact ⟨_, _, _, rfl, h⟩

theorem both_bits {Q : B → Prop} (h0 : Q 0) (h1 : Q 1) (c : B) : Q c := by
  rcases bits c with rfl | rfl <;> assumption

theorem copy_shift (k c β : B) (z : B × B) :
    emap k c (gmap 1 0 β z) = emap (k + β) (c + 1) z := by
  revert k c β z; decide +kernel

theorem slope_shift (d β k t : B) (z : B × B) :
    pmap k t (gmap d 1 β z) = pmap (k + β + t * d) (t + 1) z := by
  revert d β k t z; decide +kernel

theorem recovers_of_crit [Nontrivial I] (P : Panel C) (s : C (single a)) (T : Finset Cod)
    (crit : Crit T) : Recovers (arrows s T) := by
  classical
  intro J _ F G nat hold
  obtain ⟨S, v, odd, law⟩ := normal P nat
  let q : Op J (B × B) := G false
  let l : Op J (Option B) := G true
  have fa (y : J → B) : F (single a) s y = a v + ∑ j ∈ S, y j := by
    rw [law]
    rfl
  have use (c : Cod) (m : c ∈ T) : Holds F G (flecha s c) := hold _ ⟨c, m, rfl⟩
  let Reads (t : B) : Prop := ∃ k, ∀ x, pmap k t (q x) = a v + ∑ j ∈ S, pmap k t (x j)
  let Keeps (c : B) : Prop := ∃ k, ∀ x, emap k c (q x) = l (fun j => emap k c (x j))
  have readsP (k t : B) (m : Cod.p k t ∈ T) : Reads t :=
    ⟨k, fun x => (use _ m x).trans (fa _)⟩
  have keepsE (k c : B) (m : Cod.e k c ∈ T) : Keeps c := ⟨k, use _ m⟩
  obtain ⟨⟨xp, mp, ip⟩, ⟨xe, me, ie⟩, alt⟩ := crit
  have anyR : ∃ t, Reads t := by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ip
    obtain ⟨k, rfl⟩ := slope_some ht
    exact ⟨t, readsP k t mp⟩
  have anyE : ∃ c, Keeps c := by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ie
    obtain ⟨k, rfl⟩ := kept_some hc
    exact ⟨c, keepsE k c me⟩
  have two : (Reads 0 ∧ Reads 1) ∨ (Keeps 0 ∧ Keeps 1) := by
    rcases alt with ⟨⟨x, mx, hx⟩, ⟨y, my, hy⟩⟩ | ⟨⟨x, mx, hx⟩, ⟨y, my, hy⟩⟩ | ⟨x, mx, hx⟩
    · obtain ⟨k, rfl⟩ := slope_some hx
      obtain ⟨k', rfl⟩ := slope_some hy
      exact Or.inl ⟨readsP _ _ mx, readsP _ _ my⟩
    · obtain ⟨k, rfl⟩ := kept_some hx
      obtain ⟨k', rfl⟩ := kept_some hy
      exact Or.inr ⟨keepsE _ _ mx, keepsE _ _ my⟩
    · obtain ⟨d, α, β, rfl, h⟩ := moves_true hx
      have gq (x : J → B × B) : gmap d α β (q x) = q (fun j => gmap d α β (x j)) := use _ mx x
      rcases bits α with rfl | rfl
      · have d1 : d = 1 := h.resolve_right zero_ne_one
        subst d1
        have next (c : B) (kc : Keeps c) : Keeps (c + 1) := by
          obtain ⟨k, hk⟩ := kc
          refine ⟨k + β, fun x => ?_⟩
          rw [← copy_shift, gq, hk]
          simp only [copy_shift]
        obtain ⟨c, kc⟩ := anyE
        have n := next c kc
        rcases bits c with rfl | rfl
        · exact Or.inr ⟨kc, by rwa [zero_add] at n⟩
        · exact Or.inr ⟨by rwa [show (1 : B) + 1 = 0 from twice 1] at n, kc⟩
      · have next (t : B) (rt : Reads t) : Reads (t + 1) := by
          obtain ⟨k, hk⟩ := rt
          refine ⟨k + β + t * d, fun x => ?_⟩
          rw [← slope_shift, gq, hk]
          simp only [slope_shift]
        obtain ⟨t, rt⟩ := anyR
        have n := next t rt
        rcases bits t with rfl | rfl
        · exact Or.inl ⟨rt, by rwa [zero_add] at n⟩
        · exact Or.inl ⟨by rwa [show (1 : B) + 1 = 0 from twice 1] at n, rt⟩
  -- one active input, and the copy of the output is the copy of that input
  have one : ∃ j, S = {j} ∧ ∀ x, (q x).1 = (x j).1 := by
    have oddc := odd
    rw [Nat.odd_iff] at oddc
    have finish (le : S.card ≤ 1) : ∃ j, S = {j} :=
      card_eq_one.mp (show S.card = 1 by omega)
    have dsum (i : J) (m : i ∈ S) : ∑ j ∈ S, delta i j = 1 := by
      simp [delta, m]
    rcases two with ⟨⟨k0, r0⟩, ⟨k1, r1⟩⟩ | ⟨h0, h1⟩
    · have val (x : J → B × B) :
          q x = (∑ j ∈ S, (x j).1, a v + ∑ j ∈ S, (x j).2) := by
        have e0 := r0 x
        have e1 := r1 x
        simp only [pmap, zero_mul, one_mul, add_zero, sum_add_distrib,
          Aridades.copies twice S odd] at e0 e1
        have b : (q x).2 = a v + ∑ j ∈ S, (x j).2 :=
          add_right_cancel (e0.trans (add_assoc _ _ _).symm)
        refine Prod.ext ?_ b
        rw [b] at e1
        refine add_left_cancel (a := a v + (∑ j ∈ S, (x j).2) + k1) (e1.trans ?_)
        abel
      have le : S.card ≤ 1 := by
        by_contra! gt
        obtain ⟨i, hi, k, hk, ik⟩ := one_lt_card.mp gt
        obtain ⟨e, κ, keep⟩ := anyE
        let x : J → B × B := fun j => (e + delta i j + delta k j, 0)
        let y : J → B × B := fun j => (e + delta i j + delta k j, delta i j)
        have same : (fun j => emap κ e (x j)) = fun j => emap κ e (y j) := by
          funext j
          by_cases ji : j = i
          · have n : e + delta i j + delta k j ≠ e := by
              simp [delta, ji, ik]
            simp [x, y, emap, n]
          · simp [x, y, delta, ji]
        have copy : ∑ j ∈ S, (e + delta i j + delta k j) = e := by
          rw [sum_add_distrib, sum_add_distrib, Aridades.copies twice S odd, dsum i hi,
            dsum k hk, add_assoc, twice, add_zero]
        have eq : emap κ e (q x) = emap κ e (q y) := by
          rw [keep, keep, same]
        have qx : q x = (e, a v) := by
          rw [val]
          exact Prod.ext copy (by simp [x])
        have qy : q y = (e, a v + 1) := by
          rw [val]
          exact Prod.ext copy (congrArg (a v + ·) (dsum i hi))
        rw [qx, qy] at eq
        simp [emap] at eq
      obtain ⟨j, hj⟩ := finish le
      refine ⟨j, hj, fun x => ?_⟩
      rw [val, hj, sum_singleton]
    · obtain ⟨t, k, rd⟩ := anyR
      have copy (x : J → B × B) (j : J) (m : j ∈ S) : (q x).1 = (x j).1 := by
        by_contra ne
        obtain ⟨κ, keep⟩ : Keeps (q x).1 := both_bits (Q := Keeps) h0 h1 _
        let y : J → B × B := fun i => ((x i).1, (x i).2 + delta j i)
        have same : (fun i => emap κ (q x).1 (x i)) = fun i => emap κ (q x).1 (y i) := by
          funext i
          by_cases ij : i = j
          · have n : (x i).1 ≠ (q x).1 := by rw [ij]; exact Ne.symm ne
            simp [y, emap, n]
          · simp [y, delta, ij]
        have eq : emap κ (q x).1 (q x) = emap κ (q x).1 (q y) := by
          rw [keep, keep, same]
        have stay : q y = q x := by
          have inj : ∀ (c κ : B) (z w : B × B), z.1 = c → emap κ c z = emap κ c w → w = z := by
            decide +kernel
          exact inj _ κ _ _ rfl eq
        have ry := rd y
        have flip (i : J) : pmap k t (y i) = pmap k t (x i) + delta j i := by
          simp only [pmap, y]
          abel
        rw [stay, rd x] at ry
        simp only [flip, sum_add_distrib, dsum j m, ← add_assoc] at ry
        exact one_ne_zero (left_eq_add.mp ry)
      have le : S.card ≤ 1 := by
        by_contra! gt
        obtain ⟨i, hi, m, hm, im⟩ := one_lt_card.mp gt
        let x : J → B × B := fun j => (delta i j, 0)
        have h := (copy x i hi).symm.trans (copy x m hm)
        simp [x, delta, im.symm] at h
      obtain ⟨j, hj⟩ := finish le
      exact ⟨j, hj, fun x => copy x j (by rw [hj]; exact mem_singleton_self j)⟩
  obtain ⟨j, hS, copy⟩ := one
  have qval (x : J → B × B) : q x = move a v (x j) := by
    obtain ⟨t, k, rd⟩ := anyR
    have e := rd x
    rw [hS, sum_singleton] at e
    refine Prod.ext (copy x) ?_
    have bit : ∀ (u k t : B) (z w : B × B), z.1 = w.1 → pmap k t z = u + pmap k t w →
        z.2 = w.2 + u := by decide +kernel
    exact bit _ _ _ _ _ (copy x) e
  have p : ∀ T t (x : J → T.X), F T t x = step T v (x j) := by
    intro T t x
    rw [law]
    simp [affine, step, add_comm, hS]
  have lval (y : J → Option B) : l y = (threePlus a).run v (y j) := by
    obtain ⟨c, κ, keep⟩ := anyE
    let lift : Option B → B × B := fun o => o.elim (c + 1, 0) (fun w => (c, w + κ))
    have back : ∀ (c κ : B) (o : Option B),
        emap κ c (o.elim (c + 1, 0) (fun w => (c, w + κ))) = o := by decide +kernel
    have eq : (fun i => emap κ c (lift (y i))) = y := funext fun i => back c κ (y i)
    have h := keep (fun i => lift (y i))
    rw [eq, qval] at h
    rw [← h]
    exact (emap_move κ c (a v) (lift (y j))).trans
      (congrArg (Option.map (· + a v)) (back c κ (y j)))
  refine ⟨j, v, p, fun i x => ?_⟩
  cases i
  · exact qval x
  · exact lval x

/-! ### Necessity: three answers that are not projections -/

def sumL (y : Fin 3 → Option B) : Option B :=
  if ∀ j, (y j).isSome then some (∑ j, (y j).getD 0) else none

def orQ (t e : B) (x : Fin 3 → B × B) : B × B :=
  let c : B := if ∀ j, (x j).1 = e then e else e + 1
  (c, (∑ j, ((x j).2 + t * (x j).1)) + t * c)

theorem fa_triple (s : C (single a)) (y : Fin 3 → B) :
    triple C 0 (single a) s y = ∑ j, y j := by
  change (a 0 + ∑ j, y j) = _
  rw [map_zero, zero_add]

theorem holds_p [Nontrivial I] (s : C (single a)) (G : Answers (duoC a) (Fin 3)) (k t : B)
    (h : ∀ x : Fin 3 → B × B, pmap k t ((show Op (Fin 3) (B × B) from G false) x)
      = ∑ j, pmap k t (x j)) :
    Holds (triple C 0) G (flecha s (.p k t)) :=
  fun x => (h x).trans (fa_triple s _).symm

theorem crit_of_recovers [Nontrivial I] (P : Panel C) (s : C (single a)) (T : Finset Cod)
    (ok : Recovers (arrows s T)) : Crit T := by
  classical
  by_contra bad
  by_cases hp : ∃ x ∈ T, (slope x).isSome
  swap
  · refine escape P (S := arrows s T) (fun _ x => x 0) ?_ ok
    rintro f ⟨c, m, rfl⟩
    cases c with
    | p k t => exact (hp ⟨_, m, rfl⟩).elim
    | g d α β => exact fun _ => rfl
    | h β => exact fun _ => rfl
    | e k c => exact fun _ => rfl
  by_cases he : ∃ x ∈ T, (kept x).isSome
  swap
  · let G : Answers (duoC a) (Fin 3) := fun i => match i with
      | false => show Op (Fin 3) (B × B) from fun x => ∑ j, x j
      | true => fun x => x 0
    refine escape P (S := arrows s T) G ?_ ok
    rintro f ⟨c, m, rfl⟩
    cases c with
    | p k t =>
      refine holds_p s G k t fun x => ?_
      have h : ∀ (k t : B) (x : Fin 3 → B × B), pmap k t (∑ j, x j) = ∑ j, pmap k t (x j) := by
        decide +kernel
      exact h k t x
    | g d α β =>
      have h : ∀ (d α β : B) (x : Fin 3 → B × B),
          gmap d α β (∑ j, x j) = ∑ j, gmap d α β (x j) := by decide +kernel
      exact h d α β
    | h β => exact fun _ => rfl
    | e k c => exact (he ⟨_, m, rfl⟩).elim
  obtain ⟨xp, mp, ip⟩ := hp
  obtain ⟨xe, me, ie⟩ := he
  obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.mp ip
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp ie
  have slopes (x) (m : x ∈ T) (t : B) (h : slope x = some t) : t = t0 := by
    by_contra ne
    refine bad ⟨⟨xp, mp, ip⟩, ⟨xe, me, ie⟩, Or.inl ?_⟩
    have two : ∀ u w : B, u ≠ w → (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) := by decide +kernel
    rcases two _ _ ne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨x, m, h⟩, ⟨xp, mp, ht0⟩⟩
    · exact ⟨⟨xp, mp, ht0⟩, ⟨x, m, h⟩⟩
  have copies (x) (m : x ∈ T) (c : B) (h : kept x = some c) : c = e0 := by
    by_contra ne
    refine bad ⟨⟨xp, mp, ip⟩, ⟨xe, me, ie⟩, Or.inr (Or.inl ?_)⟩
    have two : ∀ u w : B, u ≠ w → (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) := by decide +kernel
    rcases two _ _ ne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨x, m, h⟩, ⟨xe, me, he0⟩⟩
    · exact ⟨⟨xe, me, he0⟩, ⟨x, m, h⟩⟩
  have still (x) (m : x ∈ T) : moves x = false := by
    by_contra h
    exact bad ⟨⟨xp, mp, ip⟩, ⟨xe, me, ie⟩, Or.inr (Or.inr ⟨x, m, by simpa using h⟩)⟩
  let G : Answers (duoC a) (Fin 3) := fun i => match i with
    | false => orQ t0 e0
    | true => sumL
  refine escape P (S := arrows s T) G ?_ ok
  rintro f ⟨c, m, rfl⟩
  cases c with
  | p k t =>
    obtain rfl := slopes _ m t rfl
    refine holds_p s G k t fun x => ?_
    have h : ∀ (t e k : B) (x : Fin 3 → B × B),
        pmap k t (orQ t e x) = ∑ j, pmap k t (x j) := by decide +kernel
    exact h t e0 k x
  | g d α β =>
    have st := still _ m
    simp only [moves, decide_eq_false_iff_not, not_or] at st
    have d0 : d = 0 := (bits d).resolve_right st.1
    have a0 : α = 0 := (bits α).resolve_right st.2
    subst d0 a0
    have h : ∀ (t e β : B) (x : Fin 3 → B × B),
        gmap 0 0 β (orQ t e x) = orQ t e (fun j => gmap 0 0 β (x j)) := by decide +kernel
    exact h t0 e0 β
  | h β =>
    have h : ∀ (β : B) (y : Fin 3 → Option B), hmap β (sumL y) = sumL (fun j => hmap β (y j)) := by
      decide +kernel
    exact h β
  | e k c =>
    obtain rfl := copies _ m c rfl
    have h : ∀ (t e k : B) (x : Fin 3 → B × B),
        emap k e (orQ t e x) = sumL (fun j => emap k e (x j)) := by decide +kernel
    exact h t0 c k

/-- The criterion: which of the eighteen arrows recover the terms. -/
theorem recovers_iff [Nontrivial I] (P : Panel C) (s : C (single a)) (T : Finset Cod) :
    Recovers (arrows s T) ↔ Crit T :=
  ⟨crit_of_recovers P s T, recovers_of_crit P s T⟩

/-! ### Minimal sets -/

theorem triple_inside (T : Finset Cod) (h : Crit T) :
    ∃ U ⊆ T, U.card = 3 ∧ Crit U := by
  obtain ⟨⟨xp, mp, ip⟩, ⟨xe, me, ie⟩, alt⟩ := h
  have build (x y z : Cod) (mx : x ∈ T) (my : y ∈ T) (mz : z ∈ T) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) (c : Crit {x, y, z}) : ∃ U ⊆ T, U.card = 3 ∧ Crit U := by
    refine ⟨{x, y, z}, ?_, card_eq_three.mpr ⟨x, y, z, xy, xz, yz, rfl⟩, c⟩
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have pe (u w : Cod) (hu : (slope u).isSome) (hw : (kept w).isSome) : u ≠ w := by
    rintro rfl
    cases u <;> simp [slope, kept] at hu hw
  rcases alt with ⟨⟨x, mx, hx⟩, ⟨y, my, hy⟩⟩ | ⟨⟨x, mx, hx⟩, ⟨y, my, hy⟩⟩ | ⟨x, mx, hx⟩
  · have xy : x ≠ y := by
      rintro rfl
      exact zero_ne_one (Option.some.inj (hx.symm.trans hy))
    refine build x y xe mx my me xy (pe _ _ (by rw [hx]; rfl) ie) (pe _ _ (by rw [hy]; rfl) ie) ?_
    refine ⟨⟨x, by simp, by rw [hx]; rfl⟩, ⟨xe, by simp, ie⟩,
      Or.inl ⟨⟨x, by simp, hx⟩, ⟨y, by simp, hy⟩⟩⟩
  · have xy : x ≠ y := by
      rintro rfl
      exact zero_ne_one (Option.some.inj (hx.symm.trans hy))
    refine build xp x y mp mx my (pe _ _ ip (by rw [hx]; rfl)) (pe _ _ ip (by rw [hy]; rfl)) xy ?_
    refine ⟨⟨xp, by simp, ip⟩, ⟨x, by simp, by rw [hx]; rfl⟩,
      Or.inr (Or.inl ⟨⟨x, by simp, hx⟩, ⟨y, by simp, hy⟩⟩)⟩
  · obtain ⟨d, α, β, rfl, _⟩ := moves_true hx
    have gp : Cod.g d α β ≠ xp := by
      rintro rfl
      simp [slope] at ip
    have ge : Cod.g d α β ≠ xe := by
      rintro rfl
      simp [kept] at ie
    refine build xp xe (.g d α β) mp me mx (pe _ _ ip ie) gp.symm ge.symm ?_
    exact ⟨⟨xp, by simp, ip⟩, ⟨xe, by simp, ie⟩, Or.inr (Or.inr ⟨_, by simp, hx⟩)⟩

theorem three_le {T : Finset Cod} (h : Crit T) : 3 ≤ T.card := by
  obtain ⟨U, sub, card, _⟩ := triple_inside T h
  exact card ▸ card_le_card sub

theorem crit_mono {U T : Finset Cod} (sub : U ⊆ T) (h : Crit U) : Crit T := by
  obtain ⟨⟨x, m, i⟩, ⟨y, n, j⟩, alt⟩ := h
  refine ⟨⟨x, sub m, i⟩, ⟨y, sub n, j⟩, ?_⟩
  have up (Q : Cod → Prop) : (∃ x ∈ U, Q x) → ∃ x ∈ T, Q x :=
    fun ⟨z, mz, hz⟩ => ⟨z, sub mz, hz⟩
  exact alt.imp (And.imp (up _) (up _)) (Or.imp (And.imp (up _) (up _)) (up _))

theorem minimal_iff (T : Finset Cod) :
    (Crit T ∧ ∀ U ⊂ T, ¬ Crit U) ↔ T.card = 3 ∧ Crit T := by
  constructor
  · rintro ⟨c, min⟩
    obtain ⟨U, sub, card, cu⟩ := triple_inside T c
    rcases eq_or_ssubset_of_subset sub with rfl | ss
    · exact ⟨card, c⟩
    · exact (min U ss cu).elim
  · rintro ⟨card, c⟩
    refine ⟨c, fun U ss cu => ?_⟩
    obtain ⟨W, sub, cw, _⟩ := triple_inside U cu
    have h1 := card_le_card sub
    have h2 := card_lt_card ss
    omega

theorem count_three : (((univ : Finset Cod).powersetCard 3).filter Crit).card = 128 := by
  decide +kernel

/-! ### Two arrows never suffice -/

/-- An arrow from the two copies to a nontrivial panel object together with an erasing arrow. -/
theorem pair_never [Nontrivial I] (P : Panel C) (s : C (single a)) (Tp : Obj I) (t : C Tp)
    (ph : B × B → Tp.X) (r : Respects (move (K := B) a) (step Tp) ph)
    (eh : B × B → Option B) (re : Respects (move (K := B) a) (threePlus a).run eh)
    (se : Surjective eh) (S : Set (Flecha C (duoC a)))
    (only : ∀ f ∈ S, f = .out false Tp t ph ∨ f = .across false true eh) : ¬ Recovers S := by
  classical
  obtain ⟨κ, c, rfl⟩ := exhaustive_emap P s eh re se
  choose lift hlift using onto_bit P s
  have moveP (d u : B) : ph (d, u) = ph (d, 0) + Tp.e (lift u) := by
    have h := r (lift u) (d, 0)
    change ph (d, 0 + a (lift u)) = ph (d, 0) + Tp.e (lift u) at h
    rwa [zero_add, hlift] at h
  have onto (d : B) (y : Tp.X) : ∃ u, ph (d, u) = y := by
    obtain ⟨w, hw⟩ := P.trans _ t (y - ph (d, 0))
    refine ⟨a w, ?_⟩
    have h := r w (d, 0)
    change ph (d, 0 + a w) = ph (d, 0) + Tp.e w at h
    rw [zero_add, hw] at h
    rw [h]
    abel
  have found (x : Fin 3 → B × B) : ∃ z : B × B,
      emap κ c z = sumL (fun j => emap κ c (x j)) ∧
      ph z = triple C 0 Tp t (fun j => ph (x j)) := by
    have rhs : triple C 0 Tp t (fun j => ph (x j)) = ∑ j, ph (x j) := by
      change (Tp.e 0 + ∑ j, ph (x j)) = _
      rw [map_zero, zero_add]
    rw [rhs]
    by_cases all : ∀ j, (x j).1 = c
    · have val : sumL (fun j => emap κ c (x j)) = some ((∑ j, (x j).2) + κ) := by
        have h : ∀ (κ c : B) (x : Fin 3 → B × B), (∀ j, (x j).1 = c) →
            sumL (fun j => emap κ c (x j)) = some ((∑ j, (x j).2) + κ) := by decide +kernel
        exact h κ c x all
      refine ⟨(c, ∑ j, (x j).2), by rw [val]; simp [emap], ?_⟩
      have each (j : Fin 3) : ph (x j) = ph (c, 0) + Tp.e (lift (x j).2) := by
        rw [← moveP, ← all j]
      have total : ph (c, ∑ j, (x j).2) = ph (c, 0) + Tp.e (∑ j, lift (x j).2) := by
        have h := r (∑ j, lift (x j).2) (c, 0)
        change ph (c, 0 + a (∑ j, lift (x j).2))
          = ph (c, 0) + Tp.e (∑ j, lift (x j).2) at h
        rw [zero_add, map_sum] at h
        simp only [hlift] at h
        exact h
      rw [total, map_sum]
      simp only [each, sum_add_distrib]
      rw [Aridades.copies Tp.two (univ : Finset (Fin 3)) (by decide)]
    · obtain ⟨u, hu⟩ := onto (c + 1) (∑ j, ph (x j))
      refine ⟨(c + 1, u), ?_, hu⟩
      have n : c + 1 ≠ c := by
        have h : ∀ c : B, c + 1 ≠ c := by decide +kernel
        exact h c
      have val : sumL (fun j => emap κ c (x j)) = none := by
        refine ite_eq_right fun h => all fun j => ?_
        have q := h j
        by_contra ne
        simp [emap, ne] at q
      rw [val]
      simp [emap, n]
  let G : Answers (duoC a) (Fin 3) := fun i => match i with
    | false => show Op (Fin 3) (B × B) from fun x => (found x).choose
    | true => sumL
  refine escape P (S := S) G fun f m => ?_
  rcases only f m with rfl | rfl
  · exact fun x => (found x).choose_spec.2
  · exact fun x => (found x).choose_spec.1

/-- No two surjective arrows recover the terms on the pair four and three, whatever panel objects
they reach. -/
theorem two_never [Nontrivial I] (P : Panel C) (s : C (single a)) (f g : Flecha C (duoC a))
    (vf : Valid f) (vg : Valid g) : ¬ Recovers ({f, g} : Set (Flecha C (duoC a))) := by
  classical
  let S : Set (Flecha C (duoC a)) := {f, g}
  have valid : ∀ f' ∈ S, Valid f' := by
    rintro f' (rfl | rfl) <;> assumption
  change ¬ Recovers S
  by_cases hE : ∃ h, Flecha.across (C := C) (D := duoC a) false true h ∈ S
  swap
  · let G : Answers (duoC a) (Fin 3) := fun i => match i with
      | false => answer (duoC a false).run 0
      | true => fun x => x 0
    have four : Fintype.card (duoC a false).X ≤ 4 := by
      change Fintype.card (B × B) ≤ 4
      simp [B, ZMod.card]
    have ex := four_states P four (duoC a false).law (0 : V I)
    refine escape P (S := S) G fun f' m => ?_
    have v := valid f' m
    cases f' with
    | out i T t h =>
      cases i
      · exact ex.out T t h v.1
      · have : Subsingleton T.X := out_true P T t h v.1
        exact fun _ => Subsingleton.elim _ _
    | into T t i h => exact (no_into P T t i h v).elim
    | across i k h =>
      cases i <;> cases k
      · exact ex.self h v.1
      · exact (hE ⟨h, m⟩).elim
      · exact (no_grow ⟨h, v.2⟩).elim
      · exact fun _ => rfl
  by_cases hP : ∃ T t h, Flecha.out (C := C) (D := duoC a) false T t h ∈ S ∧ ¬ Subsingleton T.X
  swap
  · refine escape P (S := S) (fun _ x => x 0) fun f' m => ?_
    have v := valid f' m
    cases f' with
    | out i T t h =>
      have : Subsingleton T.X := by
        cases i
        · by_contra n
          exact hP ⟨T, t, h, m, n⟩
        · exact out_true P T t h v.1
      exact fun _ => Subsingleton.elim _ _
    | into T t i h => exact (no_into P T t i h v).elim
    | across i k h => exact fun _ => rfl
  obtain ⟨eh, mE⟩ := hE
  obtain ⟨T, t, ph, mP, _⟩ := hP
  have vE := valid _ mE
  have vP := valid _ mP
  refine pair_never P s T t ph vP.1 eh vE.1 vE.2 S fun f' m => ?_
  have ne : Flecha.out (C := C) (D := duoC a) false T t ph ≠ .across false true eh :=
    fun h => nomatch h
  rcases m with rfl | rfl <;> rcases mE with h1 | h1 <;> rcases mP with h2 | h2
  all_goals first
    | exact Or.inl h2.symm
    | exact Or.inr h1.symm
    | exact (ne (h2.trans h1.symm)).elim

/-- Three arrows do it: two readings of the copies and one erasing map. -/
theorem three_attained [Nontrivial I] (P : Panel C) (s : C (single a)) :
    Recovers (arrows s {.p 0 0, .p 0 1, .e 0 0}) ∧
    ({.p 0 0, .p 0 1, .e 0 0} : Finset Cod).card = 3 :=
  ⟨recovers_of_crit P s _ (by decide +kernel), by decide +kernel⟩

end SobreyeccionesCuatroTres
