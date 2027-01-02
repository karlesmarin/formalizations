/-
Copyright (c) 2027 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.UnarioPrimoMinimos

/-!
# The cyclic group of order four needs eight added points

Idea: the binary rule `x + 2 g` when `y = g + x`, and `x` when `x`, `y` lie in different orbits, is natural
unless two orbits of exponent four can be told apart. Conversely two regular orbits, read through
`(c, b) ↦ b` and `(c, b) ↦ b + c`, force every operation to be a translated projection.

Scope: the panel is the regular action of `ZMod 4` together with any family of single orbits (for instance its
quotients of two points and one point; the family may be empty). All arities are finite. Naturality is with
respect to all equivariant maps; `forced` shows that the surjective ones already suffice. The lower bound
holds for every abelian group of exponent four with one panel object of exponent four.

Open: other cyclic groups, and groups `(ZMod 4) ^ r` with a panel of several characters, are not treated.

## Main results

* `not_recovers_four`, `exists_large_four`: recovering the terms needs an object of eight points.
* `forced`: two regular orbits and surjective maps force translated projections.
* `recovers_W`: adding `Bool × ZMod 4` recovers the terms.
* `minimum_max_four`, `minimum_total_four`: both minima are eight.
* `classification_four`: one added object of eight points recovers iff it is `Bool × ZMod 4`.
-/

@[expose] public section

namespace CuatroCiclico

open Finset
open UnarioPrimo (IsNatural term term_natural Recovers)

/-! ### Lower bound, for abelian groups of exponent four -/

section Lower

variable {G O : Type} [AddCommGroup G] {X : O → Type} [∀ o, AddAction G (X o)]

/-- The orbit of `x` has exponent four: some `2 • g` moves it. -/
def Full (G : Type) [AddCommGroup G] {Z : Type} [AddAction G Z] (x : Z) : Prop :=
  ∃ g : G, (2 • g) +ᵥ x ≠ x

open scoped Classical in
/-- `-x + 2 y` inside an orbit, the first argument otherwise. -/
noncomputable def rule (o : O) (t : Fin 2 → X o) : X o :=
  if h : ∃ g : G, g +ᵥ t 0 = t 1 then (2 • h.choose) +ᵥ t 0 else t 0

theorem rule_of {o : O} {t : Fin 2 → X o} (g : G) (e : g +ᵥ t 0 = t 1) :
    rule (G := G) o t = (2 • g) +ᵥ t 0 := by
  have h : ∃ g : G, g +ᵥ t 0 = t 1 := ⟨g, e⟩
  rw [rule, dite_eq_left h]
  have q := h.choose_spec.trans e.symm
  generalize h.choose = g' at q
  have fix : (-g + g') +ᵥ t 0 = t 0 := by
    rw [add_vadd, q, neg_vadd_vadd]
  have eq : 2 • g' = 2 • g + ((-g + g') + (-g + g')) := by
    rw [two_nsmul, two_nsmul]
    abel
  rw [eq, add_vadd, add_vadd, fix, fix]

/-- Natural as soon as every object has at most one orbit of exponent four. -/
theorem rule_natural (one : ∀ (o : O) (x y : X o), Full G x → Full G y → ∃ g : G, g +ᵥ x = y) :
    IsNatural (G := G) X (rule (G := G)) := by
  intro o o' h e t
  by_cases c : ∃ g : G, g +ᵥ t 0 = t 1
  · obtain ⟨g, hg⟩ := c
    rw [rule_of g hg, e, rule_of (t := h ∘ t) g]
    · rfl
    · exact (e g (t 0)).symm.trans (congrArg h hg)
  · have left : rule (G := G) o t = t 0 := by rw [rule, dite_eq_right c]
    rw [left]
    by_cases c' : ∃ g : G, g +ᵥ h (t 0) = h (t 1)
    · obtain ⟨g, hg⟩ := c'
      rw [rule_of (t := h ∘ t) g hg]
      change h (t 0) = (2 • g) +ᵥ h (t 0)
      by_contra n
      have n' : (2 • g) +ᵥ h (t 0) ≠ h (t 0) := Ne.symm n
      have f0 : Full G (t 0) := ⟨g, fun z => n' (by rw [← e, z])⟩
      have f1 : Full G (t 1) := ⟨g, fun z => by
        have z' : (2 • g) +ᵥ h (t 1) = h (t 1) := by rw [← e, z]
        rw [← hg, ← add_vadd, add_comm, add_vadd] at z'
        exact n' (vadd_left_cancel g z')⟩
      exact c (one o _ _ f0 f1)
    · rw [rule, dite_eq_right (show ¬∃ g : G, g +ᵥ (h ∘ t) 0 = (h ∘ t) 1 from c')]
      rfl

/-- With at most one orbit of exponent four in each object, and at least one somewhere, terms are not
    recovered. -/
theorem not_recovers_rule (full : ∃ (o : O) (x : X o), Full G x)
    (one : ∀ (o : O) (x y : X o), Full G x → Full G y → ∃ g : G, g +ᵥ x = y) : ¬ Recovers G X := by
  intro rec
  obtain ⟨⟨i, v⟩, h⟩ := (rec (Fin 2)).2 _ (rule_natural one)
  obtain ⟨o, x, g, hg⟩ := full
  have val (t : Fin 2 → X o) (d : G) (hd : d +ᵥ t 0 = t 1) : v +ᵥ t i = (2 • d) +ᵥ t 0 :=
    (congrFun (congrFun h o) t).trans (rule_of d hd)
  have a := val ![x, x] 0 (by simp)
  rw [smul_zero, zero_vadd] at a
  have fix : v +ᵥ x = x := by
    revert a
    fin_cases i <;> simp
  have b := val ![x, g +ᵥ x] g (by simp)
  revert b
  fin_cases i
  · intro b
    change v +ᵥ x = (2 • g) +ᵥ x at b
    exact hg (b.symm.trans fix)
  · intro b
    change v +ᵥ (g +ᵥ x) = (2 • g) +ᵥ x at b
    rw [← add_vadd, add_comm, add_vadd, fix, two_nsmul, add_vadd] at b
    have gx : x = g +ᵥ x := vadd_left_cancel g b
    apply hg
    rw [two_nsmul, add_vadd, ← gx, ← gx]

/-- Two points of exponent four in different orbits span eight points. -/
theorem eight_le_card (h4 : ∀ g : G, (4 : ℕ) • g = 0) {Z : Type} [Fintype Z] [AddAction G Z] (x y : Z)
    (fx : Full G x) (fy : Full G y) (apart : ∀ g : G, g +ᵥ x ≠ y) : 8 ≤ Fintype.card Z := by
  have orbit (z : Z) (g : G) (hg : (2 • g) +ᵥ z ≠ z) :
      Function.Injective fun n : Fin 4 => (n.val • g) +ᵥ z := by
    have m1 : g +ᵥ z ≠ z := fun c => hg (by rw [two_nsmul, add_vadd, c, c])
    have m3 : (3 • g) +ᵥ z ≠ z := by
      intro c
      apply m1
      calc g +ᵥ z = g +ᵥ ((3 • g) +ᵥ z) := by rw [c]
        _ = ((4 : ℕ) • g) +ᵥ z := by rw [← add_vadd, ← succ_nsmul' g 3]
        _ = z := by rw [h4, zero_vadd]
    have small (k : ℕ) (k0 : 0 < k) (k4 : k < 4) : (k • g) +ᵥ z ≠ z := by
      have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl
      · rwa [one_nsmul]
      · exact hg
      · exact m3
    have less (n m : Fin 4) (e : (n.val • g) +ᵥ z = (m.val • g) +ᵥ z) (lt : n.val < m.val) : False := by
      refine small (m.val - n.val) (by omega) (by omega) (vadd_left_cancel (n.val • g) ?_)
      rw [← add_vadd, ← add_nsmul, show n.val + (m.val - n.val) = m.val by omega]
      exact e.symm
    intro n m e
    rcases lt_trichotomy n.val m.val with lt | eq | gt
    · exact (less n m e lt).elim
    · exact Fin.ext eq
    · exact (less m n e.symm gt).elim
  obtain ⟨g, hg⟩ := fx
  obtain ⟨g', hg'⟩ := fy
  let f : Fin 4 ⊕ Fin 4 → Z := Sum.elim (fun n => (n.val • g) +ᵥ x) (fun n => (n.val • g') +ᵥ y)
  have cross (a b : G) : a +ᵥ x ≠ b +ᵥ y := by
    intro e
    refine apart (-b + a) ?_
    rw [add_vadd, e, neg_vadd_vadd]
  have finj : Function.Injective f := by
    rintro (n | n) (m | m) e
    · exact congrArg Sum.inl (orbit x g hg e)
    · exact absurd e (cross _ _)
    · exact absurd e.symm (cross _ _)
    · exact congrArg Sum.inr (orbit y g' hg' e)
  have := Fintype.card_le_of_injective f finj
  simpa using this

end Lower

/-! ### The panel of `ZMod 4` and the added objects -/

variable {K L : Type} {Q : K → Type} {Y : L → Type}

/-- The regular action, the other panel orbits `Q`, and the added objects `Y`. -/
@[reducible] def Fam (Q : K → Type) (Y : L → Type) : Unit ⊕ (K ⊕ L) → Type
  | .inl _ => ZMod 4
  | .inr (.inl k) => Q k
  | .inr (.inr l) => Y l

instance famAction [∀ k, AddAction (ZMod 4) (Q k)] [∀ l, AddAction (ZMod 4) (Y l)] :
    ∀ o, AddAction (ZMod 4) (Fam Q Y o)
  | .inl _ => inferInstanceAs (AddAction (ZMod 4) (ZMod 4))
  | .inr (.inl k) => inferInstanceAs (AddAction (ZMod 4) (Q k))
  | .inr (.inr l) => inferInstanceAs (AddAction (ZMod 4) (Y l))

theorem exp_four (g : ZMod 4) : (4 : ℕ) • g = 0 := by
  revert g
  decide

theorem full_regular : Full (ZMod 4) (Z := ZMod 4) (0 : ZMod 4) :=
  ⟨1, by change (2 • (1 : ZMod 4)) + 0 ≠ 0; decide⟩

variable [∀ k, AddAction (ZMod 4) (Q k)] [∀ l, AddAction (ZMod 4) (Y l)]

/-- If no added object has two orbits of exponent four, terms are not recovered. -/
theorem not_recovers_four (orbit : ∀ k (x y : Q k), ∃ g : ZMod 4, g +ᵥ x = y)
    (one : ∀ l (x y : Y l), Full (ZMod 4) x → Full (ZMod 4) y → ∃ g : ZMod 4, g +ᵥ x = y) :
    ¬ Recovers (ZMod 4) (Fam Q Y) := by
  refine not_recovers_rule ⟨.inl (), (0 : ZMod 4), full_regular⟩ ?_
  rintro (_ | k | l) x y fx fy
  · change ZMod 4 at x y
    exact ⟨y - x, sub_add_cancel y x⟩
  · exact orbit k x y
  · exact one l x y fx fy

/-- Whatever finite objects are added, recovering the terms needs one of them to have eight points. -/
theorem exists_large_four [∀ l, Fintype (Y l)] (orbit : ∀ k (x y : Q k), ∃ g : ZMod 4, g +ᵥ x = y)
    (rec : Recovers (ZMod 4) (Fam Q Y)) : ∃ l, 8 ≤ Fintype.card (Y l) := by
  by_contra c
  push Not at c
  refine not_recovers_four orbit (fun l x y fx fy => ?_) rec
  by_contra n
  have := eight_le_card exp_four x y fx fy (fun g e => n ⟨g, e⟩)
  exact absurd this (not_le.mpr (c l))

/-! ### Two regular orbits -/

/-- Two copies of the regular action. -/
def W : Type := Bool × ZMod 4

instance : Fintype W := inferInstanceAs (Fintype (Bool × ZMod 4))

instance : AddAction (ZMod 4) W where
  vadd g x := (Prod.fst (β := ZMod 4) x, Prod.snd (α := Bool) x + g)
  zero_vadd x := Prod.ext rfl (add_zero (Prod.snd (α := Bool) x))
  add_vadd u v x := Prod.ext rfl (show Prod.snd (α := Bool) x + (u + v) = Prod.snd (α := Bool) x + v + u by
    rw [add_comm u, add_assoc])

theorem card_W : Fintype.card W = 8 := by
  change Fintype.card (Bool × ZMod 4) = 8
  simp

/-- Invariance under all basis steps gives a constant. -/
theorem const_of_steps {J α : Type} [Fintype J] [DecidableEq J] (φ : (J → ZMod 4) → α)
    (step : ∀ i x, φ (x + Pi.single i 1) = φ x) (x : J → ZMod 4) : φ x = φ 0 := by
  have many (i : J) (n : ℕ) (y : J → ZMod 4) : φ (y + n • Pi.single i 1) = φ y := by
    induction n with
    | zero => rw [zero_smul, add_zero]
    | succ n ih => rw [succ_nsmul, ← add_assoc, step, ih]
  have sum (s : Finset J) : φ (∑ i ∈ s, Pi.single i (x i)) = φ 0 := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]
    | insert i s hi ih =>
      have e : Pi.single i (x i) = (x i).val • (Pi.single i 1 : J → ZMod 4) := by
        rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [sum_insert hi, add_comm, e, many, ih]
  rw [← sum univ, univ_sum_single]

/-- A function on `(ZMod 4) ^ J` that commutes with the diagonal translations and moves by `0` or `1` when
    the arguments move by `0` or `1` each is a translated projection. -/
theorem cube {J : Type} [Fintype J] [DecidableEq J] (f : (J → ZMod 4) → ZMod 4)
    (shift : ∀ x g, f (fun j => x j + g) = f x + g)
    (bit : ∀ x (c : J → Bool), f (fun j => x j + if c j then 1 else 0) - f x = 0 ∨
      f (fun j => x j + if c j then 1 else 0) - f x = 1) :
    ∃ i, ∀ x, f x = f 0 + x i := by
  set δ : J → (J → ZMod 4) → ZMod 4 := fun j x => f (x + Pi.single j 1) - f x with hδ
  have ind (x : J → ZMod 4) (c : J → Bool) (y : J → ZMod 4)
      (hy : ∀ j, y j = if c j then 1 else 0) : f (x + y) - f x = 0 ∨ f (x + y) - f x = 1 := by
    have : x + y = fun j => x j + if c j then 1 else 0 := funext fun j => by rw [Pi.add_apply, hy]
    rw [this]
    exact bit x c
  have d01 (j : J) (x : J → ZMod 4) : δ j x = 0 ∨ δ j x = 1 :=
    ind x (fun m => decide (m = j)) _ fun m => by simp [Pi.single_apply]
  have four (j : J) (x : J → ZMod 4) :
      x + Pi.single j 1 + Pi.single j 1 + Pi.single j 1 + Pi.single j 1 = x := by
    have : (Pi.single j 1 + Pi.single j 1 + Pi.single j 1 + Pi.single j 1 : J → ZMod 4) = 0 := by
      rw [← Pi.single_add, ← Pi.single_add, ← Pi.single_add,
        show (1 + 1 + 1 + 1 : ZMod 4) = 0 by decide, Pi.single_zero]
    calc x + Pi.single j 1 + Pi.single j 1 + Pi.single j 1 + Pi.single j 1
        = x + (Pi.single j 1 + Pi.single j 1 + Pi.single j 1 + Pi.single j 1) := by abel
      _ = x := by rw [this, add_zero]
  have same (j : J) (x : J → ZMod 4) : δ j (x + Pi.single j 1) = δ j x := by
    have key : ∀ a b c d : ZMod 4, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
        (d = 0 ∨ d = 1) → a + b + c + d = 0 → b = a := by
      rintro a b c d (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> decide
    refine key _ _ _ _ (d01 j x) (d01 j _) (d01 j (x + Pi.single j 1 + Pi.single j 1))
      (d01 j (x + Pi.single j 1 + Pi.single j 1 + Pi.single j 1)) ?_
    simp only [hδ]
    rw [four]
    abel
  have twice (j : J) (x : J → ZMod 4) : f (x + Pi.single j 1 + Pi.single j 1) = f x + 2 * δ j x := by
    have h := same j x
    simp only [hδ] at h ⊢
    linear_combination h
  have step (j i : J) (x : J → ZMod 4) : δ j (x + Pi.single i 1) = δ j x := by
    by_cases ij : i = j
    · rw [ij]
      exact same j x
    have key : ∀ a a' b b' : ZMod 4, (a = 0 ∨ a = 1) → (a' = 0 ∨ a' = 1) → (b = 0 ∨ b = 1) →
        (b' = 0 ∨ b' = 1) → a' = a + 2 * b' - 2 * b → b' = b := by
      rintro a a' b b' (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> decide
    refine key _ _ _ _ (d01 i x) (d01 i (x + Pi.single j 1 + Pi.single j 1)) (d01 j x) (d01 j _) ?_
    have e : x + Pi.single j 1 + Pi.single j 1 + Pi.single i 1 =
        x + Pi.single i 1 + Pi.single j 1 + Pi.single j 1 := by abel
    have h1 := twice j x
    have h2 := twice j (x + Pi.single i 1)
    rw [← e] at h2
    change f (x + Pi.single j 1 + Pi.single j 1 + Pi.single i 1) -
        f (x + Pi.single j 1 + Pi.single j 1) =
      (f (x + Pi.single i 1) - f x) + 2 * δ j (x + Pi.single i 1) - 2 * δ j x
    rw [h2, h1]
    ring
  set w : J → ZMod 4 := fun j => δ j 0 with hw
  have const (j : J) (x : J → ZMod 4) : δ j x = w j := const_of_steps (δ j) (step j) x
  have affine (x : J → ZMod 4) : f x = f 0 + ∑ j, w j * x j := by
    have lin (y : J → ZMod 4) (i : J) :
        ∑ j, w j * (y + Pi.single i 1 : J → ZMod 4) j = (∑ j, w j * y j) + w i := by
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
      rw [sum_eq_single i (f := fun j => w j * (Pi.single i 1 : J → ZMod 4) j)
        (fun m _ hm => by simp [hm]) (by simp), Pi.single_eq_same, mul_one]
    have h := const_of_steps (fun y => f y - ∑ j, w j * y j) (fun i y => by
      have d : f (y + Pi.single i 1) - f y = w i := const i y
      rw [lin]
      linear_combination d) x
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, sub_zero] at h
    linear_combination h
  have w01 (j : J) : w j = 0 ∨ w j = 1 := d01 j 0
  obtain ⟨i, wi⟩ : ∃ i, w i = 1 := by
    by_contra c
    have z : ∀ j, w j = 0 := fun j => (w01 j).resolve_right fun h => c ⟨j, h⟩
    have h := shift 0 1
    rw [affine (fun j => (0 : J → ZMod 4) j + 1),
      sum_eq_zero fun j _ => by rw [z j, zero_mul], add_zero, left_eq_add] at h
    exact absurd h (by decide : (1 : ZMod 4) ≠ 0)
  refine ⟨i, fun x => ?_⟩
  have only (j : J) (ne : j ≠ i) : w j = 0 := by
    refine (w01 j).resolve_right fun wj => ?_
    have h := ind 0 (fun m => decide (m = i ∨ m = j)) (Pi.single i 1 + Pi.single j 1) fun m => by
      by_cases mi : m = i
      · subst mi
        simp [ne.symm]
      by_cases mj : m = j
      · subst mj
        simp [mi]
      simp [mi, mj]
    have v : f (0 + (Pi.single i 1 + Pi.single j 1)) - f 0 = 2 := by
      have a : f (Pi.single i 1) - f 0 = w i := by
        have := const i 0
        simpa only [hδ, zero_add] using this
      have b : f (Pi.single i 1 + Pi.single j 1) - f (Pi.single i 1) = w j := const j _
      rw [zero_add]
      rw [wi] at a
      rw [wj] at b
      linear_combination a + b
    rw [v] at h
    revert h
    decide
  rw [affine x, sum_eq_single i (fun m _ hm => by rw [only m hm, zero_mul]) (by simp), wi, one_mul]

/-- Commutation with all surjective equivariant maps between members. -/
def IsNaturalOnto {G O J : Type} [AddCommGroup G] (X : O → Type) [∀ o, AddAction G (X o)]
    (F : ∀ o, (J → X o) → X o) : Prop :=
  ∀ o o' (h : X o → X o'), Function.Surjective h → (∀ (g : G) x, h (g +ᵥ x) = g +ᵥ h x) →
    ∀ t, h (F o t) = F o' (h ∘ t)

/-- With `W` added, the surjective maps already force every natural operation to be a term. -/
theorem forced (orbit : ∀ k (x y : Q k), ∃ g : ZMod 4, g +ᵥ x = y) [∀ k, Nonempty (Q k)]
    {J : Type} [Finite J] (F : ∀ o, (J → Fam Q (fun _ : Unit => W) o) → Fam Q (fun _ : Unit => W) o)
    (hF : IsNaturalOnto (G := ZMod 4) (Fam Q (fun _ : Unit => W)) F) :
    ∃ z : J × ZMod 4, term (Fam Q (fun _ : Unit => W)) z.1 z.2 = F := by
  classical
  have := Fintype.ofFinite J
  let A : Unit ⊕ (K ⊕ Unit) := .inl ()
  let V : Unit ⊕ (K ⊕ Unit) := .inr (.inr ())
  let f : (J → ZMod 4) → ZMod 4 := F A
  let g : (J → Bool × ZMod 4) → Bool × ZMod 4 := F V
  have shift (x : J → ZMod 4) (c : ZMod 4) : f (fun j => x j + c) = f x + c := by
    have h := hF A A (fun y : ZMod 4 => y + c) (fun y => ⟨y - c, sub_add_cancel y c⟩)
      (fun u y => add_assoc u (y : ZMod 4) c) x
    exact h.symm
  have read (q : Bool → ZMod 4) (t : J → Bool × ZMod 4) :
      (g t).2 + q (g t).1 = f (fun j => (t j).2 + q (t j).1) :=
    hF V A (fun y : Bool × ZMod 4 => y.2 + q y.1)
      (fun y => ⟨((false, y - q false) : Bool × ZMod 4), sub_add_cancel (G := ZMod 4) y (q false)⟩)
      (fun u y => (show (y : Bool × ZMod 4).2 + u + q y.1 = u + (y.2 + q y.1) by
        rw [add_comm (G := ZMod 4) y.2 u, add_assoc])) t
  let ind : Bool → ZMod 4 := fun c => if c then 1 else 0
  have h0 (t : J → Bool × ZMod 4) : (g t).2 = f (fun j => (t j).2) := by
    simpa only [add_zero] using read (fun _ => 0) t
  have h1 (t : J → Bool × ZMod 4) : (g t).2 + ind (g t).1 = f (fun j => (t j).2 + ind (t j).1) :=
    read ind t
  have bit (x : J → ZMod 4) (c : J → Bool) :
      f (fun j => x j + if c j then 1 else 0) - f x = 0 ∨
        f (fun j => x j + if c j then 1 else 0) - f x = 1 := by
    have a := h0 (fun j => (c j, x j))
    have b := h1 (fun j => (c j, x j))
    rw [a] at b
    change f x + ind (g fun j => (c j, x j)).1 = f (fun j => x j + if c j then 1 else 0) at b
    rw [← b, add_sub_cancel_left]
    generalize (g fun j => (c j, x j)).1 = s
    cases s
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨i, hi⟩ := cube f shift bit
  set d : ZMod 4 := f 0 with hd
  have onA (x : J → ZMod 4) : f x = d + x i := hi x
  have onV (t : J → Bool × ZMod 4) : g t = ((t i).1, (t i).2 + d) := by
    have a : (g t).2 = (t i).2 + d := by rw [h0, onA, add_comm]
    have b : ind (g t).1 = ind (t i).1 := by
      have h := h1 t
      rw [a, onA] at h
      linear_combination h
    refine Prod.ext ?_ a
    revert b
    change ind (g t).1 = ind (t i).1 → (g t).1 = (t i).1
    generalize (g t).1 = s
    generalize (t i).1 = s'
    revert s s'
    decide
  refine ⟨(i, d), ?_⟩
  funext o t
  rcases o with u | k | u
  · exact ((onA t).symm : d + (t i : ZMod 4) = f t)
  · change d +ᵥ (t i : Q k) = F (.inr (.inl k)) t
    obtain ⟨x0⟩ : Nonempty (Q k) := inferInstance
    let q : ZMod 4 → Q k := fun a => a +ᵥ x0
    have choose_ (j : J) : ∃ a : ZMod 4, q a = t j := orbit k x0 (t j)
    choose a ha using choose_
    have h := hF A (.inr (.inl k)) q (fun y => orbit k x0 y)
      (fun u y => add_vadd u (y : ZMod 4) x0) a
    have e : q ∘ a = t := funext ha
    rw [e] at h
    rw [← h]
    change d +ᵥ t i = f a +ᵥ x0
    rw [onA, add_vadd]
    exact congrArg (d +ᵥ ·) (ha i).symm
  · change (((t i : Bool × ZMod 4)).1, ((t i : Bool × ZMod 4)).2 + d) = g t
    exact (onV t).symm

theorem term_inj {J : Type} (z z' : J × ZMod 4)
    (h : term (Fam Q Y) z.1 z.2 = term (Fam Q Y) z'.1 z'.2) : z = z' := by
  classical
  have at_ (t : J → ZMod 4) : z.2 + t z.1 = z'.2 + t z'.1 :=
    congrFun (congrFun h (.inl ())) t
  have hv : z.2 = z'.2 := by simpa only [Pi.zero_apply, add_zero] using at_ 0
  have hi : z.1 = z'.1 := by
    by_contra c
    have := at_ (Pi.single z.1 1)
    rw [hv, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm c)] at this
    exact absurd (add_left_cancel this) (by decide : (1 : ZMod 4) ≠ 0)
  exact Prod.ext hi hv

/-- Adding two regular orbits recovers the terms. -/
theorem recovers_W (orbit : ∀ k (x y : Q k), ∃ g : ZMod 4, g +ᵥ x = y) [∀ k, Nonempty (Q k)] :
    Recovers (ZMod 4) (Fam Q (fun _ : Unit => W)) := by
  intro J _
  exact ⟨fun z z' h => term_inj z z' h,
    fun F hF => forced orbit F (fun o o' h _ e t => hF o o' h e t)⟩

/-! ### The two minima and the classification -/

/-- The least possible largest size of the added objects is eight. -/
theorem minimum_max_four (orbit : ∀ k (x y : Q k), ∃ g : ZMod 4, g +ᵥ x = y) [∀ k, Nonempty (Q k)] :
    IsLeast {n | ∃ (L : Type) (_ : Fintype L) (Y : L → Type) (_ : ∀ l, Fintype (Y l))
      (_ : ∀ l, AddAction (ZMod 4) (Y l)),
      Recovers (ZMod 4) (Fam Q Y) ∧ univ.sup (fun l => Fintype.card (Y l)) = n} 8 := by
  constructor
  · refine ⟨Unit, inferInstance, fun _ => W, fun _ => inferInstance, fun _ => inferInstance,
      recovers_W orbit, ?_⟩
    simp only [card_W]
    exact sup_const univ_nonempty _
  · rintro n ⟨L, _, Y, _, _, rec, rfl⟩
    obtain ⟨l, h⟩ := exists_large_four orbit rec
    exact h.trans (le_sup (f := fun l => Fintype.card (Y l)) (mem_univ l))

/-- Among the additions whose objects have at most eight points, the least total size is eight. -/
theorem minimum_total_four (orbit : ∀ k (x y : Q k), ∃ g : ZMod 4, g +ᵥ x = y) [∀ k, Nonempty (Q k)] :
    IsLeast {n | ∃ (L : Type) (_ : Fintype L) (Y : L → Type) (_ : ∀ l, Fintype (Y l))
      (_ : ∀ l, AddAction (ZMod 4) (Y l)),
      (∀ l, Fintype.card (Y l) ≤ 8) ∧ Recovers (ZMod 4) (Fam Q Y) ∧
        ∑ l, Fintype.card (Y l) = n} 8 := by
  constructor
  · refine ⟨Unit, inferInstance, fun _ => W, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => card_W.le, recovers_W orbit, ?_⟩
    simp [card_W]
  · rintro n ⟨L, _, Y, _, _, _, rec, rfl⟩
    obtain ⟨l, h⟩ := exists_large_four orbit rec
    exact h.trans (single_le_sum (f := fun l => Fintype.card (Y l)) (fun _ _ => Nat.zero_le _) (mem_univ l))

/-- One added object with fewer than eight points (for instance two copies of the two-point orbit) never
    recovers the terms. -/
theorem not_recovers_lt_eight (orbit : ∀ k (x y : Q k), ∃ g : ZMod 4, g +ᵥ x = y) {Z : Type}
    [Fintype Z] [AddAction (ZMod 4) Z] (small : Fintype.card Z < 8) :
    ¬ Recovers (ZMod 4) (Fam Q (fun _ : Unit => Z)) := by
  intro rec
  obtain ⟨_, h⟩ := exists_large_four (Y := fun _ : Unit => Z) orbit rec
  omega

/-- A point of exponent four has trivial stabilizer. -/
theorem free_of_full {Z : Type} [AddAction (ZMod 4) Z] (x : Z) (fx : Full (ZMod 4) x) (g : ZMod 4)
    (h : g +ᵥ x = x) : g = 0 := by
  obtain ⟨c, hc⟩ := fx
  have two : ¬ (2 : ZMod 4) +ᵥ x = x := by
    intro e
    have k : ∀ c : ZMod 4, 2 • c = 0 ∨ 2 • c = 2 := by decide
    rcases k c with k | k
    · exact hc (by rw [k, zero_vadd])
    · exact hc (by rw [k, e])
  have gg : (g + g) +ᵥ x = x := by rw [add_vadd, h, h]
  have k : ∀ g : ZMod 4, g = 0 ∨ g = 2 ∨ g + g = 2 := by decide
  rcases k g with k | k | k
  · exact k
  · exact absurd (k ▸ h) two
  · exact absurd (k ▸ gg) two

/-- One added object of eight points recovers the terms exactly when it is two regular orbits. -/
theorem classification_four (orbit : ∀ k (x y : Q k), ∃ g : ZMod 4, g +ᵥ x = y) [∀ k, Nonempty (Q k)]
    {Z : Type} [Fintype Z] [AddAction (ZMod 4) Z] (card : Fintype.card Z = 8) :
    Recovers (ZMod 4) (Fam Q (fun _ : Unit => Z)) ↔
      ∃ e : W ≃ Z, ∀ (g : ZMod 4) x, e (g +ᵥ x) = g +ᵥ e x := by
  constructor
  · intro rec
    have two : ∃ x y : Z, Full (ZMod 4) x ∧ Full (ZMod 4) y ∧ ∀ g : ZMod 4, g +ᵥ x ≠ y := by
      by_contra c
      refine not_recovers_four (Y := fun _ : Unit => Z) orbit (fun _ x y fx fy => ?_) rec
      by_contra n
      exact c ⟨x, y, fx, fy, fun g e => n ⟨g, e⟩⟩
    obtain ⟨x, y, fx, fy, apart⟩ := two
    let pt : Bool → Z := fun s => if s then x else y
    have full (s : Bool) : Full (ZMod 4) (pt s) := by
      cases s
      · exact fy
      · exact fx
    have cross (a b : ZMod 4) : a +ᵥ pt true ≠ b +ᵥ pt false := by
      intro e
      refine apart (-b + a) ?_
      change a +ᵥ x = b +ᵥ y at e
      rw [add_vadd, e, neg_vadd_vadd]
    have inj (s : Bool) (a b : ZMod 4) (e : a +ᵥ pt s = b +ᵥ pt s) : a = b := by
      have : (-b + a) +ᵥ pt s = pt s := by rw [add_vadd, e, neg_vadd_vadd]
      exact (neg_add_eq_zero.mp (free_of_full _ (full s) _ this)).symm
    let f : Bool × ZMod 4 → Z := fun z => z.2 +ᵥ pt z.1
    have finj : Function.Injective f := by
      rintro ⟨s, a⟩ ⟨s', b⟩ e
      cases s <;> cases s'
      · rw [inj false a b e]
      · exact absurd e.symm (cross _ _)
      · exact absurd e (cross _ _)
      · rw [inj true a b e]
    have fbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨finj, by rw [card]; simp⟩
    refine ⟨Equiv.ofBijective f fbij, fun g z => ?_⟩
    change Bool × ZMod 4 at z
    change (z.2 + g) +ᵥ pt z.1 = g +ᵥ (z.2 +ᵥ pt z.1)
    rw [add_comm, add_vadd]
  · rintro ⟨e, he⟩
    let f : ∀ o, Fam Q (fun _ : Unit => W) o ≃ Fam Q (fun _ : Unit => Z) o
      | .inl _ => Equiv.refl _
      | .inr (.inl _) => Equiv.refl _
      | .inr (.inr _) => e
    refine UnarioPrimo.Recovers.congr f ?_ (recovers_W orbit)
    rintro (u | k | u) g x
    · rfl
    · rfl
    · exact he g x

end CuatroCiclico

#print axioms CuatroCiclico.not_recovers_rule
#print axioms CuatroCiclico.eight_le_card
#print axioms CuatroCiclico.exists_large_four
#print axioms CuatroCiclico.forced
#print axioms CuatroCiclico.recovers_W
#print axioms CuatroCiclico.minimum_max_four
#print axioms CuatroCiclico.minimum_total_four
#print axioms CuatroCiclico.not_recovers_lt_eight
#print axioms CuatroCiclico.classification_four
