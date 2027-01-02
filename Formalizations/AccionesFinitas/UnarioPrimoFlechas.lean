/-
Copyright (c) 2027 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.UnarioPrimoAridad
public import Mathlib.Data.Set.Card

/-!
# Odd primes: two arrows are enough and one is not

Idea: on two copies of a character, the readings `(c, x) ↦ x` and `(c, x) ↦ x + [c = 1]` force weights in `{0, 1}`
with at most one equal to one. Along a single arrow the rule `2x - y` can always be carried over.

Scope: the base family of `UnarioPrimoAridad` (`V = I → ZMod p`, `p` odd, rank at least two, a complete choice of
planes), with naturality on the base given. The cost is the number of equivariant maps imposed that start or end
at an added object, which may be any family of `V`-sets. All arities are finite.

Open: which pairs of arrows recover the terms on a given addition.

## Main results

* `two_arrows`: two surjective readings of `Two a` recover the terms.
* `one_arrow_never`: a single arrow never does, surjective or not, whatever the added objects.
* `minimum_arrows`: the least cost is two, with all equivariant maps or only the surjective ones.
-/

@[expose] public section

namespace UnarioPrimoFlechas

open Finset UnarioPrimo

variable {p : ℕ} [Fact p.Prime] {I D K : Type} [Fintype I] [LinearOrder I]

/-- A map between two members of the family. -/
structure Flecha (P : D → Plane p I) (Y : K → Type) where
  src : Pt p I ⊕ (D ⊕ K)
  tgt : Pt p I ⊕ (D ⊕ K)
  map : Car P Y src → Car P Y tgt

/-- The member is an added object. -/
def Added : Pt p I ⊕ (D ⊕ K) → Prop
  | .inr (.inr _) => True
  | _ => False

variable {P : D → Plane p I} {Y : K → Type} [∀ k, AddAction (I → ZMod p) (Y k)]

/-- The maps that are counted: equivariant, starting or ending at an added object, and surjective when
    `onto` holds. -/
def Allowed (onto : Prop) (f : Flecha P Y) : Prop :=
  (∀ (g : I → ZMod p) x, f.map (g +ᵥ x) = g +ᵥ f.map x) ∧ (Added f.src ∨ Added f.tgt) ∧
    (onto → Function.Surjective f.map)

/-- Naturality with respect to all equivariant maps of the base family. -/
def BaseNatural {J : Type} (F : ∀ o, (J → Car P Y o) → Car P Y o) : Prop :=
  ∀ o o', ¬ Added o → ¬ Added o' → ∀ h : Car P Y o → Car P Y o',
    (∀ (g : I → ZMod p) x, h (g +ᵥ x) = g +ᵥ h x) → ∀ t, h (F o t) = F o' (h ∘ t)

/-- With the base family and the arrows of `S` imposed, only terms remain, in every finite arity. Two different
    terms are already separated by the base family (`UnarioPrimo.term_inj`). -/
def RecoversWith (S : Set (Flecha P Y)) : Prop :=
  ∀ (J : Type) [Finite J] (F : ∀ o, (J → Car P Y o) → Car P Y o), BaseNatural F →
    (∀ f ∈ S, ∀ t, f.map (F f.src t) = F f.tgt (f.map ∘ t)) →
      ∃ z : J × (I → ZMod p), term (Car P Y) z.1 z.2 = F

/-! ### Two arrows -/

theorem base_affine [Nontrivial I] {J : Type} [Fintype J] (hP : Complete P)
    {F : ∀ o, (J → Car P Y o) → Car P Y o} (hF : BaseNatural F) :
    ∃ (v : I → ZMod p) (w : J → ZMod p), ∑ j, w j = 1 ∧
      (∀ a (t : J → ZMod p), F (.inl a) t = ev a.val v + ∑ j, w j * t j) ∧
      (∀ d (t : J → ZMod p × ZMod p), F (.inr (.inl d)) t = obs (P d) v + ∑ j, w j • t j) := by
  let F0 : ∀ o, (J → Car P NoObj o) → Car P NoObj o
    | .inl a => F (.inl a)
    | .inr (.inl d) => F (.inr (.inl d))
    | .inr (.inr k) => k.elim
  refine (base_iff hP F0).mp ?_
  rintro (a | d | k) (b | d' | k') h e t
  · exact hF (.inl a) (.inl b) id id h e t
  · exact hF (.inl a) (.inr (.inl d')) id id h e t
  · exact k'.elim
  · exact hF (.inr (.inl d)) (.inl b) id id h e t
  · exact hF (.inr (.inl d)) (.inr (.inl d')) id id h e t
  · exact k'.elim
  all_goals exact k.elim

/-- One when the copy is the second one. -/
def bit (c : Bool) : ZMod p := if c then 1 else 0

/-- Weights of sum one that send bits to bits select one variable. -/
theorem weights_single {J : Type} [Fintype J] (odd : p ≠ 2) (w : J → ZMod p) (one : ∑ j, w j = 1)
    (bits : ∀ c : J → Bool, ∃ b : Bool, bit b = ∑ j, w j * bit (c j)) :
    ∃ i, w i = 1 ∧ ∀ j, j ≠ i → w j = 0 := by
  classical
  have two : (2 : ZMod p) ≠ 0 := by
    intro c
    have c' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast c
    have := (ZMod.natCast_eq_zero_iff 2 p).mp c'
    exact odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)
  have bit01 (c : Bool) : (bit c : ZMod p) = 0 ∨ (bit c : ZMod p) = 1 := by cases c <;> simp [bit]
  have w01 (j : J) : w j = 0 ∨ w j = 1 := by
    obtain ⟨b, h⟩ := bits fun m => decide (m = j)
    have s : ∑ m, w m * bit (decide (m = j)) = w j := by
      rw [sum_eq_single j (fun m _ hm => by simp [bit, hm]) (by simp)]
      simp [bit]
    rw [s] at h
    rw [← h]
    exact bit01 _
  obtain ⟨i, wi⟩ : ∃ i, w i = 1 := by
    by_contra c
    have z : ∀ j, w j = 0 := fun j => (w01 j).resolve_right fun h => c ⟨j, h⟩
    rw [sum_eq_zero fun j _ => z j] at one
    exact zero_ne_one one
  refine ⟨i, wi, fun j ne => (w01 j).resolve_right fun wj => ?_⟩
  obtain ⟨b, h⟩ := bits fun m => decide (m = i ∨ m = j)
  have s : ∑ m, w m * bit (decide (m = i ∨ m = j)) = 2 := by
    have e (m : J) : w m * bit (decide (m = i ∨ m = j)) =
        (if m = i then 1 else 0) + (if m = j then 1 else 0) := by
      by_cases mi : m = i
      · subst mi
        simp [bit, wi, ne.symm]
      by_cases mj : m = j
      · subst mj
        simp [bit, wj, mi]
      simp [bit, mi, mj]
    simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    exact one_add_one_eq_two
  rw [s] at h
  rcases bit01 b with z | z
  · exact two (h.symm.trans z)
  · have e : (2 : ZMod p) = 1 := h.symm.trans z
    exact one_ne_zero (α := ZMod p) (by linear_combination e)

/-- The reading `(c, x) ↦ x + q c` of two copies of the character `a`. -/
def reading (P : D → Plane p I) (a : Pt p I) (q : Bool → ZMod p) : Flecha P (fun _ : Unit => Two a) where
  src := .inr (.inr ())
  tgt := .inl a
  map := fun x : Bool × ZMod p => x.2 + q x.1

theorem reading_allowed (a : Pt p I) (q : Bool → ZMod p) : Allowed True (reading P a q) := by
  refine ⟨fun g x => ?_, Or.inl trivial, fun _ y => ?_⟩
  · change Bool × ZMod p at x
    exact add_right_comm (G := ZMod p) x.2 (ev a.val g) (q x.1)
  · change ZMod p at y
    exact ⟨((false, y - q false) : Bool × ZMod p), sub_add_cancel y (q false)⟩

/-- Two surjective readings of two copies of a character recover the terms. -/
theorem two_arrows [Nontrivial I] (hP : Complete P) (odd : p ≠ 2) (a : Pt p I) :
    RecoversWith ({reading P a 0, reading P a bit} : Set (Flecha P (fun _ : Unit => Two a))) := by
  intro J _ F hF hold
  have := Fintype.ofFinite J
  obtain ⟨v, w, one, h1, h2⟩ := base_affine hP hF
  let G : (J → Bool × ZMod p) → Bool × ZMod p := F (.inr (.inr ()))
  have second (t : J → Bool × ZMod p) : (G t).2 = ev a.val v + ∑ j, w j * (t j).2 := by
    have h : (G t).2 + 0 = F (.inl a) (fun j => (t j).2 + 0) := hold (reading P a 0) (Or.inl rfl) t
    rw [h1] at h
    simpa only [add_zero] using h
  have first (t : J → Bool × ZMod p) : bit (G t).1 = ∑ j, w j * bit (t j).1 := by
    have h : (G t).2 + bit (G t).1 = F (.inl a) (fun j => (t j).2 + bit (t j).1) :=
      hold (reading P a bit) (Or.inr rfl) t
    rw [h1, second] at h
    simp only [mul_add, sum_add_distrib] at h
    linear_combination h
  obtain ⟨i, wi, only⟩ := weights_single odd w one fun c => ⟨_, first fun j => (c j, 0)⟩
  have pick (x : J → ZMod p) : ∑ j, w j * x j = x i := by
    rw [sum_eq_single i (fun m _ hm => by rw [only m hm, zero_mul]) (by simp), wi, one_mul]
  have pick' (x : J → ZMod p × ZMod p) : ∑ j, w j • x j = x i := by
    rw [sum_eq_single i (fun m _ hm => by rw [only m hm, zero_smul]) (by simp), wi, one_smul]
  refine ⟨(i, v), ?_⟩
  funext o' t
  rcases o' with b | d | k
  · change (t i : ZMod p) + ev b.val v = F (.inl b) t
    rw [h1, pick, add_comm]
  · change (t i : ZMod p × ZMod p) + obs (P d) v = F (.inr (.inl d)) t
    rw [h2, pick', add_comm]
  · change (((t i : Bool × ZMod p)).1, ((t i : Bool × ZMod p)).2 + ev a.val v) = G t
    refine Prod.ext ?_ ?_
    · change (t i : Bool × ZMod p).1 = (G t).1
      have h : (bit (G t).1 : ZMod p) = bit (t i : Bool × ZMod p).1 :=
        (first t).trans (pick fun j => bit (t j : Bool × ZMod p).1)
      revert h
      generalize (G t).1 = c
      generalize (t i : Bool × ZMod p).1 = c'
      cases c <;> cases c' <;> simp [bit]
    · change (t i : Bool × ZMod p).2 + ev a.val v = (G t).2
      have h : (G t).2 = ev a.val v + (t i : Bool × ZMod p).2 :=
        (second t).trans (congrArg (ev a.val v + ·) (pick fun j => (t j : Bool × ZMod p).2))
      exact (add_comm _ _).trans h.symm

/-! ### One arrow -/

theorem base_trans (o : Pt p I ⊕ (D ⊕ K)) (b : ¬ Added o) (x y : Car P Y o) :
    ∃ g : I → ZMod p, g +ᵥ x = y := by
  rcases o with a | d | k
  · change ZMod p at x y
    obtain ⟨v, hv⟩ := ev_surj a (y - x)
    exact ⟨v, show x + ev a.val v = y by rw [hv, add_sub_cancel]⟩
  · change ZMod p × ZMod p at x y
    obtain ⟨v, hv⟩ := obs_surj (P d) (y - x)
    exact ⟨v, show x + obs (P d) v = y by rw [hv, add_sub_cancel]⟩
  · exact absurd trivial b

/-- The rule `2x - y` passes through every equivariant map that starts at a single orbit. -/
theorem reflect_arrow {o o' : Pt p I ⊕ (D ⊕ K)} (b : ¬ Added o) (h : Car P Y o → Car P Y o')
    (e : ∀ (g : I → ZMod p) x, h (g +ᵥ x) = g +ᵥ h x) (t : Fin 2 → Car P Y o) :
    h (reflect (G := I → ZMod p) (X := Car P Y) o t) = reflect (G := I → ZMod p) o' (h ∘ t) := by
  obtain ⟨g, hg⟩ := base_trans o b (t 0) (t 1)
  rw [reflect_of g hg, e, reflect_of (t := h ∘ t) g]
  · rfl
  · exact (e g (t 0)).symm.trans (congrArg h hg)

/-- The rule `2x - y` on the base and given answers on the added objects. -/
noncomputable def extend (G : ∀ k, (Fin 2 → Y k) → Y k) : ∀ o, (Fin 2 → Car P Y o) → Car P Y o
  | .inl a => reflect (G := I → ZMod p) (X := Car P Y) (.inl a)
  | .inr (.inl d) => reflect (G := I → ZMod p) (X := Car P Y) (.inr (.inl d))
  | .inr (.inr k) => G k

theorem extend_base (G : ∀ k, (Fin 2 → Y k) → Y k) (o : Pt p I ⊕ (D ⊕ K)) (b : ¬ Added o) :
    extend (P := P) G o = reflect (G := I → ZMod p) (X := Car P Y) o := by
  rcases o with a | d | k
  · rfl
  · rfl
  · exact absurd trivial b

/-- Arrows compatible with some extension of `2x - y` do not recover the terms. -/
theorem escape [Nonempty I] (odd : p ≠ 2) {S : Set (Flecha P Y)} (G : ∀ k, (Fin 2 → Y k) → Y k)
    (hold : ∀ f ∈ S, ∀ t, f.map (extend G f.src t) = extend G f.tgt (f.map ∘ t)) : ¬ RecoversWith S := by
  intro rec
  obtain ⟨⟨i, w⟩, h⟩ := rec (Fin 2) (extend G) (fun o o' b b' h e t => by
    rw [extend_base G o b, extend_base G o' b']
    exact reflect_arrow b h e t) hold
  obtain ⟨k⟩ := ‹Nonempty I›
  set a : Pt p I := unit k with ha
  have val (t : Fin 2 → ZMod p) (v : I → ZMod p) (hv : t 0 + ev a.val v = t 1) :
      t i + ev a.val w = t 0 + ev a.val (-v) :=
    (congrFun (congrFun h (.inl a)) t).trans (reflect_of (X := Car P Y) (o := .inl a) (t := t) v hv)
  have z := val ![0, 0] 0 (by simp [ev_zero])
  have hw : ev a.val w = 0 := by
    revert z
    fin_cases i <;> simp [ev_zero]
  obtain ⟨v, hv⟩ := ev_surj a 1
  have o := val ![0, 1] v (by simp [hv])
  have neg : ev a.val (-v) = -1 := by
    have := ev_sub a.val 0 v
    rwa [zero_sub, ev_zero, zero_sub, hv] at this
  rw [hw, neg, add_zero] at o
  have two : (2 : ZMod p) ≠ 0 := by
    intro c
    have c' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast c
    have := (ZMod.natCast_eq_zero_iff 2 p).mp c'
    exact odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)
  revert o
  fin_cases i
  · simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, zero_add]
    intro o
    exact two (by linear_combination o)

theorem no_arrow_never [Nonempty I] (odd : p ≠ 2) : ¬ RecoversWith (∅ : Set (Flecha P Y)) :=
  escape odd (fun _ t => t 0) fun _ m => m.elim

/-- A single arrow never recovers the terms, surjective or not, whatever the added objects. -/
theorem one_arrow_never [Nonempty I] (odd : p ≠ 2) (f : Flecha P Y) (ok : Allowed False f) :
    ¬ RecoversWith {f} := by
  classical
  obtain ⟨e, touch, _⟩ := ok
  obtain ⟨o, o', h⟩ := f
  by_cases b : Added o
  · rcases o with a | d | i
    · exact b.elim
    · exact b.elim
    by_cases b' : Added o'
    · rcases o' with a | d | k
      · exact b'.elim
      · exact b'.elim
      refine escape odd (fun _ t => t 0) ?_
      rintro f rfl t
      rfl
    · -- from an added object to the base: lift the answer along the arrow
      have lift (t : Fin 2 → Y i) : ∃ z : Y i, h z = reflect (G := I → ZMod p) (X := Car P Y) o' (h ∘ t) := by
        obtain ⟨g, hg⟩ := base_trans o' b' (h (t 0)) (h (t 1))
        exact ⟨(-g) +ᵥ t 0, (e _ _).trans (reflect_of (t := h ∘ t) g hg).symm⟩
      choose z hz using lift
      refine escape odd (Function.update (fun _ t => t 0) i z) ?_
      rintro f rfl t
      change h (Function.update (β := fun k => (Fin 2 → Y k) → Y k) (fun _ t => t 0) i z i t) =
        extend _ o' (h ∘ t)
      rw [Function.update_self, extend_base _ o' b']
      exact hz t
  · rcases o' with a | d | k
    · exact absurd touch (not_or.mpr ⟨b, id⟩)
    · exact absurd touch (not_or.mpr ⟨b, id⟩)
    refine escape odd (fun k => reflect (G := I → ZMod p) (X := Car P Y) (.inr (.inr k))) ?_
    rintro f rfl t
    change h (extend _ o t) = _
    rw [extend_base _ o b]
    exact reflect_arrow b h e t

/-- For an odd prime the least number of arrows that recover the terms is two. This holds if all equivariant
    maps are admitted (`onto = False`) and if only the surjective ones are (`onto = True`). -/
theorem minimum_arrows [Nontrivial I] (hP : Complete P) (odd : p ≠ 2) (onto : Prop) :
    IsLeast {n | ∃ (K : Type) (Y : K → Type) (_ : ∀ k, AddAction (I → ZMod p) (Y k))
      (S : Set (Flecha P Y)), S.Finite ∧ S.ncard = n ∧ (∀ f ∈ S, Allowed onto f) ∧ RecoversWith S} 2 := by
  constructor
  · obtain ⟨i⟩ : Nonempty I := inferInstance
    set a : Pt p I := unit i with ha
    have ne : reading P a 0 ≠ reading P a bit := by
      intro e
      have h : (fun x : Bool × ZMod p => x.2 + (0 : Bool → ZMod p) x.1) = fun x => x.2 + bit x.1 := by
        injection e
      have := congrFun h (true, 0)
      simp [bit] at this
    refine ⟨Unit, fun _ => Two a, fun _ => inferInstance, {reading P a 0, reading P a bit},
      Set.toFinite _, Set.ncard_pair ne, ?_, two_arrows hP odd a⟩
    rintro f (rfl | rfl)
    all_goals
      obtain ⟨h1, h2, h3⟩ := reading_allowed (P := P) a _
      exact ⟨h1, h2, fun _ => h3 trivial⟩
  · rintro n ⟨K, Y, _, S, fin, rfl, ok, rec⟩
    by_contra! lt
    have cases : S.ncard = 0 ∨ S.ncard = 1 := by omega
    rcases cases with h | h
    · rw [(Set.ncard_eq_zero fin).mp h] at rec
      exact no_arrow_never odd rec
    · obtain ⟨f, rfl⟩ := Set.ncard_eq_one.mp h
      obtain ⟨h1, h2, _⟩ := ok f rfl
      exact one_arrow_never odd f ⟨h1, h2, False.elim⟩ rec

end UnarioPrimoFlechas

#print axioms UnarioPrimoFlechas.two_arrows
#print axioms UnarioPrimoFlechas.one_arrow_never
#print axioms UnarioPrimoFlechas.minimum_arrows
