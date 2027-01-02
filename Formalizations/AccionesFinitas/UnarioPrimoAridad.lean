/-
Copyright (c) 2027 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.UnarioPrimo

/-!
# Higher arity for odd primes: one more object of size `2p`, and nothing smaller

Idea: on a complete base every natural operation is affine, because each plane forces the Pexider equation
`g (s x + u y) = s f (x) + u h (y)` and completeness links all points. Two copies of one character see the
subsets of the weights, which for odd `p` leaves a projection. If every added object has at most one orbit with
more than one point, the reflection `2x - y` inside an orbit (first argument otherwise) is natural.

Scope: `V = I → ZMod p`, `I` with at least two elements (rank at least two), any finite arity. The base is the
one of `UnarioPrimo` with a complete choice of planes. Arrows are all equivariant maps between members.

Open: the smallest addition for `p = 2` under the same definitions is not treated here.

## Main results

* `base_form`: natural operations are `v +ᵥ` an affine combination on the base.
* `base_iff`: this is the exact description of the natural operations on the base.
* `recovers_two`: adding `Bool × ZMod p` (two copies of one character) recovers the terms.
* `not_recovers`: if each added object has at most one nontrivial orbit, terms are not recovered.
* `minimum_single`, `exists_large`: the least size of the added object(s) is `2 * p`.
-/

@[expose] public section

namespace UnarioPrimo

open Finset

variable {p : ℕ} [Fact p.Prime] {I D J : Type} [Fintype I] [LinearOrder I] {P : D → Plane p I}

/-! ### Natural operations on a family of actions -/

section General

variable {G O : Type} [AddCommGroup G] (X : O → Type) [∀ o, AddAction G (X o)]

/-- Commutation with all equivariant maps between members. -/
def IsNatural (F : ∀ o, (J → X o) → X o) : Prop :=
  ∀ o o' (h : X o → X o'), (∀ (g : G) x, h (g +ᵥ x) = g +ᵥ h x) → ∀ t, h (F o t) = F o' (h ∘ t)

/-- The operation of the term `g` applied to the variable `i`. -/
def term (i : J) (g : G) : ∀ o, (J → X o) → X o := fun _ t => g +ᵥ t i

theorem term_natural (i : J) (g : G) : IsNatural (G := G) X (term X i g) :=
  fun _ _ _ e t => e g (t i)

/-- Terms are recovered: in every finite arity the natural operations are the terms, each once. -/
def Recovers (G : Type) [AddCommGroup G] {O : Type} (X : O → Type) [∀ o, AddAction G (X o)] : Prop :=
  ∀ (J : Type) [Finite J],
    (∀ z z' : J × G, term X z.1 z.2 = term X z'.1 z'.2 → z = z') ∧
    (∀ F : ∀ o, (J → X o) → X o, IsNatural (G := G) X F → ∃ z : J × G, term X z.1 z.2 = F)

end General

/-! ### The base family together with added objects -/

variable {K : Type} {Y : K → Type}

set_option linter.unusedVariables false in
/-- Carriers: one point for each character, one plane for each index, and the added objects. -/
@[reducible] def Car (P : D → Plane p I) (Y : K → Type) : Pt p I ⊕ (D ⊕ K) → Type
  | .inl _ => ZMod p
  | .inr (.inl _) => ZMod p × ZMod p
  | .inr (.inr k) => Y k

instance carAction [∀ k, AddAction (I → ZMod p) (Y k)] :
    ∀ o, AddAction (I → ZMod p) (Car P Y o)
  | .inl a =>
    { vadd := fun v (x : ZMod p) => x + ev a.val v
      zero_vadd := fun (x : ZMod p) => show x + ev a.val 0 = x by rw [ev_zero, add_zero]
      add_vadd := fun u v (x : ZMod p) =>
        show x + ev a.val (u + v) = x + ev a.val v + ev a.val u by
          rw [ev_add, add_comm (ev a.val u), add_assoc] }
  | .inr (.inl d) =>
    { vadd := fun v (x : ZMod p × ZMod p) => x + obs (P d) v
      zero_vadd := fun (x : ZMod p × ZMod p) => show x + obs (P d) 0 = x by
        have : obs (P d) 0 = 0 := Prod.ext (ev_zero _) (ev_zero _)
        rw [this, add_zero]
      add_vadd := fun u v (x : ZMod p × ZMod p) =>
        show x + obs (P d) (u + v) = x + obs (P d) v + obs (P d) u by
          have : obs (P d) (u + v) = obs (P d) v + obs (P d) u := by
            rw [add_comm u]
            exact Prod.ext (ev_add _ _ _) (ev_add _ _ _)
          rw [this, add_assoc] }
  | .inr (.inr k) => inferInstanceAs (AddAction (I → ZMod p) (Y k))

/-! ### Completeness links all points -/

theorem closed_all (h : Complete P) (U : Pt p I → Prop)
    (cl : ∀ d (q q' : Pt p I) (s u s' u' : ZMod p),
      q.val = s • (P d).a.val + u • (P d).b.val →
      q'.val = s' • (P d).a.val + u' • (P d).b.val → U q → U q')
    (a : Pt p I) (ha : U a) (b : Pt p I) : U b := by
  classical
  by_contra hb
  have ne : a ≠ b := fun e => hb (e ▸ ha)
  obtain ⟨v, va, vb⟩ := onto ⟨a, b, ne⟩ 1 1
  have ok : Compatible P (fun q => if U q then ev q.val v else 0) := by
    intro d q s u hq
    have Aq : (P d).a.val = (1 : ZMod p) • (P d).a.val + (0 : ZMod p) • (P d).b.val := by simp
    have Bq : (P d).b.val = (0 : ZMod p) • (P d).a.val + (1 : ZMod p) • (P d).b.val := by simp
    have ia : U q ↔ U (P d).a := ⟨cl d _ _ _ _ _ _ hq Aq, cl d _ _ _ _ _ _ Aq hq⟩
    have ib : U q ↔ U (P d).b := ⟨cl d _ _ _ _ _ _ hq Bq, cl d _ _ _ _ _ _ Bq hq⟩
    by_cases c : U q
    · simp only [ite_eq_left c, ite_eq_left (ia.mp c), ite_eq_left (ib.mp c)]
      rw [hq, ev_left_add, ev_left_smul, ev_left_smul]
    · simp only [ite_eq_right c, ite_eq_right (mt ia.mpr c), ite_eq_right (mt ib.mpr c), mul_zero, add_zero]
  obtain ⟨w, hw⟩ := h _ ok
  have wa : ev a.val w = 1 := by rw [← hw a, ite_eq_left ha, va]
  have wb : ev b.val w = 0 := by rw [← hw b, ite_eq_right hb]
  have nz := line_ne_zero ⟨a, b, ne⟩ 1
  set q := normalize _ nz with hq
  set k := ((a.val + ((1 : (ZMod p)ˣ) : ZMod p) • b.val) (first _ nz))⁻¹ with hk
  have k0 : k ≠ 0 := inv_ne_zero (first_ne _ nz)
  have ev_q (x : I → ZMod p) : ev q.val x = k * (ev a.val x + ev b.val x) := by
    have : q.val = k • (a.val + b.val) := by
      rw [hq, hk]
      simp only [normalize, Units.val_one, one_smul]
    rw [this, ev_left_smul, ev_left_add]
  have z := hw q
  by_cases c : U q
  · rw [ite_eq_left c, ev_q, ev_q, wa, wb, va, vb, add_zero] at z
    have : k * 1 = 0 := by linear_combination z
    exact k0 (by rwa [mul_one] at this)
  · rw [ite_eq_right c, ev_q, wa, wb, add_zero, mul_one] at z
    exact k0 z.symm

/-! ### The base classification -/

/-- A function of the arguments with linear part `w`. -/
def IsAff [Fintype J] (f : (J → ZMod p) → ZMod p) (w : J → ZMod p) : Prop :=
  ∀ x, f x = f 0 + ∑ j, w j * x j

theorem IsAff.coeff [Fintype J] [DecidableEq J] {f : (J → ZMod p) → ZMod p} {w : J → ZMod p}
    (h : IsAff f w) (j : J) : w j = f (Pi.single j 1) - f 0 := by
  rw [h (Pi.single j 1), add_sub_cancel_left, sum_eq_single j (fun m _ hm => by simp [hm]) (by simp),
    Pi.single_eq_same, mul_one]

/-- Pexider's equation on one plane. -/
theorem pexider [Fintype J] [DecidableEq J] {g fa fb : (J → ZMod p) → ZMod p} {s u : ZMod p}
    (hs : s ≠ 0) (hu : u ≠ 0) (e : ∀ x y, g (s • x + u • y) = s * fa x + u * fb y) :
    ∃ w : J → ZMod p, IsAff g w ∧ IsAff fa w ∧ IsAff fb w := by
  have split (x y : J → ZMod p) : g (x + y) = s * fa (s⁻¹ • x) + u * fb (u⁻¹ • y) := by
    rw [← e, smul_inv_smul₀ hs, smul_inv_smul₀ hu]
  have left (x : J → ZMod p) : g x = s * fa (s⁻¹ • x) + u * fb 0 := by
    have := split x 0
    rwa [add_zero, smul_zero] at this
  have right (y : J → ZMod p) : g y = s * fa 0 + u * fb (u⁻¹ • y) := by
    have := split 0 y
    rwa [zero_add, smul_zero] at this
  have zero : g 0 = s * fa 0 + u * fb 0 := by
    have := left 0
    rwa [smul_zero] at this
  let φ : (J → ZMod p) →+ ZMod p := AddMonoidHom.mk' (fun x => g x - g 0) fun x y => by
    linear_combination split x y - left x - right y + zero
  have hφ (x : J → ZMod p) : g x = g 0 + φ x := (add_sub_cancel _ _).symm
  let w : J → ZMod p := fun j => φ (Pi.single j 1)
  have lin (x : J → ZMod p) : φ x = ∑ j, w j * x j := by
    conv_lhs => rw [← univ_sum_single x]
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    have : Pi.single j (x j) = x j • (Pi.single j 1 : J → ZMod p) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, ZMod.map_smul, smul_eq_mul, mul_comm]
  refine ⟨w, fun x => by rw [← lin, ← hφ], fun x => ?_, fun x => ?_⟩
  · rw [← lin]
    apply mul_left_cancel₀ hs
    have h := left (s • x)
    rw [inv_smul_smul₀ hs, hφ, ZMod.map_smul, smul_eq_mul] at h
    linear_combination -h + zero
  · rw [← lin]
    apply mul_left_cancel₀ hu
    have h := right (u • x)
    rw [inv_smul_smul₀ hu, hφ, ZMod.map_smul, smul_eq_mul] at h
    linear_combination -h + zero

/-- With a complete choice of planes and rank at least two, a natural operation is `v` applied to an affine
    combination of the arguments, on every base object. Added objects do not matter. -/
theorem base_form [Nontrivial I] [Fintype J] [∀ k, AddAction (I → ZMod p) (Y k)] (hP : Complete P)
    {F : ∀ o, (J → Car P Y o) → Car P Y o} (hF : IsNatural (G := I → ZMod p) (Car P Y) F) :
    ∃ (v : I → ZMod p) (w : J → ZMod p), ∑ j, w j = 1 ∧
      (∀ a (t : J → ZMod p), F (.inl a) t = ev a.val v + ∑ j, w j * t j) ∧
      (∀ d (t : J → ZMod p × ZMod p), F (.inr (.inl d)) t = obs (P d) v + ∑ j, w j • t j) := by
  classical
  let f : Pt p I → (J → ZMod p) → ZMod p := fun a => F (.inl a)
  let g : D → (J → ZMod p × ZMod p) → ZMod p × ZMod p := fun d => F (.inr (.inl d))
  -- translations of one object
  have shift (a : Pt p I) (c : ZMod p) (t : J → ZMod p) : f a (fun j => t j + c) = f a t + c := by
    refine (hF (.inl a) (.inl a) (fun x : ZMod p => x + c) (fun v x => ?_) t).symm
    exact add_right_comm (G := ZMod p) x (ev a.val v) c
  -- projections of a plane
  have fstP (d : D) (t : J → ZMod p × ZMod p) : (g d t).1 = f (P d).a (fun j => (t j).1) :=
    hF (.inr (.inl d)) (.inl (P d).a) Prod.fst (fun _ _ => rfl) t
  have sndP (d : D) (t : J → ZMod p × ZMod p) : (g d t).2 = f (P d).b (fun j => (t j).2) :=
    hF (.inr (.inl d)) (.inl (P d).b) Prod.snd (fun _ _ => rfl) t
  -- the other points of a plane
  have third (d : D) (q : Pt p I) (s u : ZMod p) (hq : q.val = s • (P d).a.val + u • (P d).b.val)
      (x y : J → ZMod p) : f q (s • x + u • y) = s * f (P d).a x + u * f (P d).b y := by
    have e : ∀ (v : I → ZMod p) (z : ZMod p × ZMod p),
        s * (z + obs (P d) v).1 + u * (z + obs (P d) v).2 = (s * z.1 + u * z.2) + ev q.val v := by
      intro v z
      simp only [obs, Prod.fst_add, Prod.snd_add, hq, ev_left_add, ev_left_smul]
      ring
    have h := hF (.inr (.inl d)) (.inl q) (fun z : ZMod p × ZMod p => s * z.1 + u * z.2) e
      (fun j => (x j, y j))
    change s * (g d _).1 + u * (g d _).2 = f q _ at h
    rw [fstP, sndP] at h
    exact h.symm
  have plane (d : D) : ∃ w : J → ZMod p, ∀ (q : Pt p I) (s u : ZMod p),
      q.val = s • (P d).a.val + u • (P d).b.val → IsAff (f q) w := by
    have nz := line_ne_zero (P d) 1
    set m := normalize _ nz with hm
    set k := (((P d).a.val + ((1 : (ZMod p)ˣ) : ZMod p) • (P d).b.val) (first _ nz))⁻¹ with hk
    have k0 : k ≠ 0 := inv_ne_zero (first_ne _ nz)
    have mq : m.val = k • (P d).a.val + k • (P d).b.val := by
      rw [hm, hk]
      simp only [normalize, Units.val_one, one_smul, smul_add]
    obtain ⟨w, _, wa, wb⟩ := pexider k0 k0 (third d m k k mq)
    refine ⟨w, fun q s u hq => ?_⟩
    by_cases hu : u = 0
    · rw [hu, zero_smul, add_zero] at hq
      rw [(eq_of_smul hq).1]
      exact wa
    by_cases hs : s = 0
    · rw [hs, zero_smul, zero_add] at hq
      rw [(eq_of_smul hq).1]
      exact wb
    obtain ⟨w', gq, ga, _⟩ := pexider hs hu (third d q s u hq)
    have : w' = w := funext fun j => (ga.coeff j).trans (wa.coeff j).symm
    exact this ▸ gq
  -- all points have the same linear part
  have uniq {q : Pt p I} {w w' : J → ZMod p} (h : IsAff (f q) w) (h' : IsAff (f q) w') : w = w' :=
    funext fun j => (h.coeff j).trans (h'.coeff j).symm
  obtain ⟨i, j, ij⟩ := exists_pair_ne I
  set a0 : Pt p I := unit i with ha0
  have some0 : ∃ w, IsAff (f a0) w := by
    by_contra none
    have all := closed_all hP (fun q => q = a0) (fun d q q' s u s' u' hq hq' e => by
      obtain ⟨w, hw⟩ := plane d
      exact absurd ⟨w, hw a0 s u (e ▸ hq)⟩ none) a0 rfl (unit j)
    exact ij (unit_injective all).symm
  obtain ⟨w, hw⟩ := some0
  have aff : ∀ q, IsAff (f q) w := closed_all hP (fun q => IsAff (f q) w)
    (fun d q q' s u s' u' hq hq' h => by
      obtain ⟨w', hw'⟩ := plane d
      rw [uniq h (hw' q s u hq)]
      exact hw' q' s' u' hq') a0 hw
  have one : ∑ j, w j = 1 := by
    have h1 := shift a0 1 0
    rw [aff a0] at h1
    simpa only [Pi.zero_apply, zero_add, mul_one, add_right_inj] using h1
  have kappa : Compatible P (fun q => f q 0) := by
    intro d q s u hq
    have h := third d q s u hq 0 0
    rwa [smul_zero, smul_zero, add_zero] at h
  obtain ⟨v, hv⟩ := hP _ kappa
  have main (a : Pt p I) (t : J → ZMod p) : f a t = ev a.val v + ∑ j, w j * t j := by
    rw [aff a t, ← hv a]
  refine ⟨v, w, one, main, fun d t => Prod.ext ?_ ?_⟩
  · change (g d t).1 = _
    rw [fstP, main, Prod.fst_add, Prod.fst_sum]
    rfl
  · change (g d t).2 = _
    rw [sndP, main, Prod.snd_add, Prod.snd_sum]
    rfl

/-- The base alone, with no added object. -/
abbrev NoObj : Empty → Type := fun _ => Empty

instance (k : Empty) : AddAction (I → ZMod p) (NoObj k) := k.elim

/-- Exact description of the natural operations on the base: `v` and weights of sum one. -/
theorem base_iff [Nontrivial I] [Fintype J] (hP : Complete P)
    (F : ∀ o, (J → Car P NoObj o) → Car P NoObj o) :
    IsNatural (G := I → ZMod p) (Car P NoObj) F ↔
      ∃ (v : I → ZMod p) (w : J → ZMod p), ∑ j, w j = 1 ∧
        (∀ a (t : J → ZMod p), F (.inl a) t = ev a.val v + ∑ j, w j * t j) ∧
        (∀ d (t : J → ZMod p × ZMod p), F (.inr (.inl d)) t = obs (P d) v + ∑ j, w j • t j) := by
  refine ⟨base_form hP, ?_⟩
  rintro ⟨v, w, hw, h1, h2⟩ o o' h e t
  obtain ⟨n1, n2, n3, n4⟩ := affine_natural P w hw v
  rcases o with a | d | k
  · rcases o' with b | d' | k'
    · rw [h1, h1]
      exact n1 a b h (fun u x => e u x) t
    · rw [h1, h2]
      exact n2 a d' h (fun u x => e u x) t
    · exact k'.elim
  · rcases o' with b | d' | k'
    · rw [h2, h1]
      exact n3 d b h (fun u x => e u x) t
    · rw [h2, h2]
      exact n4 d d' h (fun u x => e u x) t
    · exact k'.elim
  · exact k.elim

/-! ### Terms on the extended family -/

theorem term_inj [Nonempty I] [∀ k, AddAction (I → ZMod p) (Y k)] (z z' : J × (I → ZMod p))
    (h : term (Car P Y) z.1 z.2 = term (Car P Y) z'.1 z'.2) : z = z' := by
  classical
  have at_ (a : Pt p I) (t : J → ZMod p) : t z.1 + ev a.val z.2 = t z'.1 + ev a.val z'.2 :=
    congrFun (congrFun h (.inl a)) t
  have hv : z.2 = z'.2 := by
    funext k
    have := at_ (unit k) 0
    simpa only [Pi.zero_apply, zero_add, unit, ev_single_left, one_mul] using this
  obtain ⟨k⟩ := ‹Nonempty I›
  have hi : z.1 = z'.1 := by
    by_contra c
    have := at_ (unit k) (Pi.single z.1 1)
    rw [hv, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm c)] at this
    exact one_ne_zero (add_right_cancel this)
  exact Prod.ext hi hv

/-! ### One added object of size `2p` -/

/-- Two copies of the action of the character `a`. -/
def Two (_a : Pt p I) : Type := Bool × ZMod p

instance (a : Pt p I) : AddAction (I → ZMod p) (Two a) where
  vadd v x := (x.1, Prod.snd (α := Bool) x + ev a.val v)
  zero_vadd x := Prod.ext rfl (show Prod.snd (α := Bool) x + ev a.val 0 = _ by
    rw [ev_zero, add_zero])
  add_vadd u v x := Prod.ext rfl (show Prod.snd (α := Bool) x + ev a.val (u + v) =
      Prod.snd (α := Bool) x + ev a.val v + ev a.val u by
    rw [ev_add, add_comm (ev a.val u), add_assoc])

instance (a : Pt p I) : Fintype (Two a) := inferInstanceAs (Fintype (Bool × ZMod p))

omit [Fintype I] in
theorem card_two (a : Pt p I) : Fintype.card (Two a) = 2 * p := by
  change Fintype.card (Bool × ZMod p) = 2 * p
  rw [Fintype.card_prod, Fintype.card_bool, ZMod.card]

theorem recovers_two [Nontrivial I] (hP : Complete P) (odd : p ≠ 2) (a : Pt p I) :
    Recovers (I → ZMod p) (Car P (fun _ : Unit => Two a)) := by
  classical
  intro J _
  have := Fintype.ofFinite J
  refine ⟨fun z z' h => term_inj z z' h, fun F hF => ?_⟩
  obtain ⟨v, w, one, h1, h2⟩ := base_form hP hF
  let o : Pt p I ⊕ (D ⊕ Unit) := .inr (.inr ())
  let G : (J → Bool × ZMod p) → Bool × ZMod p := F o
  let bit : Bool → ZMod p := fun c => if c then 1 else 0
  have arrow (q : Bool → ZMod p) (t : J → Bool × ZMod p) :
      (G t).2 + q (G t).1 = ev a.val v + ∑ j, w j * ((t j).2 + q (t j).1) := by
    have h := hF o (.inl a) (fun x : Bool × ZMod p => x.2 + q x.1)
      (fun u x => add_right_comm (G := ZMod p) x.2 (ev a.val u) (q x.1)) t
    exact h.trans (h1 a _)
  have second (t : J → Bool × ZMod p) : (G t).2 = ev a.val v + ∑ j, w j * (t j).2 := by
    simpa only [add_zero] using arrow (fun _ => 0) t
  have first (t : J → Bool × ZMod p) : bit (G t).1 = ∑ j, w j * bit (t j).1 := by
    have h := arrow bit t
    rw [second] at h
    simp only [mul_add, sum_add_distrib] at h
    linear_combination h
  have two : (2 : ZMod p) ≠ 0 := by
    intro c
    have c' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast c
    have := (ZMod.natCast_eq_zero_iff 2 p).mp c'
    exact odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)
  have bit01 (c : Bool) : bit c = 0 ∨ bit c = 1 := by cases c <;> simp [bit]
  have w01 (j : J) : w j = 0 ∨ w j = 1 := by
    have h := first (fun m => (decide (m = j), 0))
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
  have only (j : J) (ne : j ≠ i) : w j = 0 := by
    refine (w01 j).resolve_right fun wj => ?_
    have h := first (fun m => (decide (m = i ∨ m = j), 0))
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
    rcases bit01 (G (fun m => (decide (m = i ∨ m = j), 0))).1 with z | z
    · exact two (h.symm.trans z)
    · have e : (2 : ZMod p) = 1 := h.symm.trans z
      exact one_ne_zero (α := ZMod p) (by linear_combination e)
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
      have h : bit (G t).1 = bit (t i : Bool × ZMod p).1 :=
        (first t).trans (pick fun j => bit (t j : Bool × ZMod p).1)
      revert h
      generalize (G t).1 = c
      generalize (t i : Bool × ZMod p).1 = c'
      cases c <;> cases c' <;> simp [bit]
    · change (t i : Bool × ZMod p).2 + ev a.val v = (G t).2
      have h : (G t).2 = ev a.val v + (t i : Bool × ZMod p).2 :=
        (second t).trans (congrArg (ev a.val v + ·) (pick fun j => (t j : Bool × ZMod p).2))
      exact (add_comm _ _).trans h.symm

/-! ### Nothing smaller than `2p` -/

section Reflect

variable {G O : Type} [AddCommGroup G] {X : O → Type} [∀ o, AddAction G (X o)]

open scoped Classical in
/-- `2x - y` inside an orbit, the first argument otherwise. -/
noncomputable def reflect (o : O) (t : Fin 2 → X o) : X o :=
  if h : ∃ g : G, g +ᵥ t 0 = t 1 then (-h.choose) +ᵥ t 0 else t 0

theorem reflect_of {o : O} {t : Fin 2 → X o} (g : G) (e : g +ᵥ t 0 = t 1) :
    reflect (G := G) o t = (-g) +ᵥ t 0 := by
  have h : ∃ g : G, g +ᵥ t 0 = t 1 := ⟨g, e⟩
  rw [reflect, dite_eq_left h]
  have q := h.choose_spec.trans e.symm
  generalize h.choose = g' at q
  calc (-g') +ᵥ t 0 = (-g' + -g + g) +ᵥ t 0 := by rw [neg_add_cancel_right]
    _ = (-g' + -g) +ᵥ (g +ᵥ t 0) := add_vadd _ _ _
    _ = (-g' + -g) +ᵥ (g' +ᵥ t 0) := by rw [q]
    _ = (-g' + -g + g') +ᵥ t 0 := (add_vadd _ _ _).symm
    _ = (-g) +ᵥ t 0 := by rw [add_comm (-g'), neg_add_cancel_right]

/-- Natural as soon as every object has at most one orbit with more than one point. -/
theorem reflect_natural
    (one : ∀ (o : O) (x y : X o), (∃ g : G, g +ᵥ x = y) ∨ (∀ g : G, g +ᵥ x = x) ∨ (∀ g : G, g +ᵥ y = y)) :
    IsNatural (G := G) X (reflect (G := G)) := by
  intro o o' h e t
  by_cases c : ∃ g : G, g +ᵥ t 0 = t 1
  · obtain ⟨g, hg⟩ := c
    rw [reflect_of g hg, e, reflect_of (t := h ∘ t) g]
    · rfl
    · exact (e g (t 0)).symm.trans (congrArg h hg)
  · rw [reflect, dite_eq_right c]
    by_cases c' : ∃ g : G, g +ᵥ h (t 0) = h (t 1)
    · obtain ⟨g, hg⟩ := c'
      rw [reflect_of (t := h ∘ t) g hg]
      change h (t 0) = (-g) +ᵥ h (t 0)
      rcases one o (t 0) (t 1) with d | fx | fy
      · exact absurd d c
      · rw [← e, fx]
      · have fy' : (-g) +ᵥ h (t 1) = h (t 1) := by rw [← e, fy]
        have back : (-g) +ᵥ h (t 1) = h (t 0) := by rw [← hg, neg_vadd_vadd]
        have eq : h (t 0) = h (t 1) := back.symm.trans fy'
        conv_rhs => rw [eq, fy']
        exact eq
    · rw [reflect, dite_eq_right (show ¬∃ g : G, g +ᵥ (h ∘ t) 0 = (h ∘ t) 1 from c')]
      rfl

end Reflect

theorem not_recovers [Nonempty I] (odd : p ≠ 2) [∀ k, AddAction (I → ZMod p) (Y k)]
    (small : ∀ k (x y : Y k), (∃ v : I → ZMod p, v +ᵥ x = y) ∨ (∀ v : I → ZMod p, v +ᵥ x = x) ∨
      (∀ v : I → ZMod p, v +ᵥ y = y)) :
    ¬ Recovers (I → ZMod p) (Car P Y) := by
  intro rec
  have one : ∀ (o : Pt p I ⊕ (D ⊕ K)) (x y : Car P Y o), (∃ g : I → ZMod p, g +ᵥ x = y) ∨
      (∀ g : I → ZMod p, g +ᵥ x = x) ∨ (∀ g : I → ZMod p, g +ᵥ y = y) := by
    rintro (a | d | k) x y
    · refine Or.inl ?_
      change ZMod p at x y
      obtain ⟨v, hv⟩ := ev_surj a (y - x)
      exact ⟨v, show x + ev a.val v = y by rw [hv, add_sub_cancel]⟩
    · refine Or.inl ?_
      change ZMod p × ZMod p at x y
      obtain ⟨v, hv⟩ := obs_surj (P d) (y - x)
      exact ⟨v, show x + obs (P d) v = y by rw [hv, add_sub_cancel]⟩
    · exact small k x y
  obtain ⟨⟨i, w⟩, h⟩ := (rec (Fin 2)).2 _ (reflect_natural (G := I → ZMod p) (X := Car P Y) one)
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

omit [Fintype I] [LinearOrder I] in
/-- A finite action with fewer than `2p` points has at most one orbit with more than one point. -/
theorem one_orbit_of_card {Z : Type} [Fintype Z] [AddAction (I → ZMod p) Z]
    (small : Fintype.card Z < 2 * p) (x y : Z) :
    (∃ v : I → ZMod p, v +ᵥ x = y) ∨ (∀ v : I → ZMod p, v +ᵥ x = x) ∨
      (∀ v : I → ZMod p, v +ᵥ y = y) := by
  by_contra c
  simp only [not_or, not_exists, not_forall] at c
  obtain ⟨no, ⟨u, hu⟩, ⟨u', hu'⟩⟩ := c
  -- a moved point has an orbit with at least p elements
  have inj (z : Z) (v : I → ZMod p) (hv : v +ᵥ z ≠ z) :
      Function.Injective fun n : ZMod p => (n • v) +ᵥ z := by
    intro n m e
    by_contra ne
    have fix : ((n - m) • v) +ᵥ z = z := by
      have := congrArg (fun q => (-(m • v)) +ᵥ q) e
      simp only [← add_vadd, neg_add_cancel, zero_vadd] at this
      rwa [neg_add_eq_sub, ← sub_smul] at this
    have nsm (k : ℕ) : (k • ((n - m) • v)) +ᵥ z = z := by
      induction k with
      | zero => rw [zero_smul, zero_vadd]
      | succ k ih => rw [succ_nsmul, add_vadd, fix, ih]
    have := nsm ((n - m)⁻¹).val
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, inv_smul_smul₀ (sub_ne_zero.mpr ne)]
      at this
    exact hv this
  let f : Bool × ZMod p → Z := fun z => if z.1 then (z.2 • u) +ᵥ x else (z.2 • u') +ᵥ y
  have cross (n m : ZMod p) : (n • u) +ᵥ x ≠ (m • u') +ᵥ y := by
    intro e
    refine no (-(m • u') + n • u) ?_
    rw [add_vadd, e, neg_vadd_vadd]
  have finj : Function.Injective f := by
    rintro ⟨s, n⟩ ⟨s', m⟩ e
    cases s <;> cases s' <;> simp only [f, Bool.false_eq_true, ite_false, ite_true] at e
    · rw [inj y u' hu' e]
    · exact absurd e.symm (cross _ _)
    · exact absurd e (cross _ _)
    · rw [inj x u hu e]
  have := Fintype.card_le_of_injective f finj
  rw [Fintype.card_prod, Fintype.card_bool, ZMod.card] at this
  omega

/-- Whatever finite objects are added, recovering the terms needs one of them to have `2p` points. -/
theorem exists_large [Nonempty I] (odd : p ≠ 2) [∀ k, AddAction (I → ZMod p) (Y k)]
    [∀ k, Fintype (Y k)] (rec : Recovers (I → ZMod p) (Car P Y)) :
    ∃ k, 2 * p ≤ Fintype.card (Y k) := by
  by_contra c
  push Not at c
  exact not_recovers odd (fun k => one_orbit_of_card (c k)) rec

/-- The least size of a single added object that recovers the terms is `2p`. -/
theorem minimum_single [Nontrivial I] (hP : Complete P) (odd : p ≠ 2) :
    IsLeast {n | ∃ (Z : Type) (_ : Fintype Z) (_ : AddAction (I → ZMod p) Z),
      Fintype.card Z = n ∧ Recovers (I → ZMod p) (Car P (fun _ : Unit => Z))} (2 * p) := by
  constructor
  · obtain ⟨i⟩ : Nonempty I := inferInstance
    exact ⟨Two (unit (p := p) i), inferInstance, inferInstance, card_two _, recovers_two hP odd _⟩
  · rintro n ⟨Z, _, _, rfl, rec⟩
    obtain ⟨_, h⟩ := exists_large (Y := fun _ : Unit => Z) odd rec
    exact h

end UnarioPrimo

#print axioms UnarioPrimo.base_iff
#print axioms UnarioPrimo.recovers_two
#print axioms UnarioPrimo.not_recovers
#print axioms UnarioPrimo.exists_large
#print axioms UnarioPrimo.minimum_single
