/-
Copyright (c) 2027 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.UnarioPrimoAridad

/-!
# Odd primes: the two minima and the classification of the `2p`-point additions

Idea: an added object of `2p` points that recovers the terms must have two orbits of `p` points, one for each
of two characters. If the characters differ, no arrow leaves the added object towards the base, so the rule
"shift the first argument when the two arguments lie in different orbits" is natural.

Scope: the setting of `UnarioPrimoAridad`: `V = I → ZMod p`, `p` odd, rank at least two, a complete choice of
planes, all equivariant maps as arrows. The added objects are finite `V`-sets.

Open: the classification of the families with several added objects of total `2p` is not stated separately.

## Main results

* `minimum_max`, `minimum_total`: least largest size `2 * p`; under that cap, least total `2 * p`.
* `pair_not_recovers`: two orbits with different characters do not recover the terms (any prime).
* `single_classification`: one added object of `2 * p` points recovers iff it is `Two a`.
* `two_iso`: the objects `Two a` are pairwise non-isomorphic.
-/

@[expose] public section

namespace UnarioPrimo

open Finset

variable {p : ℕ} [Fact p.Prime] {I D : Type} [Fintype I] [LinearOrder I] {P : D → Plane p I}

/-! ### The two minima -/

/-- The least possible largest size of the added objects is `2 * p`. -/
theorem minimum_max [Nontrivial I] (hP : Complete P) (odd : p ≠ 2) :
    IsLeast {n | ∃ (K : Type) (_ : Fintype K) (Y : K → Type) (_ : ∀ k, Fintype (Y k))
      (_ : ∀ k, AddAction (I → ZMod p) (Y k)),
      Recovers (I → ZMod p) (Car P Y) ∧ univ.sup (fun k => Fintype.card (Y k)) = n} (2 * p) := by
  constructor
  · obtain ⟨i⟩ : Nonempty I := inferInstance
    refine ⟨Unit, inferInstance, fun _ => Two (unit (p := p) i), fun _ => inferInstance,
      fun _ => inferInstance, recovers_two hP odd _, ?_⟩
    simp only [card_two]
    exact sup_const univ_nonempty _
  · rintro n ⟨K, _, Y, _, _, rec, rfl⟩
    obtain ⟨k, h⟩ := exists_large odd rec
    exact h.trans (le_sup (f := fun k => Fintype.card (Y k)) (mem_univ k))

/-- Among the additions whose objects have at most `2 * p` points, the least total size is `2 * p`. -/
theorem minimum_total [Nontrivial I] (hP : Complete P) (odd : p ≠ 2) :
    IsLeast {n | ∃ (K : Type) (_ : Fintype K) (Y : K → Type) (_ : ∀ k, Fintype (Y k))
      (_ : ∀ k, AddAction (I → ZMod p) (Y k)),
      (∀ k, Fintype.card (Y k) ≤ 2 * p) ∧ Recovers (I → ZMod p) (Car P Y) ∧
        ∑ k, Fintype.card (Y k) = n} (2 * p) := by
  constructor
  · obtain ⟨i⟩ : Nonempty I := inferInstance
    refine ⟨Unit, inferInstance, fun _ => Two (unit (p := p) i), fun _ => inferInstance,
      fun _ => inferInstance, fun _ => (card_two _).le, recovers_two hP odd _, ?_⟩
    simp [card_two]
  · rintro n ⟨K, _, Y, _, _, _, rec, rfl⟩
    obtain ⟨k, h⟩ := exists_large odd rec
    exact h.trans (single_le_sum (f := fun k => Fintype.card (Y k)) (fun _ _ => Nat.zero_le _) (mem_univ k))

/-! ### Recovery is invariant under isomorphism of the objects -/

theorem Recovers.congr {G O : Type} [AddCommGroup G] {X X' : O → Type} [∀ o, AddAction G (X o)]
    [∀ o, AddAction G (X' o)] (e : ∀ o, X o ≃ X' o)
    (he : ∀ o (g : G) x, e o (g +ᵥ x) = g +ᵥ e o x) (h : Recovers G X) : Recovers G X' := by
  have hs (o : O) (g : G) (y : X' o) : (e o).symm (g +ᵥ y) = g +ᵥ (e o).symm y := by
    apply (e o).injective
    rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  intro J _
  obtain ⟨inj, surj⟩ := h J
  constructor
  · intro z z' hz
    refine inj z z' (funext fun o => funext fun t => (e o).injective ?_)
    change e o (z.2 +ᵥ t z.1) = e o (z'.2 +ᵥ t z'.1)
    rw [he, he]
    exact congrFun (congrFun hz o) (fun j => e o (t j))
  · intro F' hF'
    let F : ∀ o, (J → X o) → X o := fun o t => (e o).symm (F' o (fun j => e o (t j)))
    have hF : IsNatural (G := G) X F := by
      intro o o' f eq t
      have n := hF' o o' (fun y => e o' (f ((e o).symm y))) (fun g y => by
          rw [hs, eq, he]) (fun j => e o (t j))
      simp only [Function.comp_def, Equiv.symm_apply_apply] at n
      change f ((e o).symm (F' o fun j => e o (t j))) = (e o').symm (F' o' fun j => e o' (f (t j)))
      rw [← n, Equiv.symm_apply_apply]
    obtain ⟨z, hz⟩ := surj F hF
    refine ⟨z, funext fun o => funext fun t => ?_⟩
    have q : z.2 +ᵥ (e o).symm (t z.1) = (e o).symm (F' o (fun j => e o ((e o).symm (t j)))) :=
      congrFun (congrFun hz o) (fun j => (e o).symm (t j))
    simp only [Equiv.apply_symm_apply] at q
    rw [← hs] at q
    exact (e o).symm.injective q

/-- Recovery only depends on the added object up to equivariant bijection. -/
theorem recovers_of_equiv {Y Z : Type} [AddAction (I → ZMod p) Y] [AddAction (I → ZMod p) Z]
    (e : Y ≃ Z) (he : ∀ (v : I → ZMod p) y, e (v +ᵥ y) = v +ᵥ e y)
    (h : Recovers (I → ZMod p) (Car P (fun _ : Unit => Y))) :
    Recovers (I → ZMod p) (Car P (fun _ : Unit => Z)) := by
  let f : ∀ o, Car P (fun _ : Unit => Y) o ≃ Car P (fun _ : Unit => Z) o
    | .inl _ => Equiv.refl _
    | .inr (.inl _) => Equiv.refl _
    | .inr (.inr _) => e
  refine h.congr f ?_
  rintro (a | d | k) g x
  · rfl
  · rfl
  · exact he g x

/-! ### Two orbits of `p` points -/

/-- Two orbits of `p` points, with the characters `q false` and `q true`. -/
def Pair (_q : Bool → Pt p I) : Type := Bool × ZMod p

instance (q : Bool → Pt p I) : AddAction (I → ZMod p) (Pair q) where
  vadd v x := (Prod.fst (β := ZMod p) x, Prod.snd (α := Bool) x + ev (q (Prod.fst (β := ZMod p) x)).val v)
  zero_vadd x := Prod.ext rfl (show Prod.snd (α := Bool) x + ev (q (Prod.fst (β := ZMod p) x)).val 0 = _ by
    rw [ev_zero, add_zero])
  add_vadd u v x := Prod.ext rfl (show
      Prod.snd (α := Bool) x + ev (q (Prod.fst (β := ZMod p) x)).val (u + v) =
      Prod.snd (α := Bool) x + ev (q (Prod.fst (β := ZMod p) x)).val v +
        ev (q (Prod.fst (β := ZMod p) x)).val u by
    rw [ev_add, add_comm (ev _ u), add_assoc])

/-- Different characters: terms are not recovered, whatever the prime. -/
theorem pair_not_recovers [Nonempty I] (q : Bool → Pt p I) (ne : q false ≠ q true) :
    ¬ Recovers (I → ZMod p) (Car P (fun _ : Unit => Pair q)) := by
  classical
  intro rec
  have qinj : ∀ s s', q s = q s' → s = s' := by
    intro s s' h
    cases s <;> cases s'
    · rfl
    · exact absurd h ne
    · exact absurd h.symm ne
    · rfl
  let M : (Fin 2 → Bool × ZMod p) → Bool × ZMod p := fun t =>
    if (t 0).1 = (t 1).1 then t 0 else ((t 0).1, (t 0).2 + 1)
  let F : ∀ o, (Fin 2 → Car P (fun _ : Unit => Pair q) o) → Car P (fun _ : Unit => Pair q) o
    | .inl _ => fun t => t 0
    | .inr (.inl _) => fun t => t 0
    | .inr (.inr _) => M
  have hF : IsNatural (G := I → ZMod p) (Car P (fun _ : Unit => Pair q)) F := by
    have trans : ∀ (o : Pt p I ⊕ (D ⊕ Unit)), (∀ k, o ≠ .inr (.inr k)) →
        ∀ x y : Car P (fun _ : Unit => Pair q) o, ∃ g : I → ZMod p, g +ᵥ x = y := by
      rintro (a | d | k) no x y
      · change ZMod p at x y
        obtain ⟨v, hv⟩ := ev_surj a (y - x)
        exact ⟨v, show x + ev a.val v = y by rw [hv, add_sub_cancel]⟩
      · change ZMod p × ZMod p at x y
        obtain ⟨v, hv⟩ := obs_surj (P d) (y - x)
        exact ⟨v, show x + obs (P d) v = y by rw [hv, add_sub_cancel]⟩
      · exact absurd rfl (no k)
    -- arrows from a transitive object into the added one stay in one orbit
    have into : ∀ (o : Pt p I ⊕ (D ⊕ Unit)), (∀ k, o ≠ .inr (.inr k)) →
        ∀ h : Car P (fun _ : Unit => Pair q) o → Bool × ZMod p,
        (∀ (g : I → ZMod p) x, h (g +ᵥ x) = ((h x).1, (h x).2 + ev (q (h x).1).val g)) →
        ∀ t : Fin 2 → Car P (fun _ : Unit => Pair q) o, M (fun j => h (t j)) = h (t 0) := by
      intro o no h e t
      obtain ⟨g, hg⟩ := trans o no (t 0) (t 1)
      have : (h (t 0)).1 = (h (t 1)).1 := by rw [← hg, e]
      exact ite_eq_left this
    rintro (a | d | k) (b | d' | k') h e t
    · rfl
    · rfl
    · exact (into (.inl a) (fun _ => by simp) h e t).symm
    · rfl
    · rfl
    · exact (into (.inr (.inl d)) (fun _ => by simp) h e t).symm
    · -- no arrow from the added object to a line
      exfalso
      change Bool × ZMod p → ZMod p at h
      have e' (g : I → ZMod p) (x : Bool × ZMod p) :
          h (x.1, x.2 + ev (q x.1).val g) = h x + ev b.val g := e g x
      have key (s : Bool) : b = q s := span_one fun v hv => by
        have z := e' v (s, 0)
        change h (s, 0 + ev (q s).val v) = h (s, 0) + ev b.val v at z
        rwa [hv, add_zero, left_eq_add] at z
      exact ne ((key false).symm.trans (key true))
    · -- nor to a plane
      exfalso
      change Bool × ZMod p → ZMod p × ZMod p at h
      have e' (g : I → ZMod p) (x : Bool × ZMod p) :
          h (x.1, x.2 + ev (q x.1).val g) = h x + obs (P d') g := e g x
      have z (v : I → ZMod p) (hv : ev (q false).val v = 0) : obs (P d') v = 0 := by
        have z := e' v (false, 0)
        change h (false, 0 + ev (q false).val v) = h (false, 0) + obs (P d') v at z
        rwa [hv, add_zero, left_eq_add] at z
      have ha : (P d').a = q false := span_one fun v hv => congrArg Prod.fst (z v hv)
      have hb : (P d').b = q false := span_one fun v hv => congrArg Prod.snd (z v hv)
      exact (P d').ne (ha.trans hb.symm)
    · change Bool × ZMod p → Bool × ZMod p at h
      change h (M t) = M (fun j => h (t j))
      have e' (g : I → ZMod p) (x : Bool × ZMod p) :
          h (x.1, x.2 + ev (q x.1).val g) = ((h x).1, (h x).2 + ev (q (h x).1).val g) := e g x
      have bit (x : Bool × ZMod p) : (h x).1 = x.1 := by
        have : q (h x).1 = q x.1 := span_one fun v hv => by
          have z := e' v x
          rw [hv, add_zero, Prod.mk.eta] at z
          have z' := congrArg Prod.snd z
          change (h x).2 = (h x).2 + ev (q (h x).1).val v at z'
          rwa [left_eq_add] at z'
        exact qinj _ _ this
      have step (x : Bool × ZMod p) : h (x.1, x.2 + 1) = ((h x).1, (h x).2 + 1) := by
        obtain ⟨v, hv⟩ := ev_surj (q x.1) 1
        have z := e' v x
        rw [bit x, hv] at z
        rw [z, bit x]
      let t' : Fin 2 → Bool × ZMod p := t
      change h (M t') = M (fun j => h (t' j))
      by_cases c : (t' 0).1 = (t' 1).1
      · have c' : (h (t' 0)).1 = (h (t 1)).1 := (bit (t' 0)).trans (c.trans (bit (t' 1)).symm)
        simp only [M, ite_eq_left c]
        exact (ite_eq_left c').symm
      · have c' : ¬ (h (t' 0)).1 = (h (t' 1)).1 := fun e => c ((bit (t' 0)).symm.trans (e.trans (bit (t' 1))))
        simp only [M, ite_eq_right c, ite_eq_right c']
        exact step (t' 0)
  obtain ⟨⟨i, v⟩, h⟩ := (rec (Fin 2)).2 F hF
  have line (a : Pt p I) (t : Fin 2 → ZMod p) : t i + ev a.val v = t 0 :=
    congrFun (congrFun h (.inl a)) t
  have i0 : i = 0 := by
    obtain ⟨k⟩ := ‹Nonempty I›
    have z := line (unit k) 0
    simp only [Pi.zero_apply, zero_add] at z
    have o := line (unit k) (Pi.single 1 1)
    rw [z, add_zero, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at o
    by_contra c
    have : i = 1 := by omega
    rw [this, Pi.single_eq_same] at o
    exact one_ne_zero o
  have v0 : v = 0 := by
    funext k
    have z := line (unit k) 0
    simpa only [Pi.zero_apply, zero_add, unit, ev_single_left, one_mul] using z
  subst i0 v0
  have z := congrFun (congrFun h (.inr (.inr ()))) ![(false, 0), (true, 0)]
  change ((false, (0 : ZMod p) + ev (q false).val 0) : Bool × ZMod p) = M ![(false, 0), (true, 0)] at z
  have m : M ![(false, 0), (true, 0)] = (false, (0 : ZMod p) + 1) := by simp [M]
  rw [m, ev_zero] at z
  have z' := congrArg Prod.snd z
  simp at z'

/-! ### Classification of the single additions of `2 * p` points -/

/-- A finite action of `2 * p` points with two orbits that are not points is a `Pair`. -/
theorem pair_form {Z : Type} [Fintype Z] [AddAction (I → ZMod p) Z]
    (card : Fintype.card Z = 2 * p) (x : Bool → Z)
    (apart : ∀ v : I → ZMod p, v +ᵥ x true ≠ x false)
    (moved : ∀ s, ∃ u : I → ZMod p, u +ᵥ x s ≠ x s) :
    ∃ (q : Bool → Pt p I) (e : Pair q ≃ Z), ∀ (v : I → ZMod p) y, e (v +ᵥ y) = v +ᵥ e y := by
  classical
  choose u hu using moved
  -- an orbit that is not a point has at least `p` elements
  have inj (s : Bool) : Function.Injective fun n : ZMod p => (n • u s) +ᵥ x s := by
    intro n m e
    by_contra ne
    have fix : ((n - m) • u s) +ᵥ x s = x s := by
      have := congrArg (fun q => (-(m • u s)) +ᵥ q) e
      simp only [← add_vadd, neg_add_cancel, zero_vadd] at this
      rwa [neg_add_eq_sub, ← sub_smul] at this
    have nsm (k : ℕ) : (k • ((n - m) • u s)) +ᵥ x s = x s := by
      induction k with
      | zero => rw [zero_smul, zero_vadd]
      | succ k ih => rw [succ_nsmul, add_vadd, fix, ih]
    have := nsm ((n - m)⁻¹).val
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, inv_smul_smul₀ (sub_ne_zero.mpr ne)]
      at this
    exact hu s this
  have cross (v w : I → ZMod p) : v +ᵥ x true ≠ w +ᵥ x false := by
    intro e
    refine apart (-w + v) ?_
    rw [add_vadd, e, neg_vadd_vadd]
  let f : Bool × ZMod p → Z := fun z => (z.2 • u z.1) +ᵥ x z.1
  have finj : Function.Injective f := by
    rintro ⟨s, n⟩ ⟨s', m⟩ e
    cases s <;> cases s'
    · exact Prod.ext rfl (inj false e)
    · exact absurd e.symm (cross _ _)
    · exact absurd e (cross _ _)
    · exact Prod.ext rfl (inj true e)
  have fbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨finj, by rw [Fintype.card_prod, Fintype.card_bool, ZMod.card, card]⟩
  -- the action on the orbit of `x s` goes through an additive functional
  have hit (s : Bool) (v : I → ZMod p) : ∃ n : ZMod p, (n • u s) +ᵥ x s = v +ᵥ x s := by
    obtain ⟨⟨s', n⟩, h⟩ := fbij.surjective (v +ᵥ x s)
    have : s' = s := by
      cases s <;> cases s'
      · rfl
      · exact absurd h (cross _ _)
      · exact absurd h.symm (cross _ _)
      · rfl
    subst this
    exact ⟨n, h⟩
  choose α hα using hit
  have add (s : Bool) (v w : I → ZMod p) : α s (v + w) = α s v + α s w := by
    apply inj s
    change (α s (v + w) • u s) +ᵥ x s = ((α s v + α s w) • u s) +ᵥ x s
    calc (α s (v + w) • u s) +ᵥ x s = v +ᵥ (w +ᵥ x s) := by rw [hα, add_vadd]
      _ = v +ᵥ ((α s w • u s) +ᵥ x s) := by rw [hα]
      _ = (α s w • u s) +ᵥ (v +ᵥ x s) := by rw [← add_vadd, add_comm, add_vadd]
      _ = (α s w • u s) +ᵥ ((α s v • u s) +ᵥ x s) := by rw [hα]
      _ = ((α s v + α s w) • u s) +ᵥ x s := by rw [← add_vadd, ← add_smul, add_comm (α s w)]
  let φ (s : Bool) : (I → ZMod p) →+ ZMod p := AddMonoidHom.mk' (α s) (add s)
  let c (s : Bool) : I → ZMod p := fun i => α s (Pi.single i 1)
  have rep (s : Bool) (v : I → ZMod p) : α s v = ev (c s) v := by
    change φ s v = _
    conv_lhs => rw [← univ_sum_single v]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    have : Pi.single i (v i) = v i • (Pi.single i 1 : I → ZMod p) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, ZMod.map_smul, smul_eq_mul, mul_comm]
    rfl
  have cne (s : Bool) : c s ≠ 0 := by
    intro z
    have h := hα s (u s)
    rw [rep, z] at h
    have : ev (0 : I → ZMod p) (u s) = 0 := by simp [ev]
    rw [this, zero_smul, zero_vadd] at h
    exact hu s h.symm
  let q (s : Bool) : Pt p I := normalize (c s) (cne s)
  let k (s : Bool) : ZMod p := c s (first (c s) (cne s))
  have kne (s : Bool) : k s ≠ 0 := first_ne (c s) (cne s)
  have ck (s : Bool) (v : I → ZMod p) : α s v = k s * ev (q s).val v := by
    rw [rep, ← ev_left_smul]
    exact congrArg (fun a => ev a v) (normalize_spec (c s) (cne s))
  let g : Bool × ZMod p → Z := fun z => ((k z.1 * z.2) • u z.1) +ᵥ x z.1
  have ginj : Function.Injective g := by
    rintro ⟨s, n⟩ ⟨s', m⟩ e
    have := finj (a₁ := (s, k s * n)) (a₂ := (s', k s' * m)) e
    obtain ⟨h1, h2⟩ := Prod.mk.inj this
    subst h1
    rw [mul_left_cancel₀ (kne s) h2]
  have gbij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨ginj, by rw [Fintype.card_prod, Fintype.card_bool, ZMod.card, card]⟩
  refine ⟨q, Equiv.ofBijective g gbij, fun v y => ?_⟩
  change Bool × ZMod p at y
  obtain ⟨s, n⟩ := y
  change ((k s * (n + ev (q s).val v)) • u s) +ᵥ x s = v +ᵥ (((k s * n) • u s) +ᵥ x s)
  symm
  calc v +ᵥ (((k s * n) • u s) +ᵥ x s) = ((k s * n) • u s) +ᵥ (v +ᵥ x s) := by
        rw [← add_vadd, add_comm, add_vadd]
    _ = ((k s * n) • u s) +ᵥ ((α s v • u s) +ᵥ x s) := by rw [hα]
    _ = ((k s * (n + ev (q s).val v)) • u s) +ᵥ x s := by rw [← add_vadd, ← add_smul, ck, ← mul_add]

/-- One added object of `2 * p` points recovers the terms exactly when it is two copies of one character. -/
theorem single_classification [Nontrivial I] (hP : Complete P) (odd : p ≠ 2) {Z : Type} [Fintype Z]
    [AddAction (I → ZMod p) Z] (card : Fintype.card Z = 2 * p) :
    Recovers (I → ZMod p) (Car P (fun _ : Unit => Z)) ↔
      ∃ (a : Pt p I) (e : Z ≃ Two a), ∀ (v : I → ZMod p) z, e (v +ᵥ z) = v +ᵥ e z := by
  constructor
  · intro rec
    have two : ∃ x y : Z, (∀ v : I → ZMod p, v +ᵥ x ≠ y) ∧ (∃ u : I → ZMod p, u +ᵥ x ≠ x) ∧
        (∃ u : I → ZMod p, u +ᵥ y ≠ y) := by
      by_contra c
      refine not_recovers (Y := fun _ : Unit => Z) odd (fun _ x y => ?_) rec
      by_contra n
      simp only [not_or, not_exists, not_forall] at n
      exact c ⟨x, y, n.1, n.2.1, n.2.2⟩
    obtain ⟨x, y, no, mx, my⟩ := two
    let pt : Bool → Z := fun s => if s then x else y
    obtain ⟨q, e, he⟩ := pair_form card pt no (fun s => by
      cases s
      · exact my
      · exact mx)
    have same : q false = q true := by
      by_contra ne
      refine pair_not_recovers (P := P) q ne (recovers_of_equiv e.symm (fun v z => ?_) rec)
      apply e.injective
      rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have qc : ∀ s, q s = q false := fun s => by
      cases s
      · rfl
      · exact same.symm
    let f : Pair q ≃ Two (q false) := Equiv.refl (Bool × ZMod p)
    refine ⟨q false, e.symm.trans f, fun v z => ?_⟩
    have hz : e.symm (v +ᵥ z) = v +ᵥ e.symm z := by
      apply e.injective
      rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change f (e.symm (v +ᵥ z)) = v +ᵥ f (e.symm z)
    rw [hz]
    generalize e.symm z = w
    change Bool × ZMod p at w
    change ((w.1, w.2 + ev (q w.1).val v) : Bool × ZMod p) = (w.1, w.2 + ev (q false).val v)
    rw [qc]
  · rintro ⟨a, e, he⟩
    refine recovers_of_equiv e.symm (fun v y => ?_) (recovers_two hP odd a)
    apply e.injective
    rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The classification has no repetitions: `Two a ≅ Two b` forces `a = b`. -/
theorem two_iso {a b : Pt p I} (e : Two a ≃ Two b)
    (he : ∀ (v : I → ZMod p) x, e (v +ᵥ x) = v +ᵥ e x) : a = b := by
  refine (span_one fun v hv => ?_).symm
  let x : Two a := ((false, 0) : Bool × ZMod p)
  have fix : v +ᵥ x = x := by
    change ((false, (0 : ZMod p) + ev a.val v) : Bool × ZMod p) = (false, 0)
    rw [hv, add_zero]
  have z := he v x
  rw [fix] at z
  have z' := congrArg (Prod.snd (α := Bool) (β := ZMod p)) z
  change Prod.snd (α := Bool) (e x) = Prod.snd (α := Bool) (e x) + ev b.val v at z'
  rwa [left_eq_add] at z'

/-- Any nonzero character gives the same two copies as its normalized representative. -/
theorem two_of_ne_zero (c : I → ZMod p) (hc : c ≠ 0) :
    ∃ e : Bool × ZMod p ≃ Two (normalize c hc),
      ∀ (v : I → ZMod p) (s : Bool) (n : ZMod p), e (s, n + ev c v) = v +ᵥ e (s, n) := by
  set k := c (first c hc) with hk
  have k0 : k ≠ 0 := first_ne c hc
  let f : Bool × ZMod p ≃ Bool × ZMod p :=
    (Equiv.refl Bool).prodCongr (Equiv.mulLeft₀ k⁻¹ (inv_ne_zero k0))
  refine ⟨f, fun v s n => ?_⟩
  change ((s, k⁻¹ * (n + ev c v)) : Bool × ZMod p) =
    (s, k⁻¹ * n + ev (normalize c hc).val v)
  have : ev c v = k * ev (normalize c hc).val v := by
    rw [← ev_left_smul]
    exact congrArg (fun a => ev a v) (normalize_spec c hc)
  rw [this, mul_add, inv_mul_cancel_left₀ k0]

end UnarioPrimo

#print axioms UnarioPrimo.minimum_max
#print axioms UnarioPrimo.minimum_total
#print axioms UnarioPrimo.pair_not_recovers
#print axioms UnarioPrimo.single_classification
#print axioms UnarioPrimo.two_iso
#print axioms UnarioPrimo.two_of_ne_zero
