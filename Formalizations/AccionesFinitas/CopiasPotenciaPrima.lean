/-
Copyright (c) 2027 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.CopiasYPunto
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Int.GCD

/-!
# Two regular orbits are least exactly for prime powers

Idea: when `n` is a prime power, `φ n • g` moves no point with a nontrivial stabilizer. The rule
`x + φ n • g` when `y = g + x`, and `x` when `x`, `y` lie in different orbits, is then natural unless some
object has two regular orbits. When `n` is not a prime power, `CopiasYPunto` gives a smaller object.

Scope: the panel is the regular action of `ZMod n`, `n ≥ 3`, together with any family of nonempty single orbits
(possibly empty). All arities are finite and the arrows are all equivariant maps.

Open: the least size when `n` is not a prime power.

## Main results

* `cube`: for `n ≥ 3`, commuting with translations and moving by `0` or `1` under steps in `{0, 1}` forces a
  translated projection (an operation preserving the directed cycle with loops).
* `recovers_regular`: two regular orbits recover the terms for every `n ≥ 3`.
* `exists_large`: for a prime power `n ≥ 3`, recovery needs an added object with `2 * n` points.
* `least_iff`: `2 * n` is the least size of an added object iff `n` is a prime power.
* `classification`: for a prime power, the objects of `2 * n` points that recover are two regular orbits.
-/

@[expose] public section

namespace CopiasPotenciaPrima

open Finset
open UnarioPrimo (IsNatural term Recovers)
open CopiasYPunto (Fam on_orbits term_inj Mix recovers_coprime mix_lt card_mix)

/-! ### Lower bound -/

section Lower

variable {G O : Type} [AddCommGroup G] {X : O → Type} [∀ o, AddAction G (X o)]

/-- Some multiple `N • g` moves `x`. -/
def Full (G : Type) [AddCommGroup G] (N : ℕ) {Z : Type} [AddAction G Z] (x : Z) : Prop :=
  ∃ g : G, (N • g) +ᵥ x ≠ x

open scoped Classical in
/-- `x + N • g` when `y = g + x`, the first argument otherwise. -/
noncomputable def rule (N : ℕ) (o : O) (t : Fin 2 → X o) : X o :=
  if h : ∃ g : G, g +ᵥ t 0 = t 1 then (N • h.choose) +ᵥ t 0 else t 0

theorem nsmul_fix {Z : Type} [AddAction G Z] {x : Z} {g : G} (h : g +ᵥ x = x) (N : ℕ) : (N • g) +ᵥ x = x := by
  induction N with
  | zero => rw [zero_nsmul, zero_vadd]
  | succ N ih => rw [succ_nsmul, add_vadd, h, ih]

theorem rule_of (N : ℕ) {o : O} {t : Fin 2 → X o} (g : G) (e : g +ᵥ t 0 = t 1) :
    rule (G := G) N o t = (N • g) +ᵥ t 0 := by
  have h : ∃ g : G, g +ᵥ t 0 = t 1 := ⟨g, e⟩
  rw [rule, dite_eq_left h]
  have q := h.choose_spec.trans e.symm
  generalize h.choose = g' at q
  have fix : (-g + g') +ᵥ t 0 = t 0 := by rw [add_vadd, q, neg_vadd_vadd]
  have eq : N • g' = N • g + N • (-g + g') := by rw [← nsmul_add, add_neg_cancel_left]
  rw [eq, add_vadd, nsmul_fix fix]

/-- Natural as soon as every object has at most one orbit moved by multiples of `N`. -/
theorem rule_natural (N : ℕ) (one : ∀ (o : O) (x y : X o), Full G N x → Full G N y → ∃ g : G, g +ᵥ x = y) :
    IsNatural (G := G) X (rule (G := G) N) := by
  intro o o' h e t
  by_cases c : ∃ g : G, g +ᵥ t 0 = t 1
  · obtain ⟨g, hg⟩ := c
    rw [rule_of N g hg, e, rule_of N (t := h ∘ t) g]
    · rfl
    · exact (e g (t 0)).symm.trans (congrArg h hg)
  · have left : rule (G := G) N o t = t 0 := by rw [rule, dite_eq_right c]
    rw [left]
    by_cases c' : ∃ g : G, g +ᵥ h (t 0) = h (t 1)
    · obtain ⟨g, hg⟩ := c'
      rw [rule_of N (t := h ∘ t) g hg]
      change h (t 0) = (N • g) +ᵥ h (t 0)
      by_contra n
      have n' : (N • g) +ᵥ h (t 0) ≠ h (t 0) := Ne.symm n
      have f0 : Full G N (t 0) := ⟨g, fun z => n' (by rw [← e, z])⟩
      have f1 : Full G N (t 1) := ⟨g, fun z => by
        have z' : (N • g) +ᵥ h (t 1) = h (t 1) := by rw [← e, z]
        rw [← hg, ← add_vadd, add_comm, add_vadd] at z'
        exact n' (vadd_left_cancel g z')⟩
      exact c (one o _ _ f0 f1)
    · rw [rule, dite_eq_right (show ¬∃ g : G, g +ᵥ (h ∘ t) 0 = (h ∘ t) 1 from c')]
      rfl

end Lower

variable {n : ℕ} {K M : Type} {Q : K → Type} {Y : M → Type}

/-- In a prime power order, every nonzero element generates all the multiples of `φ n`. -/
theorem generates (pp : IsPrimePow n) (h : ZMod n) (h0 : h ≠ 0) (g : ZMod n) :
    ∃ c : ℕ, c • h = n.totient • g := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp pp
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  obtain ⟨j, hj, ej⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right h.val (p ^ k))
  have jk : j ≤ k - 1 := by
    have : j ≠ k := by
      rintro rfl
      have d := Nat.gcd_dvd_left h.val (p ^ j)
      rw [ej] at d
      have v0 : h.val ≠ 0 := (ZMod.val_ne_zero h).mpr h0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero v0) d) (not_le.mpr (ZMod.val_lt h))
    omega
  obtain ⟨m, hm⟩ : p ^ j ∣ (p ^ k).totient := by
    rw [Nat.totient_prime_pow hp hk]
    exact (pow_dvd_pow p jk).mul_right _
  have bez : ((p ^ j : ℕ) : ZMod (p ^ k)) = h * ((Nat.gcdA h.val (p ^ k) : ℤ) : ZMod (p ^ k)) := by
    have e := congrArg (Int.cast : ℤ → ZMod (p ^ k)) (Nat.gcd_eq_gcd_ab h.val (p ^ k))
    rw [ej, Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at e
    exact e
  refine ⟨(((Nat.gcdA h.val (p ^ k) : ℤ) : ZMod (p ^ k)) * m * g).val, ?_⟩
  rw [nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, hm, Nat.cast_mul, bez]
  ring

/-- In a prime power order, a point moved by a multiple of `φ n` has trivial stabilizer. -/
theorem free_of_full (pp : IsPrimePow n) {Z : Type} [AddAction (ZMod n) Z] (x : Z)
    (fx : Full (ZMod n) n.totient x) (h : ZMod n) (e : h +ᵥ x = x) : h = 0 := by
  by_contra h0
  obtain ⟨g, hg⟩ := fx
  obtain ⟨c, hc⟩ := generates pp h h0 g
  exact hg (hc ▸ nsmul_fix e c)

theorem totient_bounds (hn : 2 < n) : 1 < n.totient ∧ n.totient < n := by
  refine ⟨?_, Nat.totient_lt n (by omega)⟩
  have h0 : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have h1 : n.totient ≠ 1 := fun e => by
    have := Nat.totient_eq_one_iff.mp e
    omega
  omega

theorem cast_ne {u v : ℕ} (hu : u < n) (hv : v < n) (ne : u ≠ v) : (u : ZMod n) ≠ v := by
  intro e
  have := (ZMod.natCast_eq_natCast_iff' u v n).mp e
  rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at this
  exact ne this

variable [∀ k, AddAction (ZMod n) (Q k)] [∀ l, AddAction (ZMod n) (Y l)]

/-- If no added object has two full orbits, terms are not recovered. -/
theorem not_recovers (hn : 2 < n) (orbit : ∀ k (x y : Q k), ∃ g : ZMod n, g +ᵥ x = y)
    (one : ∀ l (x y : Y l), Full (ZMod n) n.totient x → Full (ZMod n) n.totient y → ∃ g : ZMod n, g +ᵥ x = y) :
    ¬ Recovers (ZMod n) (Fam (ZMod n) Q Y) := by
  intro rec
  have nat := rule_natural (G := ZMod n) (X := Fam (ZMod n) Q Y) n.totient (by
    rintro (_ | k | l) x y fx fy
    · change ZMod n at x y
      exact ⟨y - x, sub_add_cancel y x⟩
    · exact orbit k x y
    · exact one l x y fx fy)
  obtain ⟨⟨i, v⟩, h⟩ := (rec (Fin 2)).2 _ nat
  have val (t : Fin 2 → ZMod n) : v + t i = n.totient • (t 1 - t 0) + t 0 :=
    (congrFun (congrFun h (.inl ())) t).trans
      (rule_of (X := Fam (ZMod n) Q Y) (o := .inl ()) n.totient (t := t) (t 1 - t 0) (sub_add_cancel _ _))
  have v0 : v = 0 := by simpa using val 0
  have e := val ![0, 1]
  obtain ⟨b1, b2⟩ := totient_bounds hn
  rw [v0, zero_add] at e
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, add_zero, nsmul_eq_mul, mul_one] at e
  revert e
  fin_cases i
  · intro e
    exact cast_ne (u := 0) (by omega) b2 (by omega) (by simpa using e)
  · intro e
    exact cast_ne (u := 1) (by omega) b2 (by omega) (by simpa using e)

/-- Two regular orbits. -/
def W (n : ℕ) : Type := Bool × ZMod n

instance [NeZero n] : Fintype (W n) := inferInstanceAs (Fintype (Bool × ZMod n))

instance : AddAction (ZMod n) (W n) where
  vadd g x := (Prod.fst (β := ZMod n) x, g + Prod.snd (α := Bool) x)
  zero_vadd x := Prod.ext rfl (zero_add (Prod.snd (α := Bool) x))
  add_vadd u v x := Prod.ext rfl (add_assoc u v (Prod.snd (α := Bool) x))

theorem card_W [NeZero n] : Fintype.card (W n) = 2 * n := by
  change Fintype.card (Bool × ZMod n) = 2 * n
  rw [Fintype.card_prod, Fintype.card_bool, ZMod.card]

/-- Two free orbits inside an action. -/
theorem two_orbits {Z : Type} [AddAction (ZMod n) Z] (x : Bool → Z)
    (free : ∀ s (g : ZMod n), g +ᵥ x s = x s → g = 0) (apart : ∀ g : ZMod n, g +ᵥ x true ≠ x false) :
    Function.Injective fun z : Bool × ZMod n => z.2 +ᵥ x z.1 := by
  have cross (a b : ZMod n) : a +ᵥ x true ≠ b +ᵥ x false := by
    intro e
    refine apart (-b + a) ?_
    rw [add_vadd, e, neg_vadd_vadd]
  have inj (s : Bool) (a b : ZMod n) (e : a +ᵥ x s = b +ᵥ x s) : a = b := by
    have : (-b + a) +ᵥ x s = x s := by rw [add_vadd, e, neg_vadd_vadd]
    exact (neg_add_eq_zero.mp (free s _ this)).symm
  rintro ⟨s, a⟩ ⟨s', b⟩ e
  cases s <;> cases s'
  · rw [inj false a b e]
  · exact absurd e.symm (cross _ _)
  · exact absurd e (cross _ _)
  · rw [inj true a b e]

theorem exists_two (pp : IsPrimePow n) (hn : 2 < n) (orbit : ∀ k (x y : Q k), ∃ g : ZMod n, g +ᵥ x = y)
    (rec : Recovers (ZMod n) (Fam (ZMod n) Q Y)) :
    ∃ l, ∃ x : Bool → Y l, Function.Injective fun z : Bool × ZMod n => z.2 +ᵥ x z.1 := by
  by_contra c
  refine not_recovers hn orbit (fun l x y fx fy => ?_) rec
  by_contra no
  let pt : Bool → Y l := fun s => if s then x else y
  refine c ⟨l, pt, two_orbits pt (fun s g e => ?_) fun g e => no ⟨g, e⟩⟩
  cases s
  · exact free_of_full pp y fy g e
  · exact free_of_full pp x fx g e

/-- For a prime power, whatever finite objects are added, recovering the terms needs one of them to have
    `2 * n` points. -/
theorem exists_large [∀ l, Fintype (Y l)] (pp : IsPrimePow n) (hn : 2 < n)
    (orbit : ∀ k (x y : Q k), ∃ g : ZMod n, g +ᵥ x = y) (rec : Recovers (ZMod n) (Fam (ZMod n) Q Y)) :
    ∃ l, 2 * n ≤ Fintype.card (Y l) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨l, x, inj⟩ := exists_two pp hn orbit rec
  refine ⟨l, ?_⟩
  have := Fintype.card_le_of_injective _ inj
  rwa [Fintype.card_prod, Fintype.card_bool, ZMod.card] at this

/-! ### Two regular orbits recover the terms, for every `n ≥ 3` -/

/-- A cyclic sum of `n` bits that vanishes modulo `n` has all its bits equal. -/
theorem equal_bits (hn : 2 < n) (b : ℕ → ZMod n) (h01 : ∀ k, b k = 0 ∨ b k = 1)
    (sum : ∑ k ∈ range n, b k = 0) : b 1 = b 0 := by
  classical
  have : Fact (1 < n) := ⟨by omega⟩
  have eq : ∑ k ∈ range n, b k = (((range n).filter fun k => b k = 1).card : ZMod n) := by
    rw [← sum_boole]
    refine sum_congr rfl fun k _ => ?_
    rcases h01 k with h | h <;> simp [h]
  rw [eq, ZMod.natCast_eq_zero_iff] at sum
  by_contra ne
  have both : ∃ u ∈ range n, ∃ v ∈ range n, b u = 1 ∧ b v ≠ 1 := by
    have r0 : 0 ∈ range n := mem_range.mpr (by omega)
    have r1 : 1 ∈ range n := mem_range.mpr (by omega)
    rcases h01 0 with h | h <;> rcases h01 1 with k | k
    · exact absurd (k.trans h.symm) ne
    · exact ⟨1, r1, 0, r0, k, by rw [h]; exact zero_ne_one⟩
    · exact ⟨0, r0, 1, r1, h, by rw [k]; exact zero_ne_one⟩
    · exact absurd (k.trans h.symm) ne
  obtain ⟨u, hu, v, hv, bu, bv⟩ := both
  have pos : 0 < ((range n).filter fun k => b k = 1).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, bu⟩⟩
  have lt : ((range n).filter fun k => b k = 1).card < n := by
    have := card_lt_card (filter_ssubset (p := fun k => b k = 1).mpr ⟨v, hv, bv⟩)
    rwa [card_range] at this
  exact absurd (Nat.le_of_dvd pos sum) (not_le.mpr lt)

/-- Invariance under all basis steps gives a constant. -/
theorem const_of_steps [NeZero n] {J α : Type} [Fintype J] [DecidableEq J] (φ : (J → ZMod n) → α)
    (step : ∀ i x, φ (x + Pi.single i 1) = φ x) (x : J → ZMod n) : φ x = φ 0 := by
  have many (i : J) (m : ℕ) (y : J → ZMod n) : φ (y + m • Pi.single i 1) = φ y := by
    induction m with
    | zero => rw [zero_smul, add_zero]
    | succ m ih => rw [succ_nsmul, ← add_assoc, step, ih]
  have sum (s : Finset J) : φ (∑ i ∈ s, Pi.single i (x i)) = φ 0 := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]
    | insert i s hi ih =>
      have e : Pi.single i (x i) = (x i).val • (Pi.single i 1 : J → ZMod n) := by
        rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [sum_insert hi, add_comm, e, many, ih]
  rw [← sum univ, univ_sum_single]

/-- For `n ≥ 3`, a function on `(ZMod n) ^ J` that commutes with the diagonal translations and moves by `0` or
    `1` when the arguments move by `0` or `1` each is a translated projection. -/
theorem cube (hn : 2 < n) {J : Type} [Fintype J] [DecidableEq J] (f : (J → ZMod n) → ZMod n)
    (shift : ∀ x g, f (fun j => x j + g) = f x + g)
    (bit : ∀ x (c : J → Bool), f (fun j => x j + if c j then 1 else 0) - f x = 0 ∨
      f (fun j => x j + if c j then 1 else 0) - f x = 1) :
    ∃ i, ∀ x, f x = f 0 + x i := by
  have : NeZero n := ⟨by omega⟩
  have ne1 : (1 : ZMod n) ≠ 0 := by
    simpa using cast_ne (u := 1) (v := 0) (by omega) (by omega) (by omega)
  have ne2 : (1 + 1 : ZMod n) ≠ 0 := by
    have := cast_ne (u := 2) (v := 0) (by omega) (by omega) (by omega)
    rwa [Nat.cast_ofNat, Nat.cast_zero, ← one_add_one_eq_two] at this
  set δ : J → (J → ZMod n) → ZMod n := fun j x => f (x + Pi.single j 1) - f x with hδ
  have ind (x : J → ZMod n) (c : J → Bool) (y : J → ZMod n)
      (hy : ∀ j, y j = if c j then 1 else 0) : f (x + y) - f x = 0 ∨ f (x + y) - f x = 1 := by
    have : x + y = fun j => x j + if c j then 1 else 0 := funext fun j => by rw [Pi.add_apply, hy]
    rw [this]
    exact bit x c
  have d01 (j : J) (x : J → ZMod n) : δ j x = 0 ∨ δ j x = 1 :=
    ind x (fun m => decide (m = j)) _ fun m => by simp [Pi.single_apply]
  have same (j : J) (x : J → ZMod n) : δ j (x + Pi.single j 1) = δ j x := by
    have h := equal_bits hn (fun k => δ j (x + k • Pi.single j 1)) (fun k => d01 j _) (by
      have tele : ∀ k, δ j (x + k • Pi.single j 1) =
          f (x + (k + 1) • Pi.single j 1) - f (x + k • Pi.single j 1) := fun k => by
        simp only [hδ]
        rw [succ_nsmul, add_assoc]
      have zero : n • (Pi.single j 1 : J → ZMod n) = 0 := by
        funext m
        simp
      simp only [tele]
      refine (sum_range_sub (fun k => f (x + k • (Pi.single j 1 : J → ZMod n))) n).trans ?_
      simp only [zero, zero_smul, sub_self])
    simpa using h
  have step (j i : J) (x : J → ZMod n) : δ j (x + Pi.single i 1) = δ j x := by
    have swap (y : J → ZMod n) : δ j (y + Pi.single i 1) - δ j y = δ i (y + Pi.single j 1) - δ i y := by
      simp only [hδ]
      rw [add_right_comm y]
      abel
    have a := swap x
    have b := swap (x + Pi.single i 1)
    have c : δ i (x + Pi.single i 1 + Pi.single j 1) = δ i (x + Pi.single j 1) := by
      rw [add_right_comm, same]
    rw [c, same i x, ← a] at b
    rcases d01 j x with h | h <;> rcases d01 j (x + Pi.single i 1) with k | k
    · rw [h, k]
    · rw [h, k] at b
      rcases d01 j (x + Pi.single i 1 + Pi.single i 1) with m | m <;> rw [m] at b
      · exact absurd (by linear_combination -b) ne2
      · exact absurd (by linear_combination -b) ne1
    · rw [h, k] at b
      rcases d01 j (x + Pi.single i 1 + Pi.single i 1) with m | m <;> rw [m] at b
      · exact absurd (by linear_combination b) ne1
      · exact absurd (by linear_combination b) ne2
    · rw [h, k]
  set w : J → ZMod n := fun j => δ j 0 with hw
  have const (j : J) (x : J → ZMod n) : δ j x = w j := const_of_steps (δ j) (fun i x => step j i x) x
  have affine (x : J → ZMod n) : f x = f 0 + ∑ j, w j * x j := by
    have lin (y : J → ZMod n) (i : J) :
        ∑ j, w j * (y + Pi.single i 1 : J → ZMod n) j = (∑ j, w j * y j) + w i := by
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
      rw [sum_eq_single i (f := fun j => w j * (Pi.single i 1 : J → ZMod n) j)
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
    rw [affine (fun j => (0 : J → ZMod n) j + 1),
      sum_eq_zero fun j _ => by rw [z j, zero_mul], add_zero, left_eq_add] at h
    exact ne1 h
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
    have v : f (0 + (Pi.single i 1 + Pi.single j 1)) - f 0 = 1 + 1 := by
      have a : f (Pi.single i 1) - f 0 = w i := by
        have := const i 0
        simpa only [hδ, zero_add] using this
      have b : f (Pi.single i 1 + Pi.single j 1) - f (Pi.single i 1) = w j := const j _
      rw [zero_add]
      rw [wi] at a
      rw [wj] at b
      linear_combination a + b
    rw [v] at h
    rcases h with h | h
    · exact ne2 h
    · exact ne1 (by linear_combination h)
  rw [affine x, sum_eq_single i (fun m _ hm => by rw [only m hm, zero_mul]) (by simp), wi, one_mul]

omit [∀ l, AddAction (ZMod n) (Y l)] in
/-- Two regular orbits recover the terms for every `n ≥ 3`. -/
theorem recovers_regular (hn : 2 < n) (orbit : ∀ k (x y : Q k), ∃ g : ZMod n, g +ᵥ x = y)
    [∀ k, Nonempty (Q k)] : Recovers (ZMod n) (Fam (ZMod n) Q (fun _ : Unit => W n)) := by
  classical
  have : Fact (1 < n) := ⟨by omega⟩
  intro J _
  have := Fintype.ofFinite J
  refine ⟨fun z z' h => term_inj z z' h, fun F hF => ?_⟩
  let A : Unit ⊕ (K ⊕ Unit) := .inl ()
  let V : Unit ⊕ (K ⊕ Unit) := .inr (.inr ())
  let f : (J → ZMod n) → ZMod n := F A
  let g : (J → Bool × ZMod n) → Bool × ZMod n := F V
  have shift (x : J → ZMod n) (c : ZMod n) : f (fun j => x j + c) = f x + c :=
    (hF A A (fun y : ZMod n => y + c) (fun u y => add_assoc u (y : ZMod n) c) x).symm
  have read (q : Bool → ZMod n) (t : J → Bool × ZMod n) :
      (g t).2 + q (g t).1 = f (fun j => (t j).2 + q (t j).1) :=
    hF V A (fun y : Bool × ZMod n => y.2 + q y.1)
      (fun u y => add_assoc u (Prod.snd (α := Bool) (β := ZMod n) y) _) t
  let ind : Bool → ZMod n := fun c => if c then 1 else 0
  have h0 (t : J → Bool × ZMod n) : (g t).2 = f (fun j => (t j).2) := by
    simpa only [add_zero] using read (fun _ => 0) t
  have h1 (t : J → Bool × ZMod n) : (g t).2 + ind (g t).1 = f (fun j => (t j).2 + ind (t j).1) :=
    read ind t
  have bit (x : J → ZMod n) (c : J → Bool) :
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
  obtain ⟨i, hi⟩ := cube hn f shift bit
  set d : ZMod n := f 0 with hd
  have onV (t : J → Bool × ZMod n) : g t = ((t i).1, d + (t i).2) := by
    have a : (g t).2 = d + (t i).2 := by rw [h0, hi]
    have b : ind (g t).1 = ind (t i).1 := by
      have h := h1 t
      rw [a, hi] at h
      linear_combination h
    refine Prod.ext ?_ a
    revert b
    change ind (g t).1 = ind (t i).1 → (g t).1 = (t i).1
    generalize (g t).1 = s
    generalize (t i).1 = s'
    cases s <;> cases s' <;> simp [ind]
  refine ⟨(i, d), ?_⟩
  funext o t
  rcases o with u | k | u
  · exact (hi t).symm
  · exact (on_orbits orbit (fun k h _ e t => hF A (.inr (.inl k)) h e t) hi k t).symm
  · exact (onV t).symm

/-! ### The minimum and the classification -/

/-- A number greater than two that is not a prime power is a product of two coprime factors. -/
theorem exists_coprime (hn : 2 < n) (npp : ¬ IsPrimePow n) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a.Coprime b ∧ a * b = n := by
  have n0 : n ≠ 0 := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have k0 : 0 < n.factorization n.minFac := hp.factorization_pos_of_dvd n0 (Nat.minFac_dvd n)
  have prod := Nat.ordProj_mul_ordCompl_eq_self n n.minFac
  refine ⟨_, _, Nat.one_lt_pow k0.ne' hp.one_lt, ?_, (Nat.coprime_ordCompl hp n0).pow_left _, prod⟩
  have c0 := Nat.ordCompl_pos n.minFac n0
  have c1 : n / n.minFac ^ n.factorization n.minFac ≠ 1 := by
    intro e
    rw [e, mul_one] at prod
    exact npp ((isPrimePow_nat_iff n).mpr ⟨_, _, hp, k0, prod⟩)
  omega

omit [∀ l, AddAction (ZMod n) (Y l)] in
/-- When `n` is not a prime power, an object with fewer than `2 * n` points recovers the terms. -/
theorem exists_smaller (hn : 2 < n) (npp : ¬ IsPrimePow n)
    (orbit : ∀ k (x y : Q k), ∃ g : ZMod n, g +ᵥ x = y) [∀ k, Nonempty (Q k)] :
    ∃ (Z : Type) (_ : Fintype Z) (_ : AddAction (ZMod n) Z), Fintype.card Z < 2 * n ∧
      Recovers (ZMod n) (Fam (ZMod n) Q (fun _ : Unit => Z)) := by
  obtain ⟨a, b, ha, hb, co, rfl⟩ := exists_coprime hn npp
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  exact ⟨Mix a b, inferInstance, inferInstance, by rw [card_mix]; exact mix_lt ha hb co,
    recovers_coprime ha hb co orbit⟩

omit [∀ l, AddAction (ZMod n) (Y l)] in
/-- For `n ≥ 3`, the `2 * n` points of two regular orbits are the least size of an added object that recovers
    the terms if and only if `n` is a prime power. -/
theorem least_iff (hn : 2 < n) (orbit : ∀ k (x y : Q k), ∃ g : ZMod n, g +ᵥ x = y) [∀ k, Nonempty (Q k)] :
    IsLeast {m | ∃ (Z : Type) (_ : Fintype Z) (_ : AddAction (ZMod n) Z), Fintype.card Z = m ∧
      Recovers (ZMod n) (Fam (ZMod n) Q (fun _ : Unit => Z))} (2 * n) ↔ IsPrimePow n := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro least
    by_contra npp
    obtain ⟨Z, fZ, aZ, lt, rec⟩ := exists_smaller hn npp orbit
    exact absurd (least.2 ⟨Z, fZ, aZ, rfl, rec⟩) (not_le.mpr lt)
  · intro pp
    refine ⟨⟨W n, inferInstance, inferInstance, card_W, recovers_regular hn orbit⟩, ?_⟩
    rintro m ⟨Z, _, _, rfl, rec⟩
    obtain ⟨_, h⟩ := exists_large (Y := fun _ : Unit => Z) pp hn orbit rec
    exact h

omit [∀ l, AddAction (ZMod n) (Y l)] in
/-- For a prime power, one added object of `2 * n` points recovers the terms exactly when it is two regular
    orbits. -/
theorem classification (pp : IsPrimePow n) (hn : 2 < n)
    (orbit : ∀ k (x y : Q k), ∃ g : ZMod n, g +ᵥ x = y) [∀ k, Nonempty (Q k)]
    {Z : Type} [Fintype Z] [AddAction (ZMod n) Z] (card : Fintype.card Z = 2 * n) :
    Recovers (ZMod n) (Fam (ZMod n) Q (fun _ : Unit => Z)) ↔
      ∃ e : W n ≃ Z, ∀ (g : ZMod n) x, e (g +ᵥ x) = g +ᵥ e x := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro rec
    obtain ⟨_, x, inj⟩ := exists_two (Y := fun _ : Unit => Z) pp hn orbit rec
    have bij := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj, by rw [Fintype.card_prod, Fintype.card_bool, ZMod.card, card]⟩
    exact ⟨Equiv.ofBijective _ bij, fun g z => add_vadd g _ _⟩
  · rintro ⟨e, he⟩
    let f : ∀ o, Fam (ZMod n) Q (fun _ : Unit => W n) o ≃ Fam (ZMod n) Q (fun _ : Unit => Z) o
      | .inl _ => Equiv.refl _
      | .inr (.inl _) => Equiv.refl _
      | .inr (.inr _) => e
    refine UnarioPrimo.Recovers.congr f ?_ (recovers_regular hn orbit)
    rintro (u | k | u) g x
    · rfl
    · rfl
    · exact he g x

end CopiasPotenciaPrima

#print axioms CopiasPotenciaPrima.cube
#print axioms CopiasPotenciaPrima.recovers_regular
#print axioms CopiasPotenciaPrima.exists_large
#print axioms CopiasPotenciaPrima.least_iff
#print axioms CopiasPotenciaPrima.classification
