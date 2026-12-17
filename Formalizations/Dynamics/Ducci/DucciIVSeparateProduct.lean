/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIVSeparate
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod

/-!
# Ducci IV: the product of local functions by the Chinese remainder theorem

The combinatorial half of the separation lemma: the product, over pairwise coprime moduli, of
functions on the local factors `ZMod m_i`, seen as a function on `ZMod (∏ m_i)`. For two coprime
moduli the sum over a fibre of the reduction to `e * E` (`e ∣ m`, `E ∣ n`) factors as the product
of the fibre sums (`prod_fibre`, through `ZMod.chineseRemainder`). By induction on a list of
components (`Comp`: modulus, target divisor, function, parity sign) this gives: if one component
has zero fibre sums towards its divisor, so has the product towards the product of the divisors
(`gprod_fibre`); the product has parity the product of the parities (`gprod_neg`); its values at
`1` and at `2` are the products of the local values (`gprod_one`, `gprod_two`), and it vanishes
at `2` when one factor does (`gprod_two_zero`). The sign bookkeeping of the lemma (the sign `-`
on the two smallest primes, `+` on the others, `+` for a single prime power) is `eps_two_minus`,
`gprod_even` and `gprod_even_single`. `g^-` vanishes at `2` when `2 ∉ {±1, ±w}` (`gm_two`). The
function `g15` of `DucciIVSeparate` is the product of its two local factors (`g15_eq_gprod`), and
the product of the local `g^-` at `3` and `5` has total sum zero (`gprod15_total_zero`).
Not formalized here: the verification, for every prime power `P = p^a`, that `g^±` has zero fibre
sums towards `P/p` (`DucciIVSeparate` has the `w ≡ 1` form and the case `a = 1`, but not the
choice `w = 1 + P/p`, `w = 3`, `w = 2` for all `p`), the lifting to `U_N` with the reflection
`x ↦ -x`, the operators `σ_p` and the functions `f_c`, and the extension by the logarithm
formula and Fourier inversion (the function `λ_d` itself).

## Main results

* `DucciIVSeparate.prod_fibre`: the fibre sum of a product of two functions factors
* `DucciIVSeparate.gprod_fibre`: zero fibre sums of one component give zero fibre sums of the product
* `DucciIVSeparate.gprod_neg`: the parity of the product
* `DucciIVSeparate.gprod_one`: the value at `1`
* `DucciIVSeparate.gprod_two`: the value at `2`
* `DucciIVSeparate.gprod_even`: the sign `-` on the two smallest primes gives an even product
* `DucciIVSeparate.gm_two`: `g^-` vanishes at `2` when `2 ∉ {±1, ±w}`
* `DucciIVSeparate.g15_eq_gprod`: the function `g15` is the product of its two local factors

## References

* C. Marín, *The shifts that survive. From closure at the divisors to Ducci's problem at full length*, preprint (2026), no DOI yet; Lemma the separation lemma (the initial function `g`: product by the Chinese remainder theorem and choice of signs).
-/

@[expose] public section

namespace DucciIVSeparate

/-- Reduction `ZMod (m * n) → ZMod m`. -/
abbrev redL {m n : ℕ} (x : ZMod (m * n)) : ZMod m := ZMod.castHom (dvd_mul_right m n) (ZMod m) x

/-- Reduction `ZMod (m * n) → ZMod n`. -/
abbrev redR {m n : ℕ} (x : ZMod (m * n)) : ZMod n := ZMod.castHom (dvd_mul_left n m) (ZMod n) x

/-- The product of a function on `ZMod m` and one on `ZMod n`, on `ZMod (m * n)`. -/
def pmul {m n : ℕ} (f : ZMod m → ℤ) (g : ZMod n → ℤ) (x : ZMod (m * n)) : ℤ :=
  f (redL x) * g (redR x)

theorem crt_apply {m n : ℕ} (h : m.Coprime n) (x : ZMod (m * n)) :
    ZMod.chineseRemainder h x = (redL x, redR x) := by
  ext
  · simp [ZMod.chineseRemainder, ZMod.castHom_apply]
  · simp [ZMod.chineseRemainder, ZMod.castHom_apply]

/-- Two elements of `ZMod (m * n)` with `m`, `n` coprime are equal iff their reductions are. -/
theorem eq_iff_red {m n : ℕ} (h : m.Coprime n) (x y : ZMod (m * n)) :
    x = y ↔ redL x = redL y ∧ redR x = redR y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    apply (ZMod.chineseRemainder h).injective
    rw [crt_apply, crt_apply, h1, h2]

/-- The fibre sum of a product of two functions factors through the Chinese remainder theorem:
the fibre over `y ∈ ZMod (e * E)` of the reduction `ZMod (m * n) → ZMod (e * E)`. -/
theorem prod_fibre {m n e E : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (he : e ∣ m)
    (hE : E ∣ n) (f : ZMod m → ℤ) (g : ZMod n → ℤ) (y : ZMod (e * E)) :
    fibre (mul_dvd_mul he hE) (pmul f g) y = fibre he f (redL y) * fibre hE g (redR y) := by
  have hcop : e.Coprime E := (h.coprime_dvd_left he).coprime_dvd_right hE
  have key : ∀ x : ZMod (m * n),
      ZMod.castHom (mul_dvd_mul he hE) (ZMod (e * E)) x = y ↔
        ZMod.castHom he (ZMod e) (redL x) = redL y ∧
          ZMod.castHom hE (ZMod E) (redR x) = redR y := by
    intro x
    rw [eq_iff_red hcop]
    have e1 : redL (ZMod.castHom (mul_dvd_mul he hE) (ZMod (e * E)) x) =
        ZMod.castHom he (ZMod e) (redL x) := by
      have a := RingHom.congr_fun
        (ZMod.castHom_comp (dvd_mul_right e E) (mul_dvd_mul he hE)) x
      have b := RingHom.congr_fun (ZMod.castHom_comp he (dvd_mul_right m n)) x
      simp only [RingHom.comp_apply] at a b
      exact a.trans b.symm
    have e2 : redR (ZMod.castHom (mul_dvd_mul he hE) (ZMod (e * E)) x) =
        ZMod.castHom hE (ZMod E) (redR x) := by
      have a := RingHom.congr_fun
        (ZMod.castHom_comp (dvd_mul_left E e) (mul_dvd_mul he hE)) x
      have b := RingHom.congr_fun (ZMod.castHom_comp hE (dvd_mul_left n m)) x
      simp only [RingHom.comp_apply] at a b
      exact a.trans b.symm
    rw [e1, e2]
  unfold fibre
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  rw [← (ZMod.chineseRemainder h).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : (ZMod.chineseRemainder h).toEquiv x = (redL x, redR x) := crt_apply h x
  rw [hx]
  simp only [pmul, key]
  by_cases h1 : ZMod.castHom he (ZMod e) (redL x) = redL y <;>
    by_cases h2 : ZMod.castHom hE (ZMod E) (redR x) = redR y <;> simp only [h1, h2, ite_true, ite_false, and_self, and_false, false_and, mul_zero,
      zero_mul]

/-- A local component: a function `f` on `ZMod m`, a divisor `e ∣ m` (the target of the fibre
sums) and a parity sign `eps` (`f (-x) = eps * f x`). -/
structure Comp where
  /-- the local modulus -/
  m : ℕ
  /-- the modulus is positive -/
  hm : 0 < m
  /-- the target divisor of the fibre sums -/
  e : ℕ
  /-- `e` divides `m` -/
  he : e ∣ m
  /-- the local function -/
  f : ZMod m → ℤ
  /-- the parity sign -/
  eps : ℤ
  /-- the parity law -/
  hf : ∀ x, f (-x) = eps * f x

instance (c : Comp) : NeZero c.m := ⟨c.hm.ne'⟩

/-- The modulus of the product of a list of components. -/
def Mod : List Comp → ℕ
  | [] => 1
  | c :: l => c.m * Mod l

/-- The target divisor of the product of a list of components. -/
def Div : List Comp → ℕ
  | [] => 1
  | c :: l => c.e * Div l

theorem Div_dvd_Mod : ∀ l : List Comp, Div l ∣ Mod l
  | [] => dvd_rfl
  | c :: l => mul_dvd_mul c.he (Div_dvd_Mod l)

/-- The product of the local functions of a list of pairwise coprime components, on
`ZMod (∏ m_i)`. -/
def gprod : (l : List Comp) → ZMod (Mod l) → ℤ
  | [] => fun _ => 1
  | c :: l => pmul c.f (gprod l)

theorem Mod_pos : ∀ l : List Comp, 0 < Mod l
  | [] => Nat.one_pos
  | c :: l => Nat.mul_pos c.hm (Mod_pos l)

instance (l : List Comp) : NeZero (Mod l) := ⟨(Mod_pos l).ne'⟩

theorem coprime_Mod (a : Comp) : ∀ l : List Comp, (∀ c ∈ l, a.m.Coprime c.m) →
    a.m.Coprime (Mod l)
  | [], _ => Nat.coprime_one_right _
  | c :: l, h =>
    Nat.Coprime.mul_right (h c (by simp)) (coprime_Mod a l fun c' hc' => h c' (by simp [hc']))

/-- If one component has zero fibre sums towards its divisor, the product has zero fibre sums
towards the product of the divisors. -/
theorem gprod_fibre : ∀ (l : List Comp),
    l.Pairwise (fun a b => a.m.Coprime b.m) →
    (∃ c ∈ l, ∀ y, fibre c.he c.f y = 0) →
    ∀ y, fibre (Div_dvd_Mod l) (gprod l) y = 0
  | [], _, ⟨c, hc, _⟩, _ => by simp at hc
  | c :: l, hpw, ⟨c', hc', hz⟩, y => by
    have hcop : c.m.Coprime (Mod l) := coprime_Mod c l (List.pairwise_cons.mp hpw).1
    have key := prod_fibre hcop c.he (Div_dvd_Mod l) c.f (gprod l) y
    refine key.trans ?_
    rcases List.mem_cons.mp hc' with rfl | hl
    · rw [hz, zero_mul]
    · have ih := gprod_fibre l (List.pairwise_cons.mp hpw).2 ⟨c', hl, hz⟩ (redR y)
      rw [ih, mul_zero]

theorem pmul_neg {m n : ℕ} (f : ZMod m → ℤ) (g : ZMod n → ℤ) (a b : ℤ)
    (hf : ∀ x, f (-x) = a * f x) (hg : ∀ x, g (-x) = b * g x) (x : ZMod (m * n)) :
    pmul f g (-x) = a * b * pmul f g x := by
  simp only [pmul, map_neg, hf, hg]
  ring

theorem pmul_one {m n : ℕ} (f : ZMod m → ℤ) (g : ZMod n → ℤ) :
    pmul f g 1 = f 1 * g 1 := by
  simp only [pmul, map_one]

theorem pmul_two {m n : ℕ} (f : ZMod m → ℤ) (g : ZMod n → ℤ) :
    pmul f g 2 = f 2 * g 2 := by
  simp only [pmul, map_ofNat]

/-- The parity of the product is the product of the parities. -/
theorem gprod_neg : ∀ (l : List Comp) (x : ZMod (Mod l)),
    gprod l (-x) = (l.map Comp.eps).prod * gprod l x
  | [], x => by simp [gprod]
  | c :: l, x => by
    have h := pmul_neg c.f (gprod l) c.eps _ c.hf (gprod_neg l) x
    rw [List.map_cons, List.prod_cons]
    exact h

/-- The value at `1` is the product of the local values. -/
theorem gprod_one : ∀ l : List Comp, gprod l 1 = (l.map fun c => c.f 1).prod
  | [] => by simp [gprod]
  | c :: l => by
    have h := pmul_one c.f (gprod l)
    rw [gprod_one l] at h
    rw [List.map_cons, List.prod_cons]
    exact h

/-- The value at `2` is the product of the local values. -/
theorem gprod_two : ∀ l : List Comp, gprod l 2 = (l.map fun c => c.f 2).prod
  | [] => by simp [gprod]
  | c :: l => by
    have h := pmul_two c.f (gprod l)
    rw [gprod_two l] at h
    rw [List.map_cons, List.prod_cons]
    exact h

/-- The product vanishes at `2` as soon as one local factor does. -/
theorem gprod_two_zero (l : List Comp) (h : ∃ c ∈ l, c.f 2 = 0) : gprod l 2 = 0 := by
  rw [gprod_two]
  obtain ⟨c, hc, h0⟩ := h
  exact List.prod_eq_zero (List.mem_map.mpr ⟨c, hc, h0⟩)

/-- The sign bookkeeping of the lemma: the sign `-` on the two smallest primes and `+` on the
others gives an even product. -/
theorem eps_two_minus (c1 c2 : Comp) (l : List Comp) (h1 : c1.eps = -1) (h2 : c2.eps = -1)
    (hl : ∀ c ∈ l, c.eps = 1) : ((c1 :: c2 :: l).map Comp.eps).prod = 1 := by
  have : (l.map Comp.eps).prod = 1 := by
    apply List.prod_eq_one
    intro z hz
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
    exact hl c hc
  simp [h1, h2, this]

/-- The product of components with those signs is even. -/
theorem gprod_even (c1 c2 : Comp) (l : List Comp) (h1 : c1.eps = -1) (h2 : c2.eps = -1)
    (hl : ∀ c ∈ l, c.eps = 1) (x : ZMod (Mod (c1 :: c2 :: l))) :
    gprod (c1 :: c2 :: l) (-x) = gprod (c1 :: c2 :: l) x := by
  rw [gprod_neg, eps_two_minus c1 c2 l h1 h2 hl, one_mul]

/-- With a single prime power the sign is `+` and the product is even. -/
theorem gprod_even_single (c : Comp) (h : c.eps = 1) (x : ZMod (Mod [c])) :
    gprod [c] (-x) = gprod [c] x := by
  rw [gprod_neg]; simp [h]

/-- The local component `g^+` on `ZMod n`, with target divisor `e`. -/
def compGp (n e : ℕ) [NeZero n] (he : e ∣ n) (w : ZMod n) : Comp where
  m := n
  hm := Nat.pos_of_ne_zero (NeZero.ne n)
  e := e
  he := he
  f := gp n w
  eps := 1
  hf := fun x => by rw [gp_neg, one_mul]

/-- The local component `g^-` on `ZMod n`, with target divisor `e`. -/
def compGm (n e : ℕ) [NeZero n] (he : e ∣ n) (hasW : Bool) (w : ZMod n) : Comp where
  m := n
  hm := Nat.pos_of_ne_zero (NeZero.ne n)
  e := e
  he := he
  f := gm n hasW w
  eps := -1
  hf := fun x => by rw [gm_neg, neg_one_mul]

/-- `g^-` vanishes at `2` when `2` is none of `±1`, `±w`; so does the second odd component of
the lemma (its prime is at least five). -/
theorem gm_two {n : ℕ} (hasW : Bool) (w : ZMod n) (h1 : (2 : ZMod n) ≠ 1)
    (h2 : (2 : ZMod n) ≠ -1) (hw : hasW = true → (2 : ZMod n) ≠ w ∧ (2 : ZMod n) ≠ -w) :
    gm n hasW w 2 = 0 := by
  cases hasW
  · simp [gm, delta, h1, h2]
  · obtain ⟨a, b⟩ := hw rfl
    simp [gm, delta, h1, h2, a, b]

/-- The product of `δ₁ - δ₋₁` on `ZMod 3` and on `ZMod 5` is the function `g15`. -/
theorem g15_eq_gprod (x : ZMod 15) :
    g15 x = gprod [compGm 3 1 (one_dvd 3) false 1, compGm 5 1 (one_dvd 5) false 1] x := by
  have h5 : redL (m := 5) (n := 1) (redR (m := 3) (n := 5 * 1) x) =
      ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5) x := by
    have a := RingHom.congr_fun (ZMod.castHom_comp (dvd_mul_right 5 1) (dvd_mul_left (5 * 1) 3)) x
    simp only [RingHom.comp_apply] at a
    exact a
  simp only [g15, gprod, pmul, compGm, gm, mul_one, Bool.false_eq_true, ite_false, sub_zero]
  exact congrArg (fun z => (delta (1 : ZMod 3) (ZMod.castHom (by norm_num : 3 ∣ 15) (ZMod 3) x) -
      delta (-1 : ZMod 3) (ZMod.castHom (by norm_num : 3 ∣ 15) (ZMod 3) x)) *
      (delta (1 : ZMod 5) z - delta (-1 : ZMod 5) z)) h5.symm

/-- Through the product: the sum of the product of the local `g^-` at `3` and `5` over all of
`ZMod 15` vanishes, since the local factor at `3` has zero sum over all of `ZMod 3`
(`gm_fibre_one`). -/
theorem gprod15_total_zero (y : ZMod 1) :
    fibre (Div_dvd_Mod [compGm 3 1 (one_dvd 3) false 1, compGm 5 1 (one_dvd 5) false 1])
      (gprod [compGm 3 1 (one_dvd 3) false 1, compGm 5 1 (one_dvd 5) false 1]) y = 0 := by
  have hp : ([compGm 3 1 (one_dvd 3) false 1, compGm 5 1 (one_dvd 5) false 1] : List Comp).Pairwise
      (fun a b => a.m.Coprime b.m) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq, compGm,
      List.Pairwise.nil, and_true, forall_const]
    exact ⟨by decide, fun _ h => h.elim⟩
  have hz : ∃ c ∈ ([compGm 3 1 (one_dvd 3) false 1, compGm 5 1 (one_dvd 5) false 1] : List Comp),
      ∀ y, fibre c.he c.f y = 0 :=
    ⟨compGm 3 1 (one_dvd 3) false 1, by simp, fun y' => gm_fibre_one (one_dvd 3) false 1 y'⟩
  exact gprod_fibre _ hp hz y

end DucciIVSeparate
