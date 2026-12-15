/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Ducci IV: the initial function g of the separation lemma, local pieces and level fifteen

The local functions `g^+ = δ₁ + δ₋₁ - δ_w - δ₋w` and `g^- = δ₁ - δ₋₁ - 1_{a>1}(δ_w - δ₋w)` of the
lemma on the separation of a conductor, on any modulus `n`: parity, vanishing of the sums on the
fibres of a reduction `ZMod n → ZMod m` when `w ≡ 1` (case `a > 1`) and unconditionally when the
target is trivial (case `a = 1`), and the values of `g^+` at `1` and at `2`. For `d = 15` the
product of `δ₁ - δ₋₁` on `U₃` and `U₅` has the eight values of the table, sums to zero on the fibres
towards `3` and towards `5`, is even, and has `g(1) = 1`, `g(2) = 0`, all by kernel evaluation. The
verification of the hypotheses for every prime power, the product over the primes of a general `d`
by the Chinese remainder theorem and the extension by the logarithm formula are not formalized here.

## Main results

* `DucciIVSeparate.gp_neg`: `g^+` is even
* `DucciIVSeparate.gm_neg`: `g^-` is odd
* `DucciIVSeparate.gp_fibre`: fibre sums of `g^+` vanish when `w ≡ 1`
* `DucciIVSeparate.gm_fibre`: fibre sums of `g^-` vanish when `w ≡ 1`
* `DucciIVSeparate.gp_fibre_one`: fibre sums of `g^+` vanish for trivial target
* `DucciIVSeparate.gm_fibre_one`: fibre sums of `g^-` vanish for trivial target
* `DucciIVSeparate.g15_table`: the table of values of `g` at the eight units modulo fifteen
* `DucciIVSeparate.g15_fibre_three`: the sums on the fibres towards `3` vanish
* `DucciIVSeparate.g15_fibre_five`: the sums on the fibres towards `5` vanish
* `DucciIVSeparate.g15_even`: `g` is even modulo fifteen
* `DucciIVSeparate.g15_one_two`: `g(1) = 1` and `g(2) = 0` modulo fifteen

## References

* C. Marín, *The shifts that survive. From closure at the divisors to Ducci's problem at full length*, preprint (2026), no DOI yet; Lemma the separation lemma (the initial function `g`, part (g)) and Table the table at fifteen.
-/

@[expose] public section

namespace DucciIVSeparate

/-- The unit mass at `v`. -/
def delta {n : ℕ} (v x : ZMod n) : ℤ := if x = v then 1 else 0

/-- `g^+ = δ₁ + δ₋₁ - δ_w - δ₋w`. -/
def gp (n : ℕ) (w : ZMod n) (x : ZMod n) : ℤ :=
  delta 1 x + delta (-1) x - delta w x - delta (-w) x

/-- `g^- = δ₁ - δ₋₁ - 1_{a>1}(δ_w - δ₋w)`, with the `w`-term switched by `hasW`. -/
def gm (n : ℕ) (hasW : Bool) (w : ZMod n) (x : ZMod n) : ℤ :=
  delta 1 x - delta (-1) x - (if hasW then delta w x - delta (-w) x else 0)

/-- The sum of `f` over the fibre of the reduction `ZMod n → ZMod m` over `y`. -/
def fibre {m n : ℕ} [NeZero n] (h : m ∣ n) (f : ZMod n → ℤ) (y : ZMod m) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod n => ZMod.castHom h (ZMod m) x = y), f x

theorem fibre_delta {m n : ℕ} [NeZero n] (h : m ∣ n) (v : ZMod n) (y : ZMod m) :
    fibre h (delta v) y = if ZMod.castHom h (ZMod m) v = y then 1 else 0 := by
  unfold fibre delta
  rw [Finset.sum_filter, Finset.sum_eq_single v]
  · by_cases hc : ZMod.castHom h (ZMod m) v = y
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
  · intro b _ hb
    simp [hb]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

theorem delta_neg {n : ℕ} (v x : ZMod n) : delta v (-x) = delta (-v) x := by
  unfold delta
  simp only [neg_eq_iff_eq_neg]

theorem gp_neg (n : ℕ) (w x : ZMod n) : gp n w (-x) = gp n w x := by
  simp only [gp, delta_neg, neg_neg]; ring

theorem gm_neg (n : ℕ) (hasW : Bool) (w x : ZMod n) : gm n hasW w (-x) = - gm n hasW w x := by
  unfold gm
  simp only [delta_neg, neg_neg]
  split_ifs <;> ring

theorem fibre_gp {m n : ℕ} [NeZero n] (h : m ∣ n) (w : ZMod n) (y : ZMod m) :
    fibre h (gp n w) y = fibre h (delta 1) y + fibre h (delta (-1)) y - fibre h (delta w) y -
      fibre h (delta (-w)) y := by
  unfold fibre gp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem fibre_gm {m n : ℕ} [NeZero n] (h : m ∣ n) (hasW : Bool) (w : ZMod n) (y : ZMod m) :
    fibre h (gm n hasW w) y = fibre h (delta 1) y - fibre h (delta (-1)) y -
      (if hasW then fibre h (delta w) y - fibre h (delta (-w)) y else 0) := by
  unfold fibre gm
  cases hasW
  · simp only [Finset.sum_sub_distrib, Bool.false_eq_true, ite_false, sub_zero]
  · simp only [Finset.sum_sub_distrib, ite_true]

/-- `a > 1`: when `w ≡ 1` modulo the target, the sum of `g^+` over each fibre vanishes. -/
theorem gp_fibre {m n : ℕ} [NeZero n] (h : m ∣ n) (w : ZMod n)
    (hw : ZMod.castHom h (ZMod m) w = 1) (y : ZMod m) : fibre h (gp n w) y = 0 := by
  rw [fibre_gp, fibre_delta, fibre_delta, fibre_delta, fibre_delta]
  simp only [map_one, map_neg, hw]
  ring

/-- `a > 1`: the same for `g^-`. -/
theorem gm_fibre {m n : ℕ} [NeZero n] (h : m ∣ n) (w : ZMod n)
    (hw : ZMod.castHom h (ZMod m) w = 1) (y : ZMod m) : fibre h (gm n true w) y = 0 := by
  rw [fibre_gm, fibre_delta, fibre_delta, fibre_delta, fibre_delta]
  simp only [map_one, map_neg, hw, ite_true]
  ring

/-- `a = 1`: the target is trivial and the sum over all of `ZMod p` vanishes. -/
theorem gp_fibre_one {m n : ℕ} [NeZero n] (h : m ∣ n) [Subsingleton (ZMod m)] (w : ZMod n)
    (y : ZMod m) : fibre h (gp n w) y = 0 := by
  rw [fibre_gp, fibre_delta, fibre_delta, fibre_delta, fibre_delta]
  simp only [Subsingleton.elim _ y, ite_true]
  ring

theorem gm_fibre_one {m n : ℕ} [NeZero n] (h : m ∣ n) [Subsingleton (ZMod m)] (hasW : Bool)
    (w : ZMod n) (y : ZMod m) : fibre h (gm n hasW w) y = 0 := by
  rw [fibre_gm, fibre_delta, fibre_delta, fibre_delta, fibre_delta]
  cases hasW <;> simp only [Subsingleton.elim _ y, ite_true] <;> simp

theorem gp_one {n : ℕ} (w : ZMod n) (h1 : (-1 : ZMod n) ≠ 1) (hw : w ≠ 1) (hw' : -w ≠ 1) :
    gp n w 1 = 1 := by
  simp [gp, delta, h1.symm, hw.symm, hw'.symm]

theorem gm_one {n : ℕ} (hasW : Bool) (w : ZMod n) (h1 : (-1 : ZMod n) ≠ 1) (hw : w ≠ 1)
    (hw' : -w ≠ 1) : gm n hasW w 1 = 1 := by
  cases hasW <;> simp [gm, delta, h1.symm, hw.symm, hw'.symm]

theorem gp_two {n : ℕ} (w : ZMod n) (h1 : (2 : ZMod n) ≠ 1) (h2 : (2 : ZMod n) ≠ -1)
    (hw : (2 : ZMod n) ≠ -w) : gp n w 2 = - (if (2 : ZMod n) = w then 1 else 0) := by
  simp [gp, delta, h1, h2, hw]


theorem castHom_eq_iff {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (x : ZMod n) (y : ZMod m) :
    ZMod.castHom h (ZMod m) x = y ↔ x.val % m = y.val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  constructor
  · intro hx
    have := congrArg ZMod.val hx
    rwa [ZMod.val_natCast] at this
  · intro hx
    rw [← ZMod.natCast_zmod_val y, ← hx, ZMod.natCast_mod]

/-- The fibre sum by residues: `x` lies over `y` when `x.val % m = y.val`. -/
theorem fibre_val {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (f : ZMod n → ℤ) (y : ZMod m) :
    fibre h f y = ∑ x ∈ Finset.univ.filter (fun x : ZMod n => x.val % m = y.val), f x := by
  unfold fibre
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, castHom_eq_iff h]

/-- The product of `δ₁ - δ₋₁` on `U₃` and on `U₅`, as a function on `ZMod 15`. -/
def g15 (x : ZMod 15) : ℤ :=
  (delta (1 : ZMod 3) (ZMod.castHom (by norm_num : 3 ∣ 15) (ZMod 3) x) -
      delta (-1 : ZMod 3) (ZMod.castHom (by norm_num : 3 ∣ 15) (ZMod 3) x)) *
    (delta (1 : ZMod 5) (ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5) x) -
      delta (-1 : ZMod 5) (ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5) x))

/-- The same function by residues of `x.val`. -/
def g15v (x : ZMod 15) : ℤ :=
  ((if x.val % 3 = 1 then 1 else 0) - (if x.val % 3 = 2 then 1 else 0)) *
    ((if x.val % 5 = 1 then 1 else 0) - (if x.val % 5 = 4 then 1 else 0))

theorem g15_eq (x : ZMod 15) : g15 x = g15v x := by
  have h3 : ∀ y : ZMod 3, ∀ v : ZMod 3, delta v (ZMod.castHom (by norm_num : 3 ∣ 15) (ZMod 3) x) =
      if x.val % 3 = v.val then 1 else 0 := by
    intro y v
    unfold delta
    simp only [castHom_eq_iff (by norm_num : 3 ∣ 15)]
  have h5 : ∀ v : ZMod 5, delta v (ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5) x) =
      if x.val % 5 = v.val then 1 else 0 := by
    intro v
    unfold delta
    simp only [castHom_eq_iff (by norm_num : 5 ∣ 15)]
  unfold g15 g15v
  rw [h3 0 1, h3 0 (-1), h5 1, h5 (-1)]
  have e1 : (1 : ZMod 3).val = 1 := by decide
  have e2 : (-1 : ZMod 3).val = 2 := by decide
  have e3 : (1 : ZMod 5).val = 1 := by decide
  have e4 : (-1 : ZMod 5).val = 4 := by decide
  rw [e1, e2, e3, e4]

/-- The table of values of `g` at the eight units modulo fifteen. -/
theorem g15_table :
    [g15 1, g15 2, g15 4, g15 7, g15 8, g15 11, g15 13, g15 14] = [1, 0, -1, 0, 0, -1, 0, 1] := by
  simp only [g15_eq]
  decide +kernel

/-- `g` vanishes off the units modulo fifteen. -/
theorem g15_support : ∀ x : ZMod 15, ¬ Nat.Coprime x.val 15 → g15 x = 0 := by
  simp only [g15_eq]
  decide +kernel

theorem g15_even : ∀ x : ZMod 15, g15 (-x) = g15 x := by
  simp only [g15_eq]
  decide +kernel

/-- The sums on the fibres towards `3`: zero. -/
theorem g15_fibre_three : ∀ y : ZMod 3, fibre (by norm_num : 3 ∣ 15) g15 y = 0 := by
  intro y
  rw [fibre_val]
  simp only [g15_eq]
  revert y
  decide +kernel

/-- The sums on the fibres towards `5`: zero. -/
theorem g15_fibre_five : ∀ y : ZMod 5, fibre (by norm_num : 5 ∣ 15) g15 y = 0 := by
  intro y
  rw [fibre_val]
  simp only [g15_eq]
  revert y
  decide +kernel

theorem g15_one_two : g15 1 = 1 ∧ g15 2 = 0 := by
  simp only [g15_eq]
  decide +kernel

end DucciIVSeparate
