/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.NumberTheory.PrescribedMoments.NewtonWaring
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# The column `n = 3`: three-element subsets of `𝔽_p` with `s₁ = s_k = 0`

For a prime `p > 3` and every `k ≥ 1`, with `C` the number of `3`-subsets `T ⊆ 𝔽_p` with
`∑ t = ∑ t^k = 0`, `χ` the quadratic character and `f_u = Y³ + uY - u`,

`6 C = (p - 1) ([3 ∤ k] (1 + χ(-3)) + 3 [k odd] + 6 #{u ≠ 0 : s_k(u, u) = 0, f_u has 3 roots})`,

where `s_k(a, b) = P3d.psum a b k`. The cases `k = 4, 5, 6` give the closed forms of the paper.

The paper counts roots of the quotient polynomial `Q_k` and writes the first two terms with the brackets
`[e₂ ∣ s_k]` and `[e₃ ∣ s_k]`; here the zeros of `s_k(u, u)` are counted and the brackets are `3 ∤ k` and
`k` odd. `P3d.six_mul_card_five` asks for `p > 5`; the paper states the formula at `p = 5` as well.

## Main results

* `P3d.six_mul_card_columnThree`: the general count.
* `P3d.six_mul_card_four`, `P3d.six_mul_card_five`: `C₄(3,p)` and `C₅(3,p)`.
* `P3d.card_six`: `C₆(3,p)` is `p - 1` or `0` according to the splitting of `2Y³ + 3Y - 3`.

## References

* C. Marín, *Subsets of F_p with two prescribed moments, Part II: every exponent*, Zenodo (2026),
  doi:10.5281/zenodo.22886543, Theorem `thm:columna` (the counting formula), Theorem
  `thm:formulas` (first two formulas) and Proposition `prop:n3k6` (the count only: neither the
  irreducibility nor the Galois group).
-/

@[expose] public section

open Finset

namespace P3d

variable {p : ℕ} [Fact p.Prime]

/-- The roots in `𝔽_p` of `Y³ + aY - b`. -/
def cubicRoots (a b : ZMod p) : Finset (ZMod p) := {y | y ^ 3 + a * y - b = 0}

lemma mem_cubicRoots {a b y : ZMod p} : y ∈ cubicRoots a b ↔ y ^ 3 + a * y - b = 0 := by
  simp [cubicRoots]

/-- Three-element subsets of `𝔽_p` with vanishing first and `k`-th power sums. -/
def columnThree (p : ℕ) [NeZero p] (k : ℕ) : Finset (Finset (ZMod p)) :=
  {T ∈ powersetCard 3 univ | ∑ t ∈ T, t = 0 ∧ ∑ t ∈ T, t ^ k = 0}

/-- Three distinct roots of `Y³ + aY - b` have `e₁ = 0`, `e₂ = a`, `e₃ = b`. -/
lemma vieta_of_roots {a b x y z : ZMod p} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ^ 3 + a * x - b = 0) (hy : y ^ 3 + a * y - b = 0) (hz : z ^ 3 + a * z - b = 0) :
    x + y + z = 0 ∧ x * y + y * z + z * x = a ∧ x * y * z = b := by
  have h1 : x ^ 2 + x * y + y ^ 2 + a = 0 := by
    have : (x - y) * (x ^ 2 + x * y + y ^ 2 + a) = 0 := by linear_combination hx - hy
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hxy)
  have h2 : x ^ 2 + x * z + z ^ 2 + a = 0 := by
    have : (x - z) * (x ^ 2 + x * z + z ^ 2 + a) = 0 := by linear_combination hx - hz
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hxz)
  have hs : x + y + z = 0 := by
    have : (y - z) * (x + y + z) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hyz)
  have hz' : z = -x - y := by linear_combination hs
  refine ⟨hs, ?_, ?_⟩
  · subst hz'; linear_combination -h1
  · subst hz'; linear_combination hx - x * h1

/-- A three-element set of sum zero is the root set of its cubic. -/
lemma cubicRoots_of_sum_zero {x y z : ZMod p} (h : x + y + z = 0) :
    cubicRoots (x * y + y * z + z * x) (x * y * z) = {x, y, z} := by
  have hz : z = -x - y := by linear_combination h
  ext t
  have : t ^ 3 + (x * y + y * z + z * x) * t - x * y * z = (t - x) * (t - y) * (t - z) := by
    subst hz; ring
  rw [mem_cubicRoots, this]
  simp [sub_eq_zero, or_assoc]

/-- A cubic with three roots: the roots have the expected symmetric functions. -/
lemma of_card_cubicRoots {a b : ZMod p} (h : #(cubicRoots a b) = 3) :
    ∑ t ∈ cubicRoots a b, t = 0 ∧ ∀ k, ∑ t ∈ cubicRoots a b, t ^ k = psum a b k := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hT⟩ := card_eq_three.mp h
  have hmem : ∀ t ∈ ({x, y, z} : Finset (ZMod p)), t ^ 3 + a * t - b = 0 :=
    fun t ht => mem_cubicRoots.mp (hT ▸ ht)
  obtain ⟨hs, ha, hb⟩ := vieta_of_roots hxy hxz hyz (hmem x (by simp)) (hmem y (by simp))
    (hmem z (by simp))
  have hsum : ∀ f : ZMod p → ZMod p, ∑ t ∈ ({x, y, z} : Finset (ZMod p)), f t = f x + f y + f z := by
    intro f
    rw [sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton, add_assoc]
  refine ⟨by rw [hT, hsum (fun t => t)]; exact hs, fun k => ?_⟩
  rw [hT, hsum (fun t => t ^ k), sum_pow_eq_psum hs, ha, hb]

/-- The count over sets is a count over the pairs `(e₂, e₃)`. -/
lemma card_columnThree_eq (k : ℕ) :
    #(columnThree p k) =
      #{q : ZMod p × ZMod p | #(cubicRoots q.1 q.2) = 3 ∧ psum q.1 q.2 k = 0} := by
  symm
  refine card_bij (fun q _ => cubicRoots q.1 q.2) ?_ ?_ ?_
  · intro q hq
    obtain ⟨h3, hk⟩ := (mem_filter.mp hq).2
    obtain ⟨h1, hp⟩ := of_card_cubicRoots h3
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, h3⟩, h1, (hp k).trans hk⟩
  · intro q hq r hr h
    obtain ⟨h3, -⟩ := (mem_filter.mp hq).2
    have h3' : #(cubicRoots r.1 r.2) = 3 := h ▸ h3
    obtain ⟨x, y, z, hxy, hxz, hyz, hT⟩ := card_eq_three.mp h3
    have hmem : ∀ s : ZMod p × ZMod p, cubicRoots s.1 s.2 = {x, y, z} →
        x * y + y * z + z * x = s.1 ∧ x * y * z = s.2 := by
      intro s hs
      have hm : ∀ t ∈ ({x, y, z} : Finset (ZMod p)), t ^ 3 + s.1 * t - s.2 = 0 :=
        fun t ht => mem_cubicRoots.mp (hs ▸ ht)
      exact (vieta_of_roots hxy hxz hyz (hm x (by simp)) (hm y (by simp)) (hm z (by simp))).2
    obtain ⟨a1, b1⟩ := hmem q hT
    obtain ⟨a2, b2⟩ := hmem r (h ▸ hT)
    exact Prod.ext (a1.symm.trans a2) (b1.symm.trans b2)
  · intro T hT
    obtain ⟨hc, h1, hk⟩ := mem_filter.mp hT
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp (mem_powersetCard.mp hc).2
    have hsum : ∀ f : ZMod p → ZMod p, ∑ t ∈ ({x, y, z} : Finset (ZMod p)), f t = f x + f y + f z := by
      intro f
      rw [sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton, add_assoc]
    rw [hsum (fun t => t)] at h1
    rw [hsum (fun t => t ^ k), sum_pow_eq_psum h1] at hk
    have hr := cubicRoots_of_sum_zero h1
    refine ⟨(x * y + y * z + z * x, x * y * z), mem_filter.mpr ⟨mem_univ _, ?_, hk⟩, hr⟩
    rw [hr]
    exact (mem_powersetCard.mp hc).2

lemma psum_zero_left (b : ZMod p) (hp3 : 3 < p) (hb : b ≠ 0) (k : ℕ) :
    psum 0 b k = 0 ↔ ¬ 3 ∣ k := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    have : ((3 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    exact_mod_cast this
  have key : ∀ m, psum (0 : ZMod p) b (3 * m) = 3 * b ^ m ∧ psum (0 : ZMod p) b (3 * m + 1) = 0 ∧
      psum (0 : ZMod p) b (3 * m + 2) = 0 := by
    intro m
    induction m with
    | zero => simp [psum]
    | succ m ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      have e0 : psum (0 : ZMod p) b (3 * (m + 1)) = 3 * b ^ (m + 1) := by
        rw [show 3 * (m + 1) = 3 * m + 3 from by ring, psum, h0, pow_succ]; ring
      have e1 : psum (0 : ZMod p) b (3 * (m + 1) + 1) = 0 := by
        rw [show 3 * (m + 1) + 1 = (3 * m + 1) + 3 from by ring, psum, h1]; ring
      have e2 : psum (0 : ZMod p) b (3 * (m + 1) + 2) = 0 := by
        rw [show 3 * (m + 1) + 2 = (3 * m + 2) + 3 from by ring, psum, h2]; ring
      exact ⟨e0, e1, e2⟩
  obtain ⟨h0, h1, h2⟩ := key (k / 3)
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h
  · rw [show k = 3 * (k / 3) by omega, h0]
    simp [h3, hb]
  · rw [show k = 3 * (k / 3) + 1 by omega, h1]
    exact iff_of_true rfl (by omega)
  · rw [show k = 3 * (k / 3) + 2 by omega, h2]
    exact iff_of_true rfl (by omega)

lemma psum_zero_right (a : ZMod p) (hp3 : 3 < p) (ha : a ≠ 0) (k : ℕ) :
    psum a 0 k = 0 ↔ Odd k := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    exact_mod_cast this
  have key : ∀ m, psum a (0 : ZMod p) (2 * m + 1) = 0 ∧
      psum a (0 : ZMod p) (2 * m + 2) = 2 * (-a) ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp [psum]
    | succ m ih =>
      obtain ⟨h1, h2'⟩ := ih
      have e1 : psum a (0 : ZMod p) (2 * (m + 1) + 1) = 0 := by
        rw [show 2 * (m + 1) + 1 = (2 * m) + 3 from by ring, psum, h1]; ring
      have e2 : psum a (0 : ZMod p) (2 * (m + 1) + 2) = 2 * (-a) ^ (m + 1 + 1) := by
        rw [show 2 * (m + 1) + 2 = (2 * m + 1) + 3 from by ring, psum,
          show 2 * m + 1 + 1 = 2 * m + 2 from rfl, h2', pow_succ (-a) (m + 1)]; ring
      exact ⟨e1, e2⟩
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h3 : (3 : ZMod p) ≠ 0 := by
        have : ((3 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
        exact_mod_cast this
      simp [psum, h3]
    · rw [show 2 * m = 2 * (m - 1) + 2 by omega, (key (m - 1)).2]
      simp [h2, ha, parity_simps]
  · simp [(key m).1]

/-- Fibres of `x ↦ x^n` on the nonzero elements, when `x^n = y^n` has `d` solutions in `x`. -/
lemma mul_card_image_pow (n d : ℕ)
    (h : ∀ y : ZMod p, y ≠ 0 → #{x : ZMod p | x ≠ 0 ∧ x ^ n = y ^ n} = d) :
    d * #(({x : ZMod p | x ≠ 0} : Finset (ZMod p)).image (· ^ n)) = p - 1 := by
  have hcard : #({x : ZMod p | x ≠ 0} : Finset (ZMod p)) = p - 1 := by
    rw [filter_ne' univ (0 : ZMod p), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  rw [← hcard, card_eq_sum_card_image (· ^ n) ({x : ZMod p | x ≠ 0} : Finset (ZMod p)),
    sum_congr rfl (g := fun _ => d), sum_const, smul_eq_mul, mul_comm]
  intro b hb
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  rw [filter_filter]
  exact h y (mem_filter.mp hy).2

lemma ne_zero_of_prime_gt {q : ℕ} (hq : 0 < q) (h : q < p) : (q : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => absurd (Nat.le_of_dvd hq hd) (by omega)

/-- The family `e₃ = 0`: `-a` a nonzero square, `(p - 1)/2` values. -/
lemma two_mul_card_e3 (hp3 : 3 < p) :
    2 * #{a : ZMod p | a ≠ 0 ∧ #(cubicRoots a 0) = 3} = p - 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast ne_zero_of_prime_gt (p := p) (q := 2) (by norm_num) (by omega)
  have hroots : ∀ y : ZMod p, y ≠ 0 → cubicRoots (-y ^ 2) 0 = {0, y, -y} := by
    intro y _
    ext t
    have : t ^ 3 + -y ^ 2 * t - 0 = t * (t - y) * (t + y) := by ring
    rw [mem_cubicRoots, this]
    simp [sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]
  have hne : ∀ y : ZMod p, y ≠ 0 → y ≠ -y := by
    intro y hy h
    have : (2 : ZMod p) * y = 0 := by linear_combination h
    exact hy ((mul_eq_zero.mp this).resolve_left h2)
  have hfib : ∀ y : ZMod p, y ≠ 0 → #{x : ZMod p | x ≠ 0 ∧ x ^ 2 = y ^ 2} = 2 := by
    intro y hy
    have : ({x : ZMod p | x ≠ 0 ∧ x ^ 2 = y ^ 2} : Finset (ZMod p)) = {y, -y} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨hy, Or.inl rfl⟩
        · exact ⟨neg_ne_zero.mpr hy, Or.inr rfl⟩
    rw [this, card_pair (hne y hy)]
  have himg : ({a : ZMod p | a ≠ 0 ∧ #(cubicRoots a 0) = 3} : Finset (ZMod p)) =
      ((({x : ZMod p | x ≠ 0} : Finset (ZMod p)).image (· ^ 2)).image Neg.neg) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨ha, h3⟩
      have : ∃ t ∈ cubicRoots a 0, t ≠ 0 := by
        by_contra hc
        push Not at hc
        have : cubicRoots a 0 ⊆ {0} := fun t ht => mem_singleton.mpr (hc t ht)
        have := card_le_card this
        simp [h3] at this
      obtain ⟨t, ht, ht0⟩ := this
      rw [mem_cubicRoots] at ht
      have : t * (t ^ 2 + a) = 0 := by linear_combination ht
      have := (mul_eq_zero.mp this).resolve_left ht0
      exact ⟨t ^ 2, ⟨t, ht0, rfl⟩, by linear_combination -this⟩
    · rintro ⟨b, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨neg_ne_zero.mpr (pow_ne_zero _ hy), ?_⟩
      rw [hroots y hy]
      exact card_eq_three.mpr ⟨0, y, -y, hy.symm, (neg_ne_zero.mpr hy).symm, hne y hy, rfl⟩
  rw [himg, card_image_of_injective _ neg_injective]
  exact mul_card_image_pow 2 2 hfib

/-- The family `e₂ = 0`: `6 #{b} = (p - 1)(1 + χ(-3))`. -/
lemma six_mul_card_e2 (hp3 : 3 < p) :
    6 * (#{b : ZMod p | b ≠ 0 ∧ #(cubicRoots 0 b) = 3} : ℤ) =
      ((p : ℤ) - 1) * (1 + quadraticChar (ZMod p) (-3)) := by
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast ne_zero_of_prime_gt (p := p) (q := 2) (by norm_num) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast ne_zero_of_prime_gt (p := p) (q := 3) (by norm_num) hp3
  have hm3 : (-3 : ZMod p) ≠ 0 := neg_ne_zero.mpr h3
  have hmem : ∀ b x : ZMod p, x ∈ cubicRoots 0 b ↔ x ^ 3 = b := by
    intro b x
    rw [mem_cubicRoots, zero_mul, add_zero, sub_eq_zero]
  have homega : ∀ x y : ZMod p, x ≠ y → y ≠ 0 → x ^ 3 = y ^ 3 → IsSquare (-3 : ZMod p) := by
    intro x y hxy hy h
    have h1 : x ^ 2 + x * y + y ^ 2 = 0 := by
      have : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hxy)
    refine ⟨(2 * x + y) / y, ?_⟩
    field_simp
    linear_combination -4 * h1
  by_cases hs : IsSquare (-3 : ZMod p)
  · rw [(quadraticChar_one_iff_isSquare hm3).mpr hs]
    obtain ⟨s, hs⟩ := hs
    obtain ⟨w, hw⟩ : ∃ w : ZMod p, w ^ 2 + w + 1 = 0 := by
      refine ⟨(s - 1) / 2, ?_⟩
      field_simp
      linear_combination -hs
    have hw1 : w ≠ 1 := by
      intro h
      rw [h] at hw
      exact h3 (by linear_combination hw)
    have hw0 : w ≠ 0 := by
      intro h
      rw [h] at hw
      exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination hw)
    have hw2 : w ^ 2 ≠ 1 := by
      intro h
      have : w = -2 := by linear_combination hw - h
      rw [this] at h
      exact h3 (by linear_combination h)
    have hw12 : w ≠ w ^ 2 := by
      intro h
      have : w * (w - 1) = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).elim hw0 (fun h => hw1 (sub_eq_zero.mp h))
    have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
    have hfib : ∀ y : ZMod p, y ≠ 0 → #{x : ZMod p | x ≠ 0 ∧ x ^ 3 = y ^ 3} = 3 := by
      intro y hy
      have : ({x : ZMod p | x ≠ 0 ∧ x ^ 3 = y ^ 3} : Finset (ZMod p)) =
          {y, w * y, w ^ 2 * y} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, h⟩
          have : (x - y) * (x - w * y) * (x - w ^ 2 * y) = 0 := by
            have e : (x - y) * (x - w * y) * (x - w ^ 2 * y) = x ^ 3 - y ^ 3 := by
              linear_combination (-x ^ 2 * y + w * x * y ^ 2 - (w - 1) * y ^ 3) * hw
            rw [e, h, sub_self]
          rcases mul_eq_zero.mp this with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact Or.inl (sub_eq_zero.mp h)
            · exact Or.inr (Or.inl (sub_eq_zero.mp h))
          · exact Or.inr (Or.inr (sub_eq_zero.mp h))
        · rintro (rfl | rfl | rfl)
          · exact ⟨hy, rfl⟩
          · exact ⟨mul_ne_zero hw0 hy, by rw [mul_pow, hw3, one_mul]⟩
          · exact ⟨mul_ne_zero (pow_ne_zero _ hw0) hy, by
              rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hw3, one_pow, one_mul]⟩
      rw [this]
      refine card_eq_three.mpr ⟨y, w * y, w ^ 2 * y, ?_, ?_, ?_, rfl⟩
      · intro h
        exact hw1 (mul_right_cancel₀ hy (by rw [one_mul]; exact h.symm))
      · intro h
        exact hw2 (mul_right_cancel₀ hy (by rw [one_mul]; exact h.symm))
      · intro h
        exact hw12 (mul_right_cancel₀ hy h)
    have himg : ({b : ZMod p | b ≠ 0 ∧ #(cubicRoots 0 b) = 3} : Finset (ZMod p)) =
        ({x : ZMod p | x ≠ 0} : Finset (ZMod p)).image (· ^ 3) := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨hb, hc⟩
        obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #(cubicRoots 0 b) by omega)
        rw [hmem] at hx
        refine ⟨x, ?_, hx⟩
        rintro rfl
        exact hb (by rw [← hx]; ring)
      · rintro ⟨y, hy, rfl⟩
        refine ⟨pow_ne_zero _ hy, ?_⟩
        have : cubicRoots 0 (y ^ 3) = ({x | x ≠ 0 ∧ x ^ 3 = y ^ 3} : Finset (ZMod p)) := by
          ext x
          rw [hmem, mem_filter]
          simp only [mem_univ, true_and]
          constructor
          · intro h
            refine ⟨?_, h⟩
            rintro rfl
            exact pow_ne_zero 3 hy (by rw [← h]; ring)
          · exact fun h => h.2
        rw [this]
        exact hfib y hy
    have key := mul_card_image_pow (p := p) 3 3 hfib
    rw [← himg] at key
    have : (3 : ℤ) * (#{b : ZMod p | b ≠ 0 ∧ #(cubicRoots 0 b) = 3} : ℤ) = (p : ℤ) - 1 := by
      have h1 : 1 ≤ p := by omega
      rw [← Nat.cast_one, ← Nat.cast_sub h1]
      exact_mod_cast key
    linear_combination 2 * this
  · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs]
    have : ({b : ZMod p | b ≠ 0 ∧ #(cubicRoots 0 b) = 3} : Finset (ZMod p)) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro b - ⟨hb, hc⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < #(cubicRoots 0 b) by omega)
      rw [hmem] at hx hy
      refine hs (homega x y hxy ?_ (hx.trans hy.symm))
      rintro rfl
      exact hb (by rw [← hy]; ring)
    rw [this]
    simp

/-- The values `u ≠ 0` for which `Y³ + uY - u` has three roots and `s_k(u, u) = 0` (the paper uses the
roots of `Q_k` instead). -/
def splitRoots (p : ℕ) [Fact p.Prime] (k : ℕ) : Finset (ZMod p) :=
  {u | u ≠ 0 ∧ psum u u k = 0 ∧ #(cubicRoots u u) = 3}

lemma psum_scale (t a b : ZMod p) (k : ℕ) :
    psum (t ^ 2 * a) (t ^ 3 * b) k = t ^ k * psum a b k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [psum]
    | 1 => simp [psum]
    | 2 => simp only [psum]; ring
    | n + 3 => rw [psum, psum, ih (n + 1) (by omega), ih n (by omega)]; ring

lemma card_cubicRoots_scale {t : ZMod p} (ht : t ≠ 0) (a b : ZMod p) :
    #(cubicRoots (t ^ 2 * a) (t ^ 3 * b)) = #(cubicRoots a b) := by
  have : cubicRoots (t ^ 2 * a) (t ^ 3 * b) = (cubicRoots a b).image (t * ·) := by
    ext y
    simp only [mem_image, mem_cubicRoots]
    constructor
    · intro h
      refine ⟨y / t, ?_, mul_div_cancel₀ _ ht⟩
      have : t ^ 3 * ((y / t) ^ 3 + a * (y / t) - b) = 0 := by
        rw [← h]; field_simp
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ ht)
    · rintro ⟨x, hx, rfl⟩
      linear_combination t ^ 3 * hx
  rw [this, card_image_of_injective _ (mul_right_injective₀ ht)]

/-- The generic family: scalings of the cubics `Y³ + uY - u`. -/
lemma card_generic (k : ℕ) :
    #{q : ZMod p × ZMod p | q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ #(cubicRoots q.1 q.2) = 3 ∧
        psum q.1 q.2 k = 0} = (p - 1) * #(splitRoots p k) := by
  have hcard : #({x : ZMod p | x ≠ 0} : Finset (ZMod p)) = p - 1 := by
    rw [filter_ne' univ (0 : ZMod p), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  rw [← hcard, ← card_product]
  symm
  refine card_bij (fun q _ => (q.1 ^ 2 * q.2, q.1 ^ 3 * q.2)) ?_ ?_ ?_
  · rintro ⟨t, u⟩ h
    obtain ⟨ht, hu⟩ := mem_product.mp h
    have ht0 : t ≠ 0 := (mem_filter.mp ht).2
    obtain ⟨hu0, hs, hc⟩ := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨mem_univ _, mul_ne_zero (pow_ne_zero _ ht0) hu0,
      mul_ne_zero (pow_ne_zero _ ht0) hu0, ?_, ?_⟩
    · rw [card_cubicRoots_scale ht0]; exact hc
    · rw [psum_scale, hs, mul_zero]
  · rintro ⟨t, u⟩ h ⟨t', u'⟩ h' e
    obtain ⟨ht, hu⟩ := mem_product.mp h
    obtain ⟨ht', hu'⟩ := mem_product.mp h'
    have ht0 : t ≠ 0 := (mem_filter.mp ht).2
    have ht0' : t' ≠ 0 := (mem_filter.mp ht').2
    have hu0 : u ≠ 0 := (mem_filter.mp hu).2.1
    have hu0' : u' ≠ 0 := (mem_filter.mp hu').2.1
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have htt : t = t' := by
      have : t * (t ^ 2 * u) = t' * (t ^ 2 * u) := by
        linear_combination e2 - t' * e1
      exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ ht0) hu0) this
    subst htt
    have : u = u' := mul_left_cancel₀ (pow_ne_zero 2 ht0) e1
    subst this
    rfl
  · rintro ⟨a, b⟩ h
    obtain ⟨-, ha, hb, hc, hs⟩ := mem_filter.mp h
    simp only at ha hb hc hs
    have ht0 : b / a ≠ 0 := div_ne_zero hb ha
    have e1 : (b / a) ^ 2 * (a ^ 3 / b ^ 2) = a := by field_simp
    have e2 : (b / a) ^ 3 * (a ^ 3 / b ^ 2) = b := by field_simp
    refine ⟨(b / a, a ^ 3 / b ^ 2), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ht0⟩,
      mem_filter.mpr ⟨mem_univ _, div_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb), ?_, ?_⟩⟩, ?_⟩
    · have := psum_scale (b / a) (a ^ 3 / b ^ 2) (a ^ 3 / b ^ 2) k
      rw [e1, e2, hs] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ ht0)
    · have := card_cubicRoots_scale ht0 (a ^ 3 / b ^ 2) (a ^ 3 / b ^ 2)
      rw [e1, e2] at this
      exact this ▸ hc
    · simp only [e1, e2]

/-- **The column `n = 3`** (`thm:columna`, the counting formula), for every `k` and every prime
`p > 3`. -/
theorem six_mul_card_columnThree (hp3 : 3 < p) (k : ℕ) :
    6 * (#(columnThree p k) : ℤ) =
      ((p : ℤ) - 1) * ((if 3 ∣ k then 0 else 1 + quadraticChar (ZMod p) (-3)) +
        (if Odd k then 3 else 0) + 6 * #(splitRoots p k)) := by
  set S : Finset (ZMod p × ZMod p) := {q | #(cubicRoots q.1 q.2) = 3 ∧ psum q.1 q.2 k = 0} with hS
  have h00 : #(cubicRoots (0 : ZMod p) 0) ≠ 3 := by
    intro h
    have : cubicRoots (0 : ZMod p) 0 ⊆ {0} := by
      intro t ht
      rw [mem_cubicRoots, zero_mul, add_zero, sub_zero] at ht
      exact mem_singleton.mpr (eq_zero_of_pow_eq_zero ht)
    have := card_le_card this
    simp [h] at this
  have split : #S = #{q ∈ S | q.1 = 0} + #{q ∈ S | q.1 ≠ 0 ∧ q.2 = 0} +
      #{q ∈ S | q.1 ≠ 0 ∧ q.2 ≠ 0} := by
    have a := card_filter_add_card_filter_not (s := S) (fun q => q.1 = 0)
    have b := card_filter_add_card_filter_not (s := {q ∈ S | ¬ q.1 = 0}) (fun q => q.2 = 0)
    simp only [← filter_filter, ne_eq] at a b ⊢
    omega
  have A : #{q ∈ S | q.1 = 0} =
      if 3 ∣ k then 0 else #{b : ZMod p | b ≠ 0 ∧ #(cubicRoots 0 b) = 3} := by
    have : #{q ∈ S | q.1 = 0} =
        #{b : ZMod p | b ≠ 0 ∧ #(cubicRoots 0 b) = 3 ∧ ¬ 3 ∣ k} := by
      symm
      refine card_bij (fun b _ => ((0 : ZMod p), b)) ?_ (fun _ _ _ _ h => (Prod.mk.inj h).2) ?_
      · intro b hb
        obtain ⟨hb0, hc, hk⟩ := (mem_filter.mp hb).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc, (psum_zero_left b hp3 hb0 k).mpr hk⟩, rfl⟩
      · rintro ⟨a, b⟩ h
        obtain ⟨h1, ha⟩ := mem_filter.mp h
        obtain ⟨-, hc, hs⟩ := mem_filter.mp h1
        simp only at ha hc hs
        subst ha
        have hb0 : b ≠ 0 := by rintro rfl; exact h00 hc
        exact ⟨b, mem_filter.mpr ⟨mem_univ _, hb0, hc, (psum_zero_left b hp3 hb0 k).mp hs⟩, rfl⟩
    rw [this]
    split_ifs with h <;> simp [h]
  have B : #{q ∈ S | q.1 ≠ 0 ∧ q.2 = 0} =
      if Odd k then #{a : ZMod p | a ≠ 0 ∧ #(cubicRoots a 0) = 3} else 0 := by
    have : #{q ∈ S | q.1 ≠ 0 ∧ q.2 = 0} =
        #{a : ZMod p | a ≠ 0 ∧ #(cubicRoots a 0) = 3 ∧ Odd k} := by
      symm
      refine card_bij (fun a _ => (a, (0 : ZMod p))) ?_ (fun _ _ _ _ h => (Prod.mk.inj h).1) ?_
      · intro a ha
        obtain ⟨ha0, hc, hk⟩ := (mem_filter.mp ha).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc, (psum_zero_right a hp3 ha0 k).mpr hk⟩,
          ha0, rfl⟩
      · rintro ⟨a, b⟩ h
        obtain ⟨h1, ha, hb⟩ := mem_filter.mp h
        obtain ⟨-, hc, hs⟩ := mem_filter.mp h1
        simp only at ha hb hc hs
        subst hb
        exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha, hc, (psum_zero_right a hp3 ha k).mp hs⟩, rfl⟩
    rw [this]
    split_ifs with h
    · simp [h]
    · simp [h]
  have C : #{q ∈ S | q.1 ≠ 0 ∧ q.2 ≠ 0} = (p - 1) * #(splitRoots p k) := by
    rw [← card_generic k, hS, filter_filter]
    refine congrArg card (filter_congr fun q _ => ?_)
    tauto
  rw [card_columnThree_eq, ← hS, split, A, B, C]
  have hB := two_mul_card_e3 (p := p) hp3
  have hB' : 2 * (#{a : ZMod p | a ≠ 0 ∧ #(cubicRoots a 0) = 3} : ℤ) = (p : ℤ) - 1 := by
    have h1 : 1 ≤ p := by omega
    rw [← Nat.cast_one, ← Nat.cast_sub h1]
    exact_mod_cast hB
  have hA := six_mul_card_e2 (p := p) hp3
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  split_ifs <;> push_cast [hp1]
  · linear_combination 3 * hB'
  · ring
  · linear_combination hA + 3 * hB'
  · linear_combination hA

/-- **`C₄(3,p)`** (`thm:formulas`): `6 C₄(3,p) = (p - 1)(1 + χ_p(-3))`. -/
theorem six_mul_card_four (hp3 : 3 < p) :
    6 * (#(columnThree p 4) : ℤ) = ((p : ℤ) - 1) * (1 + quadraticChar (ZMod p) (-3)) := by
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast ne_zero_of_prime_gt (p := p) (q := 2) (by norm_num) (by omega)
  have : splitRoots p 4 = ∅ := by
    rw [splitRoots, filter_eq_empty_iff]
    rintro u - ⟨hu, hs, -⟩
    have : psum u u 4 = 2 * u ^ 2 := by simp only [psum]; ring
    rw [this] at hs
    exact mul_ne_zero h2 (pow_ne_zero 2 hu) hs
  rw [six_mul_card_columnThree hp3, this, card_empty, ite_eq_right (by decide : ¬ 3 ∣ 4),
    ite_eq_right (by decide : ¬ Odd 4), Nat.cast_zero]
  ring

/-- **`C₅(3,p)`** (`thm:formulas`): `6 C₅(3,p) = (p - 1)(4 + χ_p(-3))` for `p > 5`. -/
theorem six_mul_card_five (hp5 : 5 < p) :
    6 * (#(columnThree p 5) : ℤ) = ((p : ℤ) - 1) * (4 + quadraticChar (ZMod p) (-3)) := by
  have h5 : (5 : ZMod p) ≠ 0 := by exact_mod_cast ne_zero_of_prime_gt (p := p) (q := 5) (by norm_num) hp5
  have : splitRoots p 5 = ∅ := by
    rw [splitRoots, filter_eq_empty_iff]
    rintro u - ⟨hu, hs, -⟩
    have : psum u u 5 = -(5 * u ^ 2) := by simp only [psum]; ring
    rw [this, neg_eq_zero] at hs
    exact mul_ne_zero h5 (pow_ne_zero 2 hu) hs
  rw [six_mul_card_columnThree (by omega), this, card_empty, ite_eq_right (by decide : ¬ 3 ∣ 5),
    ite_eq_left (by decide : Odd 5), Nat.cast_zero]
  ring

/-- **`C₆(3,p)`** (`prop:n3k6`), for every prime `p > 3`: it is `p - 1` when `2Y³ + 3Y - 3` has
three roots in `𝔽_p` and `0` otherwise. -/
theorem card_six (hp3 : 3 < p) :
    #(columnThree p 6) =
      if #{y : ZMod p | 2 * y ^ 3 + 3 * y - 3 = 0} = 3 then p - 1 else 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast ne_zero_of_prime_gt (p := p) (q := 2) (by norm_num) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast ne_zero_of_prime_gt (p := p) (q := 3) (by norm_num) hp3
  have hroots : cubicRoots (3 / 2 : ZMod p) (3 / 2) =
      ({y | 2 * y ^ 3 + 3 * y - 3 = 0} : Finset (ZMod p)) := by
    ext y
    have : y ^ 3 + 3 / 2 * y - 3 / 2 = (2 * y ^ 3 + 3 * y - 3) / 2 := by field_simp
    rw [mem_cubicRoots, this, div_eq_zero_iff, or_iff_left h2, mem_filter]
    simp
  have hsplit : splitRoots p 6 =
      if #{y : ZMod p | 2 * y ^ 3 + 3 * y - 3 = 0} = 3 then {(3 / 2 : ZMod p)} else ∅ := by
    have key : ∀ u : ZMod p, u ≠ 0 → (psum u u 6 = 0 ↔ u = 3 / 2) := by
      intro u hu
      have : psum u u 6 = u ^ 2 * (3 - 2 * u) := by simp only [psum]; ring
      rw [this, mul_eq_zero, or_iff_right (pow_ne_zero 2 hu), sub_eq_zero, eq_div_iff h2, mul_comm,
        eq_comm]
    have h32 : (3 / 2 : ZMod p) ≠ 0 := div_ne_zero h3 h2
    ext u
    rw [splitRoots, mem_filter]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨hu, hs, hc⟩
      rw [key u hu] at hs
      subst hs
      rw [hroots] at hc
      rw [ite_eq_left hc, mem_singleton]
    · intro h
      split_ifs at h with hc
      · rw [mem_singleton] at h
        subst h
        exact ⟨h32, (key _ h32).mpr rfl, by rw [hroots]; exact hc⟩
      · exact absurd h (notMem_empty _)
  have h := six_mul_card_columnThree (p := p) hp3 6
  rw [ite_eq_left (by norm_num : 3 ∣ 6), ite_eq_right (by decide : ¬ Odd 6), hsplit] at h
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  split_ifs at h ⊢ with hc
  · rw [card_singleton] at h
    push_cast at h
    omega
  · rw [card_empty] at h
    push_cast at h
    omega

end P3d
