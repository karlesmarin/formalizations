/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Int.GCD

/-!
# Ducci IV: the orbits of multiplication by two, and the loss at a prime power and its double

For an odd prime `q` and `w = v_q(2^{q-1} - 1)`, the order `d_j` of `[2]` in `(ℤ/q^j)^× / {±1}` (the
least `d > 0` with `2^d ≡ ±1 mod q^j`) is `d_1 · q^{max(0, j-w)}`, by the lifting-the-exponent
lemma. Taking as hypotheses the conditions of the theorem on towers (monotone vectors,
`X_j ≤ Y_j ≤ j`, `E_j ≤ 1`, the two restrictions at the ordinary steps `j > w`) together with
`X_a = 0` and `Y_{a-1} = 0`, the size `2^{1-E_a} q^{a-Y_a}` lies in the list `2^{1-ε} q^{a-j}` with
`j ≤ 1` if `a > w` and `j ≤ a` if `a ≤ w`; and for `a ≥ 2` size one is in that list exactly when
`a ≤ w`, that is when `q^a ∣ 2^{q-1} - 1`. Not formalized here: that a realised profile satisfies
these conditions (the necessity in the theorem on towers), that the closures force `X_a = 0` and
`Y_{a-1} = 0`, and the converse direction (realisation by primes).

## Main results

* `DucciIVTower.dj_eq`: `d_j = d_1 · q^{j - w}` (truncated subtraction)
* `DucciIVTower.le_w_iff`: `a ≤ w` iff `q^a ∣ 2^{q-1} - 1`
* `DucciIVTower.sizes`: the list of sizes `2^{1-ε} q^{a-j}`
* `DucciIVTower.sizes_of_tower`: the size of the whole group lies in the list
* `DucciIVTower.total_loss_iff`: for `a ≥ 2`, size one is in the list iff `a ≤ w`
* `DucciIVTower.total_loss_wieferich`: size one is in the list iff `q^a ∣ 2^{q-1} - 1`

## References

* C. Marín, *The shifts that survive. From closure at the divisors to Ducci's problem at full length*, preprint (2026), no DOI yet; Section "Two simultaneous towers" (formula for `d_j`; a combinatorial consequence of the conditions of the theorem on towers, taken as hypotheses) and corollary the Wieferich corollary.
-/

@[expose] public section

namespace DucciIVTower

/-- The exponents `d > 0` with `2^d ≡ ±1 (mod q^j)`. -/
def S (q j : ℕ) : Set ℕ :=
  {d | 0 < d ∧ ((2 : ℤ) ^ d ≡ 1 [ZMOD (q : ℤ) ^ j] ∨ (2 : ℤ) ^ d ≡ -1 [ZMOD (q : ℤ) ^ j])}

/-- `d_j`: the order of `[2]` in `(ℤ/q^j)^× / {±1}`. -/
noncomputable def dj (q j : ℕ) : ℕ := sInf (S q j)

/-- `w = v_q(2^{q-1} - 1)`. -/
def w (q : ℕ) : ℕ := padicValNat q (2 ^ (q - 1) - 1)

variable {q : ℕ}

theorem pm_pow {σ : ℤ} (h : σ = 1 ∨ σ = -1) (e : ℕ) : σ ^ e = 1 ∨ σ ^ e = -1 := by
  rcases h with rfl | rfl
  · simp
  · exact neg_one_pow_eq_or ℤ e

theorem pm_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

theorem pm_sq {σ : ℤ} (h : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases h with rfl | rfl <;> simp

/-- Two signs congruent modulo an odd prime are equal. -/
theorem sign_unique (hq : q.Prime) (hq2 : q ≠ 2) {a b : ℤ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (h : a ≡ b [ZMOD q]) : a = b := by
  have key2 : (q : ℤ) ∣ 2 → False := by
    intro h2
    have h3 : (q : ℤ) ∣ ((2 : ℕ) : ℤ) := by exact_mod_cast h2
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h3))
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exfalso
    have h1 := (Int.modEq_iff_dvd.mp h)
    apply key2
    have := dvd_neg.mpr h1
    convert this using 1
    norm_num
  · exfalso
    have h1 := (Int.modEq_iff_dvd.mp h)
    apply key2
    convert h1 using 1
    norm_num
  · rfl

theorem fermat_mem (hq : q.Prime) (hq2 : q ≠ 2) : q - 1 ∈ S q 1 := by
  refine ⟨by have := hq.two_le; omega, Or.inl ?_⟩
  have hc : IsCoprime (2 : ℤ) (q : ℤ) := by
    have := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2))
    simpa using this
  simpa using Int.ModEq.pow_card_sub_one_eq_one hq hc

theorem S_nonempty (hq : q.Prime) (hq2 : q ≠ 2) : (S q 1).Nonempty := ⟨q - 1, fermat_mem hq hq2⟩

theorem S_mono {j : ℕ} (hj : 1 ≤ j) : S q j ⊆ S q 1 := by
  rintro d ⟨hd, h⟩
  refine ⟨hd, ?_⟩
  have hdvd : (q : ℤ) ^ 1 ∣ (q : ℤ) ^ j := pow_dvd_pow _ hj
  rcases h with h | h
  · exact Or.inl (Int.ModEq.of_dvd hdvd h)
  · exact Or.inr (Int.ModEq.of_dvd hdvd h)

theorem dj_one_mem (hq : q.Prime) (hq2 : q ≠ 2) : dj q 1 ∈ S q 1 :=
  Nat.sInf_mem (S_nonempty hq hq2)

/-- `2^{d₁} ≡ σ = ±1 (mod q)`. -/
theorem key (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (2 : ℤ) ^ (dj q 1) ≡ σ [ZMOD q] := by
  rcases (dj_one_mem hq hq2).2 with h | h
  · exact ⟨1, Or.inl rfl, by simpa using h⟩
  · exact ⟨-1, Or.inr rfl, by simpa using h⟩

theorem aux_r {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (e r : ℕ) {A : ℤ}
    (hA : A ≡ σ ^ e [ZMOD q]) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : A * 2 ^ r ≡ ε [ZMOD q]) :
    (2 : ℤ) ^ r ≡ 1 [ZMOD q] ∨ (2 : ℤ) ^ r ≡ -1 [ZMOD q] := by
  have hτ := pm_pow hσ e
  have h1 : σ ^ e * 2 ^ r ≡ ε [ZMOD q] := (hA.mul_right _).symm.trans h
  have h2 : σ ^ e * (σ ^ e * 2 ^ r) ≡ σ ^ e * ε [ZMOD q] := h1.mul_left _
  have h3 : σ ^ e * (σ ^ e * 2 ^ r) = 2 ^ r := by
    rw [← mul_assoc, pm_sq hτ, one_mul]
  rw [h3] at h2
  rcases pm_mul hτ hε with h4 | h4
  · left; rwa [h4] at h2
  · right; rwa [h4] at h2

/-- Every `d ∈ S q 1` is a multiple of `d₁`. -/
theorem d1_dvd (hq : q.Prime) (hq2 : q ≠ 2) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hX : (2 : ℤ) ^ (dj q 1) ≡ σ [ZMOD q]) {d : ℕ} (hd : d ∈ S q 1) : dj q 1 ∣ d := by
  have hd1pos : 0 < dj q 1 := (dj_one_mem hq hq2).1
  by_contra hnd
  have hdiv := Nat.div_add_mod d (dj q 1)
  have hrlt : d % dj q 1 < dj q 1 := Nat.mod_lt _ hd1pos
  have hr0 : 0 < d % dj q 1 := by
    rcases Nat.eq_zero_or_pos (d % dj q 1) with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hnd
    · exact h
  have hXe : (2 : ℤ) ^ (dj q 1 * (d / dj q 1)) ≡ σ ^ (d / dj q 1) [ZMOD q] := by
    rw [pow_mul]; exact hX.pow _
  have hd2 : (2 : ℤ) ^ (dj q 1 * (d / dj q 1)) * 2 ^ (d % dj q 1) ≡ 1 [ZMOD q] ∨
      (2 : ℤ) ^ (dj q 1 * (d / dj q 1)) * 2 ^ (d % dj q 1) ≡ -1 [ZMOD q] := by
    rw [← pow_add, hdiv]
    have := hd.2
    simpa using this
  have hr_mem : d % dj q 1 ∈ S q 1 := by
    refine ⟨hr0, ?_⟩
    simp only [pow_one]
    rcases hd2 with h | h
    · exact aux_r hσ _ _ hXe (Or.inl rfl) h
    · exact aux_r hσ _ _ hXe (Or.inr rfl) h
  have := Nat.sInf_le hr_mem
  change dj q 1 ≤ d % dj q 1 at this
  omega

theorem not_dvd_two_pow (hq : q.Prime) (hq2 : q ≠ 2) (n : ℕ) : ¬ (q : ℤ) ∣ (2 : ℤ) ^ n := by
  intro h
  have h1 : q ∣ 2 ^ n := by exact_mod_cast h
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1))

/-- Reading `d₁ · e` in `S q j` as a divisibility `q^j ∣ X^e - σ^e`. -/
theorem mem_S_iff (hq : q.Prime) (hq2 : q ≠ 2) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hX : (2 : ℤ) ^ (dj q 1) ≡ σ [ZMOD q]) {j e : ℕ} (hj : 1 ≤ j) (he : 0 < e) :
    dj q 1 * e ∈ S q j ↔ (q : ℤ) ^ j ∣ ((2 : ℤ) ^ (dj q 1)) ^ e - σ ^ e := by
  have hd1pos : 0 < dj q 1 := (dj_one_mem hq hq2).1
  constructor
  · rintro ⟨-, h⟩
    rw [pow_mul] at h
    obtain ⟨ε, hε, hh⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ((2 : ℤ) ^ (dj q 1)) ^ e ≡ ε [ZMOD (q : ℤ) ^ j] := by
      rcases h with h | h
      · exact ⟨1, Or.inl rfl, h⟩
      · exact ⟨-1, Or.inr rfl, h⟩
    have hqj : (q : ℤ) ∣ (q : ℤ) ^ j := dvd_pow_self _ (by omega)
    have hq1 : ((2 : ℤ) ^ (dj q 1)) ^ e ≡ ε [ZMOD q] := Int.ModEq.of_dvd hqj hh
    have hXe : ((2 : ℤ) ^ (dj q 1)) ^ e ≡ σ ^ e [ZMOD q] := hX.pow e
    have hs : σ ^ e = ε := sign_unique hq hq2 (pm_pow hσ e) hε (hXe.symm.trans hq1)
    rw [hs]
    exact Int.modEq_iff_dvd.mp hh.symm
  · intro hdv
    refine ⟨Nat.mul_pos hd1pos he, ?_⟩
    rw [pow_mul]
    have h1 : σ ^ e ≡ ((2 : ℤ) ^ (dj q 1)) ^ e [ZMOD (q : ℤ) ^ j] := Int.modEq_iff_dvd.mpr hdv
    rcases pm_pow hσ e with h | h
    · left; rw [h] at h1; exact h1.symm
    · right; rw [h] at h1; exact h1.symm

/-- If `k ≤ E` exactly when `k ≤ w` then `E = w`. -/
theorem enat_eq_of_iff (E : ℕ∞) (n : ℕ) (h : ∀ k : ℕ, (k : ℕ∞) ≤ E ↔ k ≤ n) : E = n := by
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    have h1 := (ENat.add_one_le_iff (ENat.natCast_ne_top n)).mpr hlt
    have h2 := (h (n + 1)).mp (by exact_mod_cast h1)
    omega
  · exact (h n).mpr le_rfl

/-- The valuation `w` is the `q`-adic valuation of `X - σ`. -/
theorem emult_sub_eq (hq : q.Prime) (hq2 : q ≠ 2) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hX : (2 : ℤ) ^ (dj q 1) ≡ σ [ZMOD q]) :
    emultiplicity (q : ℤ) ((2 : ℤ) ^ (dj q 1) - σ) = (w q : ℕ∞) := by
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have hd1pos : 0 < dj q 1 := (dj_one_mem hq hq2).1
  obtain ⟨m, hm⟩ := d1_dvd hq hq2 hσ hX (fermat_mem hq hq2)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have := hq.two_le; rw [h] at hm; omega
    · exact h
  have hqm : ¬ q ∣ m := by
    intro h
    have := Nat.le_of_dvd hm0 h
    have h2 : m ≤ q - 1 := by
      have : dj q 1 * m ≥ 1 * m := Nat.mul_le_mul_right m hd1pos
      omega
    have := hq.two_le
    omega
  have hx : ¬ (q : ℤ) ∣ (2 : ℤ) ^ (dj q 1) := not_dvd_two_pow hq hq2 _
  have hxy : (q : ℤ) ∣ (2 : ℤ) ^ (dj q 1) - σ := Int.modEq_iff_dvd.mp hX.symm
  have hLTE := Int.emultiplicity_pow_sub_pow hq hodd hxy hx m
  -- `σ^m = 1`
  have hFermat : (2 : ℤ) ^ (q - 1) ≡ 1 [ZMOD q] := by
    have hc : IsCoprime (2 : ℤ) (q : ℤ) := by
      have := Nat.isCoprime_iff_coprime.mpr
        ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2))
      simpa using this
    exact Int.ModEq.pow_card_sub_one_eq_one hq hc
  have hσm : σ ^ m = 1 := by
    have h1 : (2 : ℤ) ^ (q - 1) ≡ σ ^ m [ZMOD q] := by
      rw [hm, pow_mul]; exact hX.pow m
    exact sign_unique hq hq2 (pm_pow hσ m) (Or.inl rfl) (h1.symm.trans hFermat)
  have hpow : ((2 : ℤ) ^ (dj q 1)) ^ m = 2 ^ (q - 1) := by rw [← pow_mul, ← hm]
  rw [hpow, hσm] at hLTE
  have hz : emultiplicity q m = 0 := emultiplicity_eq_zero.mpr hqm
  rw [hz, add_zero] at hLTE
  -- compare with `w`
  apply enat_eq_of_iff
  intro k
  rw [← hLTE, ← pow_dvd_iff_le_emultiplicity]
  have hN : ((2 ^ (q - 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (q - 1) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
  have hN0 : 2 ^ (q - 1) - 1 ≠ 0 := by
    have : 2 ≤ q - 1 := by have := hq.two_le; have := hq2; omega
    have h4 : 2 ^ 2 ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) this
    omega
  rw [← hN, show ((q : ℤ) ^ k) = ((q ^ k : ℕ) : ℤ) by push_cast; rfl, Int.natCast_dvd_natCast]
  have : Fact q.Prime := ⟨hq⟩
  exact padicValNat_dvd_iff_le hN0

theorem min_exp (hq : q.Prime) (hq2 : q ≠ 2) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hX : (2 : ℤ) ^ (dj q 1) ≡ σ [ZMOD q]) {j e : ℕ} (hj : 1 ≤ j) (he : 0 < e) :
    dj q 1 * e ∈ S q j ↔ j ≤ w q + padicValNat q e := by
  have hodd : Odd q := hq.odd_of_ne_two hq2
  rw [mem_S_iff hq hq2 hσ hX hj he]
  have hx : ¬ (q : ℤ) ∣ (2 : ℤ) ^ (dj q 1) := not_dvd_two_pow hq hq2 _
  have hxy : (q : ℤ) ∣ (2 : ℤ) ^ (dj q 1) - σ := Int.modEq_iff_dvd.mp hX.symm
  have hLTE := Int.emultiplicity_pow_sub_pow hq hodd hxy hx e
  rw [emult_sub_eq hq hq2 hσ hX] at hLTE
  rw [pow_dvd_iff_le_emultiplicity, hLTE]
  have : Fact q.Prime := ⟨hq⟩
  rw [← padicValNat_eq_emultiplicity he.ne']
  norm_cast

/-- **`d_j = d_1 · q^{max(0, j-w)}`**: the order of `2` in `(ℤ/q^j)^× / {±1}`, for an odd prime `q`
and `j ≥ 1`; the natural subtraction `j - w` is the truncated one. -/
theorem dj_eq (hq : q.Prime) (hq2 : q ≠ 2) {j : ℕ} (hj : 1 ≤ j) :
    dj q j = dj q 1 * q ^ (j - w q) := by
  obtain ⟨σ, hσ, hX⟩ := key hq hq2
  have : Fact q.Prime := ⟨hq⟩
  unfold dj at *
  apply IsLeast.csInf_eq
  constructor
  · have he : 0 < q ^ (j - w q) := pow_pos hq.pos _
    have := (min_exp hq hq2 hσ hX hj he).mpr (by rw [padicValNat.prime_pow]; omega)
    exact this
  · intro d hd
    have hd1 := S_mono hj hd
    obtain ⟨e, rfl⟩ := d1_dvd hq hq2 hσ hX hd1
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · rw [h] at hd; exact absurd hd.1 (by simp)
      · exact h
    have h1 := (min_exp hq hq2 hσ hX hj he).mp hd
    have hdv : q ^ (j - w q) ∣ e := (padicValNat_dvd_iff_le he.ne').mpr (by omega)
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd he hdv)

/-- `a ≤ w` is the `q`-adic form of the Wieferich condition: `q^a ∣ 2^{q-1} - 1`. -/
theorem le_w_iff (hq : q.Prime) (hq2 : q ≠ 2) (a : ℕ) :
    a ≤ w q ↔ q ^ a ∣ 2 ^ (q - 1) - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hN0 : 2 ^ (q - 1) - 1 ≠ 0 := by
    have : 2 ≤ q - 1 := by have := hq.two_le; have := hq2; omega
    have h4 : 2 ^ 2 ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) this
    omega
  exact (padicValNat_dvd_iff_le hN0).symm

/-- The sizes `2^{1-ε} q^{a-j}`, `ε ∈ {0, 1}`, with `0 ≤ j ≤ 1` if `a > w` and `0 ≤ j ≤ a` if
`a ≤ w`. -/
def sizes (q a w : ℕ) : Finset ℕ :=
  ((Finset.range 2) ×ˢ (Finset.range ((if w < a then 1 else a) + 1))).image
    (fun x => 2 ^ (1 - x.1) * q ^ (a - x.2))

/-- The conditions of the theorem on towers, for the vectors `X`, `Y`, `E` on `1 ≤ j ≤ a`:
monotonicity, `X_j ≤ Y_j ≤ j`, `E_j ≤ 1`, and the two restrictions at the ordinary steps `j > w`. -/
structure TowerCond (a w : ℕ) (X Y E : ℕ → ℕ) : Prop where
  monoX : ∀ j, 1 ≤ j → j < a → X j ≤ X (j + 1)
  monoY : ∀ j, 1 ≤ j → j < a → Y j ≤ Y (j + 1)
  monoE : ∀ j, 1 ≤ j → j < a → E j ≤ E (j + 1)
  XY : ∀ j, 1 ≤ j → j ≤ a → X j ≤ Y j ∧ Y j ≤ j
  Ebin : ∀ j, 1 ≤ j → j ≤ a → E j ≤ 1
  ord1 : ∀ j, w < j → j ≤ a → X j < Y j → Y (j - 1) < Y j
  ord2 : ∀ j, w < j → j ≤ a → X j + 1 < Y j → Y (j - 1) = Y j - 1

/-- Under the closures (`X_a = 0`, `Y_{a-1} = 0`) the size `2^{1-E_a} q^{a-Y_a}` of the whole group lies
in the list of `cor:wieferich`; this is the necessity direction. -/
theorem sizes_of_tower {q a w : ℕ} {X Y E : ℕ → ℕ} (ha : 2 ≤ a) (hc : TowerCond a w X Y E)
    (hXa : X a = 0) (hY : Y (a - 1) = 0) :
    2 ^ (1 - E a) * q ^ (a - Y a) ∈ sizes q a w := by
  have hXY := hc.XY a (by omega) le_rfl
  have hE := hc.Ebin a (by omega) le_rfl
  have hYa : Y a ≤ (if w < a then 1 else a) := by
    by_cases h : w < a
    · simp only [h, ↓reduceIte]
      by_contra hgt
      have h2 := hc.ord2 a h le_rfl (by omega)
      omega
    · simp only [h, ↓reduceIte]; exact hXY.2
  unfold sizes
  rw [Finset.mem_image]
  refine ⟨(E a, Y a), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_range]
  omega

/-- For `a ≥ 2`, total loss (size one) is in the list exactly when `a ≤ w`. -/
theorem total_loss_iff {q a w : ℕ} (hq : 2 ≤ q) (ha : 2 ≤ a) : 1 ∈ sizes q a w ↔ a ≤ w := by
  unfold sizes
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨ε, j⟩, hmem, h⟩
    simp only [Finset.mem_product, Finset.mem_range] at hmem
    have h1 : q ^ (a - j) = 1 := Nat.eq_one_of_mul_eq_one_left h
    have h2 : a - j = 0 := by
      rcases Nat.pow_eq_one.mp h1 with h | h
      · omega
      · exact h
    by_contra hnot
    have hlt : w < a := by omega
    simp only [hlt, ↓reduceIte] at hmem
    omega
  · intro hle
    refine ⟨(1, a), ?_, by simp⟩
    simp only [Finset.mem_product, Finset.mem_range]
    have hn : ¬ w < a := by omega
    simp only [hn, ↓reduceIte]
    omega

/-- Total loss and the Wieferich condition: for `a ≥ 2`, size one is in the list iff
`q^a ∣ 2^{q-1} - 1`. -/
theorem total_loss_wieferich (hq : q.Prime) (hq2 : q ≠ 2) {a : ℕ} (ha : 2 ≤ a) :
    1 ∈ sizes q a (w q) ↔ q ^ a ∣ 2 ^ (q - 1) - 1 := by
  rw [total_loss_iff hq.two_le ha, le_w_iff hq hq2]

end DucciIVTower
