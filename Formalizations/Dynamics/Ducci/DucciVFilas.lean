/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciVProfile
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Ducci V: realisation of every admissible list by three rows of rational values

Each local prime `ℓ ∈ {2, 3, 5}` gets a row of values in `ℚ/ℤ` (represented by rational numbers read
modulo `ℤ`) for eight basis symbols, built from the exponents `vₗ(Iₙ)`. The group `Γₙ` is generated
by the symbols listed for each length, and the spectral rule reads
`vₗ(Iₙ) = min (vₗ(n), height of the image of Γₙ)`. Every list satisfying the four conditions of the
main theorem is recovered in this way.

## Main results

* `DucciV.height`: the height of a rational number: the least `t` with `ℓ^t q ∈ ℤ`
* `DucciV.rowE`: the three rows of values, given by the exponents `vₗ(Iₙ)`
* `DucciV.gens`: the generators of `Γₙ` for each length
* `DucciV.readV`: the spectral reading of a row at a length
* `DucciV.filas_prime`: for `ℓ ∈ {2, 3, 5}` and every length `n`, the reading of the row of `ℓ` is `vₗ(Iₙ)`
* `DucciV.filas`: `Iₙ = 2^v₂ 3^v₃ 5^v₅` with each exponent read from its row

## References

* C. Marín, *Ducci's last shift. What the divisors of 90 reveal*, preprint (2026), no DOI yet; Lemma `lem:filas`.
-/

@[expose] public section

namespace DucciV

/-! ### Heights in `ℚ/ℤ` -/

/-- The `ℓ`-height of `q ∈ ℚ/ℤ` (`q` taken as a rational number modulo `ℤ`): the least `t ≥ 0` with
`ℓ^t q = 0` in `ℚ/ℤ`, i.e. `ℓ^t q ∈ ℤ`. -/
noncomputable def height (ℓ : ℕ) (q : ℚ) : ℕ := sInf {t : ℕ | ∃ z : ℤ, (ℓ : ℚ) ^ t * q = z}

theorem exists_int_iff (ℓ t : ℕ) (q : ℚ) :
    (∃ z : ℤ, (ℓ : ℚ) ^ t * q = z) ↔ q.den ∣ ℓ ^ t := by
  constructor
  · rintro ⟨z, hz⟩
    have h1 : ((ℓ : ℚ) ^ t * q.num : ℚ) = ((z * q.den : ℤ) : ℚ) := by
      have := Rat.mul_den_eq_num q
      push_cast
      rw [← this, ← hz]
      ring
    have h2 : (ℓ : ℤ) ^ t * q.num = z * q.den := by exact_mod_cast h1
    have h3 : (q.den : ℤ) ∣ (ℓ : ℤ) ^ t * q.num := ⟨z, by rw [h2]; ring⟩
    have h4 : q.den ∣ ℓ ^ t * q.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 h3
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact (q.reduced.symm).dvd_of_dvd_mul_right h4
  · rintro ⟨s, hs⟩
    refine ⟨s * q.num, ?_⟩
    have h1 : (ℓ : ℚ) ^ t = q.den * s := by exact_mod_cast hs
    have := Rat.mul_den_eq_num q
    push_cast
    rw [h1, ← this]
    ring

/-- For a rational number whose denominator divides a power of the prime `ℓ`, the height is the
`ℓ`-adic valuation of the denominator. -/
theorem height_eq {ℓ k : ℕ} (hℓ : ℓ.Prime) {q : ℚ} (hq : q.den ∣ ℓ ^ k) :
    height ℓ q = padicValNat ℓ q.den := by
  have := Fact.mk hℓ
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hℓ).1 hq
  have hv : padicValNat ℓ q.den = i := by rw [hi, padicValNat.prime_pow]
  rw [hv]
  have hset : {t : ℕ | ∃ z : ℤ, (ℓ : ℚ) ^ t * q = z} = Set.Ici i := by
    ext t
    simp only [Set.mem_ofPred_eq, exists_int_iff, hi, Set.mem_Ici]
    exact Nat.pow_dvd_pow_iff_le_right hℓ.one_lt
  unfold height
  rw [hset]
  exact csInf_Ici

/-! ### The three rows, the groups `Γₙ` and the spectral reading -/

/-- The value `sₙ = ℓ^{-k}` in `ℚ/ℤ`, with `k = vₗ(Iₙ)`; it is `0` if `k = 0`. -/
def sE (ℓ k : ℕ) : ℚ := if k = 0 then 0 else ((ℓ : ℚ) ^ k)⁻¹

/-- The images in `ℚ/ℤ` of the basis symbols of Lemma `lem:base`; `T₁ = a₁₃` is the first element
of `T`. The other five elements of `T` have image `0` and do not appear. -/
structure Row where
  /-- image of `a = 4` -/
  a : ℚ
  /-- image of `c = a₁₅` -/
  c : ℚ
  /-- image of `x = a₂₀` -/
  x : ℚ
  /-- image of `y = a₁₀ - a₂₀` -/
  y : ℚ
  /-- image of `d = a₁₈` -/
  d : ℚ
  /-- image of `e = a₉ - a₁₈` -/
  e : ℚ
  /-- image of `g = a₁₂` -/
  g : ℚ
  /-- image of `h = a₂₁` -/
  h : ℚ
  /-- image of `T₁ = a₁₃` -/
  T₁ : ℚ

/-- The value `d_*` of `(eq:estrella)`, from the exponents `ex n = vₗ(Iₙ)` at `ℓ = 3`. -/
def dStar (ℓ : ℕ) (ex : ℕ → ℕ) : ℚ :=
  if max (ex 18) (ex 45) < ex 90 then sE ℓ (ex 90) else sE ℓ (ex 30)

/-- The three rows of Table `tab:filas`, from the exponents `ex n = vₗ(Iₙ)`. -/
def rowE (ℓ : ℕ) (ex : ℕ → ℕ) : Row :=
  if ℓ = 2 then
    { a := 0, c := sE ℓ (ex 6), x := sE ℓ (ex 18), y := 0, d := sE ℓ (ex 10), e := 0,
      g := sE ℓ (ex 30), h := 0, T₁ := sE ℓ (ex 90) }
  else if ℓ = 3 then
    { a := sE ℓ (ex 3), c := sE ℓ (ex 6), x := sE ℓ (ex 18), y := sE ℓ (ex 9),
      d := dStar ℓ ex, e := 0, g := sE ℓ (ex 15), h := 0, T₁ := sE ℓ (ex 45) }
  else
    { a := 0, c := sE ℓ (ex 30), x := 2 * sE ℓ (ex 30), y := 0, d := sE ℓ (ex 10),
      e := sE ℓ (ex 5), g := sE ℓ (ex 15), h := 0, T₁ := sE ℓ (ex 45) }

/-- The row of the prime `ℓ` for the list `I`: Table `tab:filas` with `sₙ = ℓ^{-vₗ(Iₙ)}`. -/
def row (ℓ : ℕ) (I : ℕ → ℕ) : Row := rowE ℓ (fun n => padicValNat ℓ (I n))

/-- The images of the generators of `Γₙ` listed in Table `tab:base` (`T` contributes `T₁`; the
elements `3x - c` are written out). -/
def gens (r : Row) : ℕ → List ℚ
  | 3 => [r.a]
  | 5 => [r.a, r.e]
  | 6 => [r.a, r.c]
  | 9 => [r.a, r.y, 3 * r.x - r.c]
  | 10 => [r.a, r.d, r.e]
  | 15 => [r.a, r.e, r.g, r.h]
  | 18 => [r.a, r.c, r.x, r.y]
  | 30 => [r.a, r.c, r.d, r.e, r.g, r.h]
  | 45 => [r.a, r.y, 3 * r.x - r.c, r.e, r.g, r.h, r.T₁]
  | 90 => [r.a, r.c, r.x, r.y, r.d, r.e, r.g, r.h, r.T₁]
  | _ => []

/-- The spectral reading at `ℓ` and length `n`: the `ℓ`-height of the image of `Γₙ` (the maximum of
the heights of its generators), truncated at `vₗ(n)`. For odd `ℓ` this is `(eq:impar)`; at `ℓ = 2`
it is the reading in the range of heights `≤ 1`, where the index is even exactly when the height
is one (Section `sec:orden`). -/
noncomputable def readV (ℓ n : ℕ) (r : Row) : ℕ :=
  min (padicValNat ℓ n) ((gens r n).foldr (fun q m => max (height ℓ q) m) 0)

/-- The computable form of `readV`, with the height replaced by the valuation of the denominator. -/
def readVc (ℓ n : ℕ) (r : Row) : ℕ :=
  min (padicValNat ℓ n) ((gens r n).foldr (fun q m => max (padicValNat ℓ q.den) m) 0)

theorem readV_eq {ℓ : ℕ} (hℓ : ℓ.Prime) (n : ℕ) (r : Row)
    (hd : ∀ q ∈ gens r n, q.den ∣ ℓ ^ 2) : readV ℓ n r = readVc ℓ n r := by
  unfold readV readVc
  congr 1
  generalize gens r n = l at hd
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.foldr_cons]
    rw [height_eq hℓ (hd q (by simp)), ih (fun q' hq' => hd q' (List.mem_cons_of_mem _ hq'))]

/-! ### The finite check at each prime -/

/-- The conditions of Theorem `thm:main` at the prime `ℓ`, on the exponents `pₙ = vₗ(Iₙ)`:
`pₙ ≤ vₗ(n)`, monotonicity along the covering relations of the divisor lattice, and the
conditions 2-3 (at `ℓ = 3`) and 4 (at `ℓ = 5`). -/
def LocalT (ℓ p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 : ℕ) : Prop :=
  (p3 ≤ padicValNat ℓ 3 ∧ p5 ≤ padicValNat ℓ 5 ∧ p6 ≤ padicValNat ℓ 6 ∧ p9 ≤ padicValNat ℓ 9 ∧
    p10 ≤ padicValNat ℓ 10 ∧ p15 ≤ padicValNat ℓ 15 ∧ p18 ≤ padicValNat ℓ 18 ∧
    p30 ≤ padicValNat ℓ 30 ∧ p45 ≤ padicValNat ℓ 45 ∧ p90 ≤ padicValNat ℓ 90) ∧
  (p3 ≤ p6 ∧ p3 ≤ p9 ∧ p3 ≤ p15 ∧ p5 ≤ p10 ∧ p5 ≤ p15 ∧ p6 ≤ p18 ∧ p6 ≤ p30 ∧ p9 ≤ p18 ∧
    p9 ≤ p45 ∧ p10 ≤ p30 ∧ p15 ≤ p30 ∧ p15 ≤ p45 ∧ p18 ≤ p90 ∧ p30 ≤ p90 ∧ p45 ≤ p90) ∧
  (ℓ = 3 → (p9 < p18 → p6 < p18 ∧ p18 ≤ 1 + max p6 p9) ∧ (max p18 p45 < p90 → p30 = 1)) ∧
  (ℓ = 5 → p90 = max p30 p45)

instance (ℓ p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 : ℕ) :
    Decidable (LocalT ℓ p3 p5 p6 p9 p10 p15 p18 p30 p45 p90) := by
  unfold LocalT; infer_instance

/-- The reading of the row of `ℓ` returns the exponents, and all images have denominators dividing
`ℓ²`, for the exponents `pₙ`. -/
def LocalOK (ℓ p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 : ℕ) : Prop :=
  ∀ n ∈ lengths,
    readVc ℓ n (rowE ℓ (ofTuple p3 p5 p6 p9 p10 p15 p18 p30 p45 p90)) =
        ofTuple p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 n ∧
      ∀ q ∈ gens (rowE ℓ (ofTuple p3 p5 p6 p9 p10 p15 p18 p30 p45 p90)) n, q.den ∣ ℓ ^ 2

instance (ℓ p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 : ℕ) :
    Decidable (LocalOK ℓ p3 p5 p6 p9 p10 p15 p18 p30 p45 p90) := by
  unfold LocalOK; infer_instance

private theorem local2_fin :
    ∀ p3 ∈ Finset.range 1,
    ∀ p5 ∈ Finset.range 1,
    ∀ p6 ∈ Finset.range 2,
    ∀ p9 ∈ Finset.range 1,
    ∀ p10 ∈ Finset.range 2,
    ∀ p15 ∈ Finset.range 1,
    ∀ p18 ∈ Finset.range 2,
    ∀ p30 ∈ Finset.range 2,
    ∀ p45 ∈ Finset.range 1,
    ∀ p90 ∈ Finset.range 2,
    LocalT 2 p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 → LocalOK 2 p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 := by
  decide +kernel

theorem local2 {p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 : ℕ}
    (h : LocalT 2 p3 p5 p6 p9 p10 p15 p18 p30 p45 p90) :
    LocalOK 2 p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 := by
  obtain ⟨b3, b5, b6, b9, b10, b15, b18, b30, b45, b90⟩ := h.1
  have v3 : padicValNat 2 3 = 0 := by decide +kernel
  have v5 : padicValNat 2 5 = 0 := by decide +kernel
  have v6 : padicValNat 2 6 = 1 := by decide +kernel
  have v9 : padicValNat 2 9 = 0 := by decide +kernel
  have v10 : padicValNat 2 10 = 1 := by decide +kernel
  have v15 : padicValNat 2 15 = 0 := by decide +kernel
  have v18 : padicValNat 2 18 = 1 := by decide +kernel
  have v30 : padicValNat 2 30 = 1 := by decide +kernel
  have v45 : padicValNat 2 45 = 0 := by decide +kernel
  have v90 : padicValNat 2 90 = 1 := by decide +kernel
  exact local2_fin
    p3 (Finset.mem_range.2 (by omega))
    p5 (Finset.mem_range.2 (by omega))
    p6 (Finset.mem_range.2 (by omega))
    p9 (Finset.mem_range.2 (by omega))
    p10 (Finset.mem_range.2 (by omega))
    p15 (Finset.mem_range.2 (by omega))
    p18 (Finset.mem_range.2 (by omega))
    p30 (Finset.mem_range.2 (by omega))
    p45 (Finset.mem_range.2 (by omega))
    p90 (Finset.mem_range.2 (by omega))
    h

private theorem local3_fin :
    ∀ p3 ∈ Finset.range 2,
    ∀ p5 ∈ Finset.range 1,
    ∀ p6 ∈ Finset.range 2,
    ∀ p9 ∈ Finset.range 3,
    ∀ p10 ∈ Finset.range 1,
    ∀ p15 ∈ Finset.range 2,
    ∀ p18 ∈ Finset.range 3,
    ∀ p30 ∈ Finset.range 2,
    ∀ p45 ∈ Finset.range 3,
    ∀ p90 ∈ Finset.range 3,
    LocalT 3 p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 → LocalOK 3 p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 := by
  decide +kernel

theorem local3 {p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 : ℕ}
    (h : LocalT 3 p3 p5 p6 p9 p10 p15 p18 p30 p45 p90) :
    LocalOK 3 p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 := by
  obtain ⟨b3, b5, b6, b9, b10, b15, b18, b30, b45, b90⟩ := h.1
  have v3 : padicValNat 3 3 = 1 := by decide +kernel
  have v5 : padicValNat 3 5 = 0 := by decide +kernel
  have v6 : padicValNat 3 6 = 1 := by decide +kernel
  have v9 : padicValNat 3 9 = 2 := by decide +kernel
  have v10 : padicValNat 3 10 = 0 := by decide +kernel
  have v15 : padicValNat 3 15 = 1 := by decide +kernel
  have v18 : padicValNat 3 18 = 2 := by decide +kernel
  have v30 : padicValNat 3 30 = 1 := by decide +kernel
  have v45 : padicValNat 3 45 = 2 := by decide +kernel
  have v90 : padicValNat 3 90 = 2 := by decide +kernel
  exact local3_fin
    p3 (Finset.mem_range.2 (by omega))
    p5 (Finset.mem_range.2 (by omega))
    p6 (Finset.mem_range.2 (by omega))
    p9 (Finset.mem_range.2 (by omega))
    p10 (Finset.mem_range.2 (by omega))
    p15 (Finset.mem_range.2 (by omega))
    p18 (Finset.mem_range.2 (by omega))
    p30 (Finset.mem_range.2 (by omega))
    p45 (Finset.mem_range.2 (by omega))
    p90 (Finset.mem_range.2 (by omega))
    h

private theorem local5_fin :
    ∀ p3 ∈ Finset.range 1,
    ∀ p5 ∈ Finset.range 2,
    ∀ p6 ∈ Finset.range 1,
    ∀ p9 ∈ Finset.range 1,
    ∀ p10 ∈ Finset.range 2,
    ∀ p15 ∈ Finset.range 2,
    ∀ p18 ∈ Finset.range 1,
    ∀ p30 ∈ Finset.range 2,
    ∀ p45 ∈ Finset.range 2,
    ∀ p90 ∈ Finset.range 2,
    LocalT 5 p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 → LocalOK 5 p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 := by
  decide +kernel

theorem local5 {p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 : ℕ}
    (h : LocalT 5 p3 p5 p6 p9 p10 p15 p18 p30 p45 p90) :
    LocalOK 5 p3 p5 p6 p9 p10 p15 p18 p30 p45 p90 := by
  obtain ⟨b3, b5, b6, b9, b10, b15, b18, b30, b45, b90⟩ := h.1
  have v3 : padicValNat 5 3 = 0 := by decide +kernel
  have v5 : padicValNat 5 5 = 1 := by decide +kernel
  have v6 : padicValNat 5 6 = 0 := by decide +kernel
  have v9 : padicValNat 5 9 = 0 := by decide +kernel
  have v10 : padicValNat 5 10 = 1 := by decide +kernel
  have v15 : padicValNat 5 15 = 1 := by decide +kernel
  have v18 : padicValNat 5 18 = 0 := by decide +kernel
  have v30 : padicValNat 5 30 = 1 := by decide +kernel
  have v45 : padicValNat 5 45 = 1 := by decide +kernel
  have v90 : padicValNat 5 90 = 1 := by decide +kernel
  exact local5_fin
    p3 (Finset.mem_range.2 (by omega))
    p5 (Finset.mem_range.2 (by omega))
    p6 (Finset.mem_range.2 (by omega))
    p9 (Finset.mem_range.2 (by omega))
    p10 (Finset.mem_range.2 (by omega))
    p15 (Finset.mem_range.2 (by omega))
    p18 (Finset.mem_range.2 (by omega))
    p30 (Finset.mem_range.2 (by omega))
    p45 (Finset.mem_range.2 (by omega))
    p90 (Finset.mem_range.2 (by omega))
    h

/-! ### From the conditions on `I` to the local conditions -/

theorem cond_congr {I J : ℕ → ℕ} (h : ∀ n ∈ lengths, I n = J n) (hI : Cond I) : Cond J := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hI
  have e6 := h 6 (by simp [lengths])
  have e9 := h 9 (by simp [lengths])
  have e18 := h 18 (by simp [lengths])
  have e30 := h 30 (by simp [lengths])
  have e45 := h 45 (by simp [lengths])
  have e90 := h 90 (by simp [lengths])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [← h n hn]
    exact c1 n hn
  · intro d hd n hn hdn
    rw [← h d hd, ← h n hn]
    exact c2 d hd n hn hdn
  · simp only [← e6, ← e9, ← e18]
    exact c3
  · simp only [← e18, ← e45, ← e90, ← e30]
    exact c4
  · simp only [← e90, ← e30, ← e45]
    exact c5

theorem localT_of_cond {ℓ a b c d e f g h i j : ℕ} [Fact ℓ.Prime]
    (hc : Cond (ofTuple a b c d e f g h i j)) :
    LocalT ℓ (padicValNat ℓ a) (padicValNat ℓ b) (padicValNat ℓ c) (padicValNat ℓ d)
      (padicValNat ℓ e) (padicValNat ℓ f) (padicValNat ℓ g) (padicValNat ℓ h) (padicValNat ℓ i)
      (padicValNat ℓ j) := by
  obtain ⟨⟨hA3, hA5, hA6, hA9, hA10, hA15, hA18, hA30, hA45, hA90⟩,
    ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩, c2, c3, c4⟩ :=
    (cond_iff _ _ _ _ _ _ _ _ _ _).1 hc
  have na : a ≠ 0 := (Nat.pos_of_dvd_of_pos hA3 (by norm_num)).ne'
  have nb : b ≠ 0 := (Nat.pos_of_dvd_of_pos hA5 (by norm_num)).ne'
  have nc : c ≠ 0 := (Nat.pos_of_dvd_of_pos hA6 (by norm_num)).ne'
  have nd : d ≠ 0 := (Nat.pos_of_dvd_of_pos hA9 (by norm_num)).ne'
  have ne : e ≠ 0 := (Nat.pos_of_dvd_of_pos hA10 (by norm_num)).ne'
  have nf : f ≠ 0 := (Nat.pos_of_dvd_of_pos hA15 (by norm_num)).ne'
  have ng : g ≠ 0 := (Nat.pos_of_dvd_of_pos hA18 (by norm_num)).ne'
  have nh : h ≠ 0 := (Nat.pos_of_dvd_of_pos hA30 (by norm_num)).ne'
  have ni : i ≠ 0 := (Nat.pos_of_dvd_of_pos hA45 (by norm_num)).ne'
  have nj : j ≠ 0 := (Nat.pos_of_dvd_of_pos hA90 (by norm_num)).ne'
  have vm : ∀ {x y : ℕ}, x ≠ 0 → y ≠ 0 → x ∣ y → padicValNat ℓ x ≤ padicValNat ℓ y :=
    fun hx hy hxy => (padicValNat_dvd_iff_le hy).1 (pow_padicValNat_dvd.trans hxy)
  refine ⟨⟨vm na (by norm_num) hA3, vm nb (by norm_num) hA5, vm nc (by norm_num) hA6,
    vm nd (by norm_num) hA9, vm ne (by norm_num) hA10, vm nf (by norm_num) hA15,
    vm ng (by norm_num) hA18, vm nh (by norm_num) hA30, vm ni (by norm_num) hA45,
    vm nj (by norm_num) hA90⟩,
    ⟨vm na nc e1, vm na nd e2, vm na nf e3, vm nb ne e4, vm nb nf e5, vm nc ng e6, vm nc nh e7,
      vm nd ng e8, vm nd ni e9, vm ne nh e10, vm nf nh e11, vm nf ni e12, vm ng nj e13,
      vm nh nj e14, vm ni nj e15⟩, ?_, ?_⟩
  · intro h3
    subst h3
    exact ⟨c2, c3⟩
  · intro h5
    subst h5
    exact c4

/-- For `ℓ ∈ {2, 3, 5}` and a list satisfying the four conditions (given as a tuple), the reading
of the row of `ℓ` at each length is `vₗ(Iₙ)`. -/
theorem filas_tuple {a b c d e f g h i j : ℕ} (hc : Cond (ofTuple a b c d e f g h i j)) {ℓ : ℕ}
    (hℓ : ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 5) :
    ∀ n ∈ lengths, readV ℓ n (row ℓ (ofTuple a b c d e f g h i j)) =
      padicValNat ℓ (ofTuple a b c d e f g h i j n) := by
  have hfun : (fun m => padicValNat ℓ (ofTuple a b c d e f g h i j m)) =
      ofTuple (padicValNat ℓ a) (padicValNat ℓ b) (padicValNat ℓ c) (padicValNat ℓ d)
        (padicValNat ℓ e) (padicValNat ℓ f) (padicValNat ℓ g) (padicValNat ℓ h)
        (padicValNat ℓ i) (padicValNat ℓ j) := by
    funext m
    simp only [ofTuple]
    split_ifs <;> simp
  unfold row
  rw [hfun]
  intro n hn
  have key : readV ℓ n (rowE ℓ (ofTuple (padicValNat ℓ a) (padicValNat ℓ b) (padicValNat ℓ c)
      (padicValNat ℓ d) (padicValNat ℓ e) (padicValNat ℓ f) (padicValNat ℓ g)
      (padicValNat ℓ h) (padicValNat ℓ i) (padicValNat ℓ j))) =
        ofTuple (padicValNat ℓ a) (padicValNat ℓ b) (padicValNat ℓ c) (padicValNat ℓ d)
          (padicValNat ℓ e) (padicValNat ℓ f) (padicValNat ℓ g) (padicValNat ℓ h)
          (padicValNat ℓ i) (padicValNat ℓ j) n := by
    rcases hℓ with rfl | rfl | rfl
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨h1, h2⟩ := local2 (localT_of_cond hc) n hn
      rw [readV_eq Nat.prime_two n _ h2, h1]
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨h1, h2⟩ := local3 (localT_of_cond hc) n hn
      rw [readV_eq Nat.prime_three n _ h2, h1]
    · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      obtain ⟨h1, h2⟩ := local5 (localT_of_cond hc) n hn
      rw [readV_eq (by norm_num) n _ h2, h1]
  rw [key]
  exact (congrFun hfun n).symm

theorem row_congr {I J : ℕ → ℕ} (h : ∀ n ∈ lengths, I n = J n) (ℓ : ℕ) : row ℓ I = row ℓ J := by
  have e3 := h 3 (by simp [lengths])
  have e5 := h 5 (by simp [lengths])
  have e6 := h 6 (by simp [lengths])
  have e9 := h 9 (by simp [lengths])
  have e10 := h 10 (by simp [lengths])
  have e15 := h 15 (by simp [lengths])
  have e18 := h 18 (by simp [lengths])
  have e30 := h 30 (by simp [lengths])
  have e45 := h 45 (by simp [lengths])
  have e90 := h 90 (by simp [lengths])
  simp only [row, rowE, dStar, e3, e5, e6, e9, e10, e15, e18, e30, e45, e90]

private theorem prod_form : ∀ x ∈ Nat.divisors 90,
    x = ∏ ℓ ∈ ({2, 3, 5} : Finset ℕ), ℓ ^ padicValNat ℓ x := by
  decide +kernel

private theorem lengths_dvd : ∀ n ∈ lengths, n ∣ 90 := by decide +kernel

/-- Lemma `lem:filas`, prime by prime: for a list `I` satisfying the four conditions of
Theorem `thm:main`, `ℓ ∈ {2, 3, 5}` and every length `n`, the spectral reading at `ℓ` of the row
of Table `tab:filas` is `vₗ(Iₙ)`. -/
theorem filas_prime {I : ℕ → ℕ} (hI : Cond I) {ℓ : ℕ} (hℓ : ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 5) :
    ∀ n ∈ lengths, readV ℓ n (row ℓ I) = padicValNat ℓ (I n) := by
  have hag : ∀ n ∈ lengths, I n = ofTuple (I 3) (I 5) (I 6) (I 9) (I 10) (I 15) (I 18) (I 30)
      (I 45) (I 90) n := by
    intro n hn
    simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ofTuple_3, ofTuple_5, ofTuple_6, ofTuple_9, ofTuple_10, ofTuple_15, ofTuple_18,
        ofTuple_30, ofTuple_45, ofTuple_90]
  have hc := cond_congr hag hI
  intro n hn
  rw [row_congr hag, filas_tuple hc hℓ n hn, ← hag n hn]

/-- Lemma `lem:filas`. Every list `I` satisfying the conditions of Theorem `thm:main` is obtained
from the three rows of Table `tab:filas` by the spectral rule: `Iₙ = ∏ ℓ^(reading at ℓ)` over
`ℓ ∈ {2, 3, 5}`, for each of the ten lengths `n`. -/
theorem filas {I : ℕ → ℕ} (hI : Cond I) :
    ∀ n ∈ lengths, I n = ∏ ℓ ∈ ({2, 3, 5} : Finset ℕ), ℓ ^ readV ℓ n (row ℓ I) := by
  intro n hn
  have hdvd : I n ∣ 90 := (hI.1 n hn).trans (lengths_dvd n hn)
  have h90 := prod_form (I n) (Nat.mem_divisors.2 ⟨hdvd, by norm_num⟩)
  refine h90.trans (Finset.prod_congr rfl fun ℓ hℓ => ?_)
  have : ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 5 := by simpa using hℓ
  rw [filas_prime hI this n hn]

end DucciV
