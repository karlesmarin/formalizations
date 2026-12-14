/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciVUltimo

/-!
# Ducci V: counting the proper profiles by number of endings

For the nine proper indices `(I₃, I₅, I₆, I₉, I₁₀, I₁₅, I₁₈, I₃₀, I₄₅)`, each a divisor of its
length, the number of values of `I₉₀ ∣ 90` for which the four conditions hold is the product of two
optional factors, hence `1`, `2` or `4` for a realisable proper profile. Kernel evaluation, in `16`
blocks and without `native_decide`, gives `2520` proper profiles with one option, `1053` with two
and `99` with four: `3672` realisable proper profiles and `5022` complete profiles.

## Main results

* `DucciV.optionCount_eq`: `optionCount` is the product of the two optional factors
* `DucciV.count_one`: `2520` proper profiles with exactly one option
* `DucciV.count_two`: `1053` proper profiles with exactly two options
* `DucciV.count_four`: `99` proper profiles with exactly four options
* `DucciV.count_realizable`: `3672` realisable proper profiles
* `DucciV.count_profiles`: `5022` complete profiles

## References

* C. Marín, *Ducci's last shift. What the divisors of 90 reveal*, preprint (2026), no DOI yet; Theorem `thm:main` and Corollary `cor:ultimo` (combinatorial part only; see the module scope).
-/

@[expose] public section

namespace DucciV

/-- Sum of a function of the nine proper indices over the divisors `Iₙ ∣ n`. -/
def total (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ∑ a ∈ Nat.divisors 3, ∑ b ∈ Nat.divisors 5, ∑ c ∈ Nat.divisors 6, ∑ d ∈ Nat.divisors 9,
  ∑ e ∈ Nat.divisors 10, ∑ f ∈ Nat.divisors 15, ∑ g ∈ Nat.divisors 18, ∑ h ∈ Nat.divisors 30,
  ∑ i ∈ Nat.divisors 45, F a b c d e f g h i

/-- The number of `I₉₀ ∣ 90` completing the nine proper indices to a list satisfying the four
conditions. -/
def optionCount (a b c d e f g h i : ℕ) : ℕ :=
  ((Nat.divisors 90).filter (fun j => Cond (ofTuple a b c d e f g h i j))).card

/-- The conditions of Theorem `thm:main` that do not involve `I₉₀`. -/
def Prop9 (a b c d e f g h i : ℕ) : Prop :=
  (a ∣ 3 ∧ b ∣ 5 ∧ c ∣ 6 ∧ d ∣ 9 ∧ e ∣ 10 ∧ f ∣ 15 ∧ g ∣ 18 ∧ h ∣ 30 ∧ i ∣ 45) ∧
  (a ∣ c ∧ a ∣ d ∧ a ∣ f ∧ b ∣ e ∧ b ∣ f ∧ c ∣ g ∧ c ∣ h ∧ d ∣ g ∧ d ∣ i ∧ e ∣ h ∧
    f ∣ h ∧ f ∣ i) ∧
  (padicValNat 3 d < padicValNat 3 g →
    padicValNat 3 c < padicValNat 3 g ∧
      padicValNat 3 g ≤ 1 + max (padicValNat 3 c) (padicValNat 3 d))

instance (a b c d e f g h i : ℕ) : Decidable (Prop9 a b c d e f g h i) := by
  unfold Prop9; infer_instance

/-- The number of options predicted by `cor:ultimo`. -/
def nOpts (a b c d e f g h i : ℕ) : ℕ :=
  if Prop9 a b c d e f g h i then
    (if Odd (Nat.lcm g (Nat.lcm h i)) then 2 else 1) *
      (if 3 ∣ h ∧ ¬ 9 ∣ Nat.lcm g (Nat.lcm h i) then 2 else 1)
  else 0

theorem cond_iff_tail (a b c d e f g h i j : ℕ) :
    Cond (ofTuple a b c d e f g h i j) ↔ Prop9 a b c d e f g h i ∧ Tail g h i j := by
  rw [cond_iff]
  unfold Prop9 Tail
  constructor
  · rintro ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
      e11, e12, e13, e14, e15⟩, h2, h3, h4⟩
    exact ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
      e12⟩, h2⟩, e13, e14, e15, a10, h3, h4⟩
  · rintro ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
      e12⟩, h2⟩, e13, e14, e15, a10, h3, h4⟩
    exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
      e12, e13, e14, e15⟩, h2, h3, h4⟩

private theorem card_tail :
    ∀ g ∈ Nat.divisors 18, ∀ h ∈ Nat.divisors 30, ∀ i ∈ Nat.divisors 45,
      ((Nat.divisors 90).filter (fun j => Tail g h i j)).card =
        (if Odd (Nat.lcm g (Nat.lcm h i)) then 2 else 1) *
          (if 3 ∣ h ∧ ¬ 9 ∣ Nat.lcm g (Nat.lcm h i) then 2 else 1) := by
  decide +kernel

/-- `optionCount` is the product of the two optional factors of Corollary `cor:ultimo`: two if
`m = lcm (I₁₈, I₃₀, I₄₅)` is odd, and two if `3 ∣ I₃₀` and `9 ∤ m`; it is zero when the nine indices
are not realisable. -/
theorem optionCount_eq (a b c d e f g h i : ℕ) : optionCount a b c d e f g h i =
    nOpts a b c d e f g h i := by
  unfold optionCount nOpts
  by_cases hP : Prop9 a b c d e f g h i
  · simp only [hP, ↓reduceIte]
    obtain ⟨⟨-, -, -, -, -, -, hg, hh, hi⟩, -⟩ := id hP
    rw [← card_tail g (Nat.mem_divisors.2 ⟨hg, by norm_num⟩) h
      (Nat.mem_divisors.2 ⟨hh, by norm_num⟩) i (Nat.mem_divisors.2 ⟨hi, by norm_num⟩)]
    congr 1
    apply Finset.filter_congr
    intro j _
    rw [cond_iff_tail]
    exact ⟨fun h' => h'.2, fun h' => ⟨hP, h'⟩⟩
  · simp only [hP, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    exact hP ((cond_iff_tail _ _ _ _ _ _ _ _ _ _).1 hj).1

/-- The four counters of one block `(I₃, I₅, I₆)`: proper profiles with one, two and four options,
and the total number of options. -/
@[irreducible] def block (a b c : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ∑ d ∈ Nat.divisors 9, ∑ e ∈ Nat.divisors 10, ∑ f ∈ Nat.divisors 15, ∑ g ∈ Nat.divisors 18,
  ∑ h ∈ Nat.divisors 30, ∑ i ∈ Nat.divisors 45,
    ((if nOpts a b c d e f g h i = 1 then 1 else 0), (if nOpts a b c d e f g h i = 2 then 1 else 0),
      (if nOpts a b c d e f g h i = 4 then 1 else 0), nOpts a b c d e f g h i)

theorem block_1_1_1 : block 1 1 1 = (920, 504, 64, 2184) := by decide +kernel
theorem block_1_1_2 : block 1 1 2 = (368, 128, 0, 624) := by decide +kernel
theorem block_1_1_3 : block 1 1 3 = (520, 184, 16, 952) := by decide +kernel
theorem block_1_1_6 : block 1 1 6 = (208, 32, 0, 272) := by decide +kernel
theorem block_1_5_1 : block 1 5 1 = (115, 63, 8, 273) := by decide +kernel
theorem block_1_5_2 : block 1 5 2 = (46, 16, 0, 78) := by decide +kernel
theorem block_1_5_3 : block 1 5 3 = (65, 23, 2, 119) := by decide +kernel
theorem block_1_5_6 : block 1 5 6 = (26, 4, 0, 34) := by decide +kernel
theorem block_3_1_1 : block 3 1 1 = (0, 0, 0, 0) := by decide +kernel
theorem block_3_1_2 : block 3 1 2 = (0, 0, 0, 0) := by decide +kernel
theorem block_3_1_3 : block 3 1 3 = (160, 72, 8, 336) := by decide +kernel
theorem block_3_1_6 : block 3 1 6 = (64, 16, 0, 96) := by decide +kernel
theorem block_3_5_1 : block 3 5 1 = (0, 0, 0, 0) := by decide +kernel
theorem block_3_5_2 : block 3 5 2 = (0, 0, 0, 0) := by decide +kernel
theorem block_3_5_3 : block 3 5 3 = (20, 9, 1, 42) := by decide +kernel
theorem block_3_5_6 : block 3 5 6 = (8, 2, 0, 12) := by decide +kernel

/-- The values of `block` on the sixteen blocks (computed by `block_*` below). -/
def tbl : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1, 1, 1 => (920, 504, 64, 2184)
  | 1, 1, 2 => (368, 128, 0, 624)
  | 1, 1, 3 => (520, 184, 16, 952)
  | 1, 1, 6 => (208, 32, 0, 272)
  | 1, 5, 1 => (115, 63, 8, 273)
  | 1, 5, 2 => (46, 16, 0, 78)
  | 1, 5, 3 => (65, 23, 2, 119)
  | 1, 5, 6 => (26, 4, 0, 34)
  | 3, 1, 1 => (0, 0, 0, 0)
  | 3, 1, 2 => (0, 0, 0, 0)
  | 3, 1, 3 => (160, 72, 8, 336)
  | 3, 1, 6 => (64, 16, 0, 96)
  | 3, 5, 1 => (0, 0, 0, 0)
  | 3, 5, 2 => (0, 0, 0, 0)
  | 3, 5, 3 => (20, 9, 1, 42)
  | 3, 5, 6 => (8, 2, 0, 12)
  | _, _, _ => (0, 0, 0, 0)

theorem block_eq_tbl : ∀ a ∈ Nat.divisors 3, ∀ b ∈ Nat.divisors 5, ∀ c ∈ Nat.divisors 6,
    block a b c = tbl a b c := by
  intro a ha b hb c hc
  have h3 : Nat.divisors 3 = {1, 3} := by decide
  have h5 : Nat.divisors 5 = {1, 5} := by decide
  have h6 : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [h3] at ha
  rw [h5] at hb
  rw [h6] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    first
      | exact block_1_1_1
      | exact block_1_1_2
      | exact block_1_1_3
      | exact block_1_1_6
      | exact block_1_5_1
      | exact block_1_5_2
      | exact block_1_5_3
      | exact block_1_5_6
      | exact block_3_1_1
      | exact block_3_1_2
      | exact block_3_1_3
      | exact block_3_1_6
      | exact block_3_5_1
      | exact block_3_5_2
      | exact block_3_5_3
      | exact block_3_5_6

theorem sum_blocks :
    (∑ a ∈ Nat.divisors 3, ∑ b ∈ Nat.divisors 5, ∑ c ∈ Nat.divisors 6, block a b c) =
      (2520, 1053, 99, 5022) := by
  have : (∑ a ∈ Nat.divisors 3, ∑ b ∈ Nat.divisors 5, ∑ c ∈ Nat.divisors 6, block a b c) =
      ∑ a ∈ Nat.divisors 3, ∑ b ∈ Nat.divisors 5, ∑ c ∈ Nat.divisors 6, tbl a b c := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
      Finset.sum_congr rfl fun c hc => block_eq_tbl a ha b hb c hc
  rw [this]
  decide +kernel

theorem nOpts_mem (a b c d e f g h i : ℕ) :
    nOpts a b c d e f g h i = 0 ∨ nOpts a b c d e f g h i = 1 ∨ nOpts a b c d e f g h i = 2 ∨
      nOpts a b c d e f g h i = 4 := by
  unfold nOpts
  split_ifs <;> simp

private theorem tot_one : total (fun a b c d e f g h i => if nOpts a b c d e f g h i = 1 then 1 else 0)
    = 2520 := by
  have h : total (fun a b c d e f g h i => if nOpts a b c d e f g h i = 1 then 1 else 0) =
      (∑ a ∈ Nat.divisors 3, ∑ b ∈ Nat.divisors 5, ∑ c ∈ Nat.divisors 6, block a b c).1 := by
    simp only [total, block, Prod.fst_sum]
  exact h.trans (congrArg Prod.fst sum_blocks)

private theorem tot_two : total (fun a b c d e f g h i => if nOpts a b c d e f g h i = 2 then 1 else 0)
    = 1053 := by
  have h : total (fun a b c d e f g h i => if nOpts a b c d e f g h i = 2 then 1 else 0) =
      (∑ a ∈ Nat.divisors 3, ∑ b ∈ Nat.divisors 5, ∑ c ∈ Nat.divisors 6, block a b c).2.1 := by
    simp only [total, block, Prod.fst_sum, Prod.snd_sum]
  exact h.trans (congrArg (fun x => x.2.1) sum_blocks)

private theorem tot_four : total (fun a b c d e f g h i => if nOpts a b c d e f g h i = 4 then 1 else 0)
    = 99 := by
  have h : total (fun a b c d e f g h i => if nOpts a b c d e f g h i = 4 then 1 else 0) =
      (∑ a ∈ Nat.divisors 3, ∑ b ∈ Nat.divisors 5, ∑ c ∈ Nat.divisors 6, block a b c).2.2.1 := by
    simp only [total, block, Prod.fst_sum, Prod.snd_sum]
  exact h.trans (congrArg (fun x => x.2.2.1) sum_blocks)

private theorem tot_all : total (fun a b c d e f g h i => nOpts a b c d e f g h i) = 5022 := by
  have h : total (fun a b c d e f g h i => nOpts a b c d e f g h i) =
      (∑ a ∈ Nat.divisors 3, ∑ b ∈ Nat.divisors 5, ∑ c ∈ Nat.divisors 6, block a b c).2.2.2 := by
    simp only [total, block, Prod.snd_sum]
  exact h.trans (congrArg (fun x => x.2.2.2) sum_blocks)

theorem total_congr {F G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (h : ∀ a b c d e f g h i, F a b c d e f g h i = G a b c d e f g h i) : total F = total G := by
  have : F = G := by
    funext a b c d e f g h' i
    exact h a b c d e f g h' i
  rw [this]

theorem total_add (F G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    total (fun a b c d e f g h i => F a b c d e f g h i + G a b c d e f g h i) =
      total F + total G := by
  simp only [total, Finset.sum_add_distrib]

/-- Corollary `cor:ultimo`, counts: `2520` proper profiles have exactly one option. -/
theorem count_one : total (fun a b c d e f g h i =>
    if optionCount a b c d e f g h i = 1 then 1 else 0) = 2520 :=
  (total_congr fun a b c d e f g h i => by rw [optionCount_eq]).trans tot_one

/-- Corollary `cor:ultimo`, counts: `1053` proper profiles have exactly two options. -/
theorem count_two : total (fun a b c d e f g h i =>
    if optionCount a b c d e f g h i = 2 then 1 else 0) = 1053 :=
  (total_congr fun a b c d e f g h i => by rw [optionCount_eq]).trans tot_two

/-- Corollary `cor:ultimo`, counts: `99` proper profiles have exactly four options. -/
theorem count_four : total (fun a b c d e f g h i =>
    if optionCount a b c d e f g h i = 4 then 1 else 0) = 99 :=
  (total_congr fun a b c d e f g h i => by rw [optionCount_eq]).trans tot_four

/-- Theorem `thm:main`, count: `5022` lists of ten indices satisfy the four conditions. This is
the sum of the numbers of options over all proper profiles, `2520 + 2 · 1053 + 4 · 99`. -/
theorem count_profiles : total (fun a b c d e f g h i => optionCount a b c d e f g h i) = 5022 :=
  (total_congr fun a b c d e f g h i => optionCount_eq a b c d e f g h i).trans tot_all

/-- The number of realisable proper profiles is `2520 + 1053 + 99 = 3672`. -/
theorem count_realizable : total (fun a b c d e f g h i =>
    if 0 < optionCount a b c d e f g h i then 1 else 0) = 3672 := by
  have key : ∀ a b c d e f g h i : ℕ, (if 0 < optionCount a b c d e f g h i then 1 else 0) =
      (if nOpts a b c d e f g h i = 1 then 1 else 0) +
        (if nOpts a b c d e f g h i = 2 then 1 else 0) +
        (if nOpts a b c d e f g h i = 4 then 1 else 0) := by
    intro a b c d e f g h i
    rw [optionCount_eq]
    rcases nOpts_mem a b c d e f g h i with h0 | h0 | h0 | h0 <;> simp [h0]
  rw [total_congr key, total_add, total_add, tot_one, tot_two, tot_four]

end DucciV
