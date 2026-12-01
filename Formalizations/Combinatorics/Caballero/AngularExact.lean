/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, Claude (AI assistant)
-/
/-
encaje: formalización de apoyo del Paper III; usa la puerta
   Excovery y el núcleo AngularPeaks, no es una herramienta nueva.
-/
module

public import Formalizations.Combinatorics.Caballero.AngularPeaks
public import Std.Data.TreeSet.Lemmas

/-!
# Exact angular profile: algebraic bridge

This file formalizes the deduction from the three-step law and three
representative sections to the finite-b profile. The geometric
three-step law and the three direct section identities are explicit
hypotheses here. They are not yet formalized.
-/

/-!
## References

* C. Marín, Exact angular ambiguity profile for Dyck words of divisors (Part III), Zenodo (2026), doi:10.5281/zenodo.24699411.
* C. Marín, How Many Dyck Words Do the Divisors of an Integer Make? Exact Counts and Quasipolynomial Growth (Part I), Zenodo (2026), doi:10.5281/zenodo.24536372 (concept DOI).
-/

@[expose] public section

namespace CaballeroExact

open CaballeroPeaks

/-- Coordinatewise translation of a cell vector. -/
def shiftWord (w : Palabra) (t : ℤ) : Palabra :=
  match w with
  | (a, b, c, d, e) => (a + t, b + t, c + t, d + t, e + t)

/-- The upper clipping commutes with the three-unit translation
provided lower clipping is absent. -/
theorem clip_shift (b v : ℤ) (hv : -b - 1 ≤ v) :
    clip (b + 3) (v + 3) = clip b v + 3 := by
  unfold clip
  omega

/-- Away from either clipping boundary, translations by 0, 1 or 2
also commute with the change b ↦ b+3. -/
theorem clip_shift_unclipped (b v t : ℤ)
    (ht0 : 0 ≤ t) (ht3 : t ≤ 3)
    (hl : -b - 1 ≤ v) (hu : v ≤ b) :
    clip (b + 3) (v + t) = clip b v + t := by
  unfold clip
  omega

/-- Clipping to the cell range cannot increase the span of two
ordered integer coordinates. -/
theorem clip_span_le (b u v : ℤ) (hb : 0 ≤ b) (huv : u ≤ v) :
    clip b v - clip b u ≤ v - u := by
  unfold clip
  omega

/-- The span of the five-coordinate section vector is at most
4θ+1, including where coordinates are clipped. -/
theorem section_span_le (b : ℤ) (θ Λ : ℝ) (hb : 0 ≤ b) (hθ : 0 ≤ θ) :
    ((clip b ⌊Λ + 2 * θ⌋ - clip b ⌊Λ - 2 * θ⌋ : ℤ) : ℝ) ≤
      4 * θ + 1 := by
  have hu : ⌊Λ - 2 * θ⌋ ≤ ⌊Λ + 2 * θ⌋ := by
    apply Int.floor_le_floor
    linarith
  have hc := clip_span_le b ⌊Λ - 2 * θ⌋ ⌊Λ + 2 * θ⌋ hb hu
  have hc' : ((clip b ⌊Λ + 2 * θ⌋ - clip b ⌊Λ - 2 * θ⌋ : ℤ) : ℝ) ≤
      ((⌊Λ + 2 * θ⌋ - ⌊Λ - 2 * θ⌋ : ℤ) : ℝ) := by
    exact_mod_cast hc
  have hupper := Int.floor_le (Λ + 2 * θ)
  have hlower := Int.lt_floor_add_one (Λ - 2 * θ)
  push_cast at hc' ⊢
  linarith

/-- The five-coordinate section vector from Part III. -/
noncomputable def sectionWord (b : ℤ) (θ Λ : ℝ) : Palabra :=
  (clip b ⌊Λ - 2 * θ⌋, clip b ⌊Λ - θ⌋, clip b ⌊Λ⌋,
   clip b ⌊Λ + θ⌋, clip b ⌊Λ + 2 * θ⌋)

/-- The geometric shift of a section vector in the upper region.
The five explicit lower-bound hypotheses state exactly where lower
clipping is absent. -/
theorem sectionWord_shift_three (b : ℤ) (θ Λ : ℝ)
    (h0 : -b - 1 ≤ ⌊Λ - 2 * θ⌋)
    (h1 : -b - 1 ≤ ⌊Λ - θ⌋)
    (h2 : -b - 1 ≤ ⌊Λ⌋)
    (h3 : -b - 1 ≤ ⌊Λ + θ⌋)
    (h4 : -b - 1 ≤ ⌊Λ + 2 * θ⌋) :
    sectionWord (b + 3) θ (Λ + 3) =
      shiftWord (sectionWord b θ Λ) 3 := by
  simp only [sectionWord, shiftWord, Prod.mk.injEq]
  have e0 : ⌊(Λ + 3) - 2 * θ⌋ = ⌊Λ - 2 * θ⌋ + 3 := by
    convert Int.floor_add_intCast (Λ - 2 * θ) 3 using 1
    ring_nf
  have e1 : ⌊(Λ + 3) - θ⌋ = ⌊Λ - θ⌋ + 3 := by
    convert Int.floor_add_intCast (Λ - θ) 3 using 1
    ring_nf
  have e2 : ⌊Λ + 3⌋ = ⌊Λ⌋ + 3 := by
    exact Int.floor_add_intCast Λ 3
  have e3 : ⌊(Λ + 3) + θ⌋ = ⌊Λ + θ⌋ + 3 := by
    convert Int.floor_add_intCast (Λ + θ) 3 using 1
    ring_nf
  have e4 : ⌊(Λ + 3) + 2 * θ⌋ = ⌊Λ + 2 * θ⌋ + 3 := by
    convert Int.floor_add_intCast (Λ + 2 * θ) 3 using 1
    ring_nf
  rw [e0, e1, e2, e3, e4,
      clip_shift b _ h0, clip_shift b _ h1,
      clip_shift b _ h2, clip_shift b _ h3,
      clip_shift b _ h4]
  simp

/-- Geometric shift for a unit whose five raw floor coordinates
are all inside the clipping range. This is the common part of R0,
R1 and R2; their different values of t are passed as an argument. -/
theorem sectionWord_shift_unclipped (b t : ℤ) (θ Λ : ℝ)
    (ht0 : 0 ≤ t) (ht3 : t ≤ 3)
    (h0 : -b - 1 ≤ ⌊Λ - 2 * θ⌋ ∧ ⌊Λ - 2 * θ⌋ ≤ b)
    (h1 : -b - 1 ≤ ⌊Λ - θ⌋ ∧ ⌊Λ - θ⌋ ≤ b)
    (h2 : -b - 1 ≤ ⌊Λ⌋ ∧ ⌊Λ⌋ ≤ b)
    (h3 : -b - 1 ≤ ⌊Λ + θ⌋ ∧ ⌊Λ + θ⌋ ≤ b)
    (h4 : -b - 1 ≤ ⌊Λ + 2 * θ⌋ ∧ ⌊Λ + 2 * θ⌋ ≤ b) :
    sectionWord (b + 3) θ (Λ + t) =
      shiftWord (sectionWord b θ Λ) t := by
  simp only [sectionWord, shiftWord, Prod.mk.injEq]
  have e0 : ⌊(Λ + t) - 2 * θ⌋ = ⌊Λ - 2 * θ⌋ + t := by
    convert Int.floor_add_intCast (Λ - 2 * θ) t using 1
    ring_nf
  have e1 : ⌊(Λ + t) - θ⌋ = ⌊Λ - θ⌋ + t := by
    convert Int.floor_add_intCast (Λ - θ) t using 1
    ring_nf
  have e2 : ⌊Λ + t⌋ = ⌊Λ⌋ + t := Int.floor_add_intCast Λ t
  have e3 : ⌊(Λ + t) + θ⌋ = ⌊Λ + θ⌋ + t := by
    convert Int.floor_add_intCast (Λ + θ) t using 1
    ring_nf
  have e4 : ⌊(Λ + t) + 2 * θ⌋ = ⌊Λ + 2 * θ⌋ + t := by
    convert Int.floor_add_intCast (Λ + 2 * θ) t using 1
    ring_nf
  rw [e0, e1, e2, e3, e4,
      clip_shift_unclipped b _ t ht0 ht3 h0.1 h0.2,
      clip_shift_unclipped b _ t ht0 ht3 h1.1 h1.2,
      clip_shift_unclipped b _ t ht0 ht3 h2.1 h2.2,
      clip_shift_unclipped b _ t ht0 ht3 h3.1 h3.2,
      clip_shift_unclipped b _ t ht0 ht3 h4.1 h4.2]
  simp

/-- The generic O1 family commutes with the three-step translation
on the nonnegative parameter range relevant to R3. -/
theorem O1_shift (b s : ℤ) (hb : 1 ≤ b) (hs : 0 ≤ s) :
    O1 (b + 3) (s + 9) = shiftWord (O1 b s) 3 := by
  simp only [O1, shiftWord, Prod.mk.injEq]
  simp only [clip]
  omega

/-- The generic G family has the same translation law. -/
theorem G_shift (b s : ℤ) (hb : 1 ≤ b) (hs : 0 ≤ s) :
    G (b + 3) (s + 9) = shiftWord (G b s) 3 := by
  simp only [G, shiftWord, Prod.mk.injEq]
  simp only [clip]
  omega

/-- First vector in the D family of Part I. -/
def D1 (b i e : ℤ) : Palabra :=
  (b - 6 - 3 * i, b - 4 - 2 * i + e, b - 1 - i, b, b)

/-- Second vector in the D family of Part I. -/
def D2 (b i e : ℤ) : Palabra :=
  (b - 5 - 3 * i, b - 4 - 2 * i + e, b - 2 - i, b, b)

def E1 (b i : ℤ) : Palabra :=
  (b - 6 - 2 * i, b - 2 - i, b, b, b)

def E2 (b i : ℤ) : Palabra :=
  (b - 5 - 2 * i, b - 3 - i, b, b, b)

def F1 (b x : ℤ) : Palabra := (x, b - 1, b, b, b)

def F3 (b : ℤ) : Palabra := (b - 3, b - 2, b, b, b)

/-- Every non-G D, E and F vector translates as stated in the
region-by-region proof. -/
theorem DE_shift (b i e : ℤ) :
    D1 (b + 3) i e = shiftWord (D1 b i e) 3 ∧
    D2 (b + 3) i e = shiftWord (D2 b i e) 3 ∧
    E1 (b + 3) i = shiftWord (E1 b i) 3 ∧
    E2 (b + 3) i = shiftWord (E2 b i) 3 := by
  simp only [D1, D2, E1, E2, shiftWord, Prod.mk.injEq]
  simp; omega

theorem F_shift (b x : ℤ) :
    F1 (b + 3) (x + 3) = shiftWord (F1 b x) 3 ∧
    F3 (b + 3) = shiftWord (F3 b) 3 := by
  simp only [F1, F3, shiftWord, Prod.mk.injEq]
  simp; omega

/-- New D indices after b ↦ b+3 are too wide to occur in a
section of slope θ once b > 4θ+1. -/
theorem D_new_span (b i : ℤ) (hold : b - 5 < 3 * i) :
    b + 3 - (b + 3 - 6 - 3 * i) ≥ b + 1 := by
  omega

theorem E_new_span (b i : ℤ) (hold : b - 5 < 2 * i) :
    b + 3 - (b + 3 - 6 - 2 * i) ≥ b + 2 := by
  omega

theorem F_new_span (b x : ℤ) (hx : -1 ≤ x) (hx1 : x ≤ 1) :
    b + 3 - x ≥ b + 2 := by
  omega

/-- A realised O2 on the upper branch is unclipped at the first
coordinate and clipped above in the other four. -/
theorem O2_upper_form (b s : ℤ) (hb : 1 ≤ b)
    (hs0 : 2 * b + 1 ≤ s) (hs1 : s ≤ 3 * b) :
    O2 b s = (s - 2 * b - 2, b, b, b, b) := by
  simp only [O2, clip, Prod.mk.injEq]
  omega

/-- O2 upper-branch translation, including clipping. -/
theorem O2_shift (b s : ℤ) (hb : 1 ≤ b)
    (hs0 : 2 * b + 1 ≤ s) (hs1 : s ≤ 3 * b) :
    O2 (b + 3) (s + 9) = shiftWord (O2 b s) 3 := by
  rw [O2_upper_form b s hb hs0 hs1]
  rw [O2_upper_form (b + 3) (s + 9) (by omega) (by omega) (by omega)]
  simp only [shiftWord, Prod.mk.injEq]
  simp; omega

/-- The integer residue coefficient in the proposed exact profile. -/
def epsilon (r : ℕ) : ℝ :=
  if r = 0 then 0 else if r = 1 then 1 else 5

/-- The limiting profile of Part III, on positive slopes. -/
noncomputable def F2 (θ : ℝ) : ℝ :=
  if θ ≤ 1 / 4 then 2 * θ
  else if θ ≤ 1 / 3 then 6 * θ - 1
  else if θ ≤ 1 / 2 then 3 - 6 * θ
  else if θ ≤ 2 / 3 then 2 * θ - 1
  else if θ ≤ 3 / 4 then 5 / 3 - 2 * θ
  else if θ ≤ 1 then (2 / 3) * (1 - θ)
  else 0

/-- Boundary correction of Part III, restricted to 0 < θ ≤ 1. -/
noncomputable def kappa (θ : ℝ) : ℝ :=
  if θ ≤ 1 / 3 then θ
  else if θ ≤ 1 / 2 then 4 * θ - 1
  else if θ ≤ 3 / 4 then 1
  else 4 * (1 - θ)

/-- Residue correction of Part III, restricted to 0 < θ ≤ 1. -/
noncomputable def delta (θ : ℝ) : ℝ :=
  if θ ≤ 2 / 3 then 0
  else if θ ≤ 3 / 4 then 3 * θ - 2
  else 1 - θ

/-- On the stated domain the residue correction has exactly the
support asserted in the paper. -/
theorem delta_pos_iff (θ : ℝ) :
    0 < delta θ ↔ 2 / 3 < θ ∧ θ < 1 := by
  unfold delta
  split_ifs <;> constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    linarith
  · intro h
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    linarith
  · intro h
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    linarith

/-- The explicit functions reproduce the independently formalized
peak lengths and vanish on the diagonal correction. -/
theorem control_peak_values :
    F2 (1 / 3) = 1 ∧ F2 (2 / 3) = 1 / 3 ∧
    kappa (1 / 3) = 1 / 3 ∧ kappa (2 / 3) = 1 ∧
    delta (1 / 3) = 0 ∧ delta (2 / 3) = 0 ∧
    F2 1 = 0 ∧ kappa 1 = 0 := by
  norm_num [F2, kappa, delta]

/-- A sequence constant under shifts by three is constant on each
residue class above its lower bound. -/
theorem stable_residue (f : ℕ → ℝ) (N n m : ℕ)
    (hstep : ∀ k, N ≤ k → f (k + 3) = f k)
    (hn : N ≤ n) (hm : N ≤ m) (hmod : n % 3 = m % 3) :
    f n = f m := by
  have aux : ∀ k, N ≤ k → f k = f (N + (k - N) % 3) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        by_cases hsmall : k < N + 3
        · have heq : k = N + (k - N) % 3 := by omega
          conv_lhs => rw [heq]
        · have hprev : N ≤ k - 3 := by omega
          have hlt : k - 3 < k := by omega
          have heq : k - 3 + 3 = k := by omega
          have hrem : (k - 3 - N) % 3 = (k - N) % 3 := by omega
          calc
            f k = f ((k - 3) + 3) := by congr 1; omega
            _ = f (k - 3) := hstep (k - 3) hprev
            _ = f (N + (k - 3 - N) % 3) := ih (k - 3) hlt hprev
            _ = f (N + (k - N) % 3) := by rw [hrem]
  have hrem : (n - N) % 3 = (m - N) % 3 := by omega
  rw [aux n hn, aux m hm, hrem]

/-- Once the exact three-step law and one base section in each
residue are known, every section above the threshold has the
claimed profile. This is a conditional algebraic bridge. -/
theorem profile_from_three_bases
    (L : ℕ → ℝ) (N b : ℕ) (F κ δ : ℝ)
    (hN : N ≤ 30)
    (hstep : ∀ k, N ≤ k → L (k + 3) - L k = 3 * F)
    (hbase : ∀ r : ℕ, r < 3 →
      L (30 + r) - ((30 + r : ℕ) : ℝ) * F =
        κ + epsilon r / 3 * δ)
    (hb : N ≤ b) :
    L b = (b : ℝ) * F + κ + epsilon (b % 3) / 3 * δ := by
  let f : ℕ → ℝ := fun k => L k - (k : ℝ) * F
  have hf : ∀ k, N ≤ k → f (k + 3) = f k := by
    intro k hk
    dsimp [f]
    have hs := hstep k hk
    push_cast
    linarith
  let r := b % 3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have hbaseN : N ≤ 30 + r := by omega
  have hmod : b % 3 = (30 + r) % 3 := by
    dsimp [r]
    omega
  have hsame := stable_residue f N b (30 + r) hf hb hbaseN hmod
  have hbr := hbase r hr
  dsimp [f] at hsame
  dsimp [r] at hbr ⊢
  linarith

/-- The exact profile formula, conditional on the geometric
three-step law and the three direct finite-section identities.
The named hypotheses are still being formalized. -/
theorem exact_profile_conditional
    (L : ℕ → ℝ → ℝ) (θ : ℝ) (N b : ℕ)
    (_hθ : 0 < θ) (_hθ1 : θ ≤ 1)
    (hN : N ≤ 30)
    (hstep : ∀ k, N ≤ k →
      L (k + 3) θ - L k θ = 3 * F2 θ)
    (hbase : ∀ r : ℕ, r < 3 →
      L (30 + r) θ - ((30 + r : ℕ) : ℝ) * F2 θ =
        kappa θ + epsilon r / 3 * delta θ)
    (hb : N ≤ b) :
    L b θ = (b : ℝ) * F2 θ + kappa θ +
      epsilon (b % 3) / 3 * delta θ := by
  exact profile_from_three_bases (fun k => L k θ) N b
    (F2 θ) (kappa θ) (delta θ) hN hstep hbase hb


/-! ### BASE_54: the 54 finite-section identities (Theorem `thm:exact`, b = 30, 31, 32)

The classification of Part I enters as the named hypothesis `hcl` of `base_54`, as in
`CaballeroPeaks.picos_condicional`. -/

section BaseKappa

open MeasureTheory

/-- Word of the cell at `(Λ, θ)`: `c_h = clip ⌊Λ + hθ⌋`, `h = -2, …, 2`. -/
noncomputable def cellWord (b : ℤ) (Λ θ : ℝ) : Palabra :=
  (clip b ⌊Λ + ((-2 : ℤ) : ℝ) * θ⌋, clip b ⌊Λ + ((-1 : ℤ) : ℝ) * θ⌋, clip b ⌊Λ + ((0 : ℤ) : ℝ) * θ⌋,
   clip b ⌊Λ + ((1 : ℤ) : ℝ) * θ⌋, clip b ⌊Λ + ((2 : ℤ) : ℝ) * θ⌋)

/-- Integer cell word on the grid `θ = p/q`, `Λ ∈ (m/q, (m+1)/q)`. -/
def zWord (b : ℤ) (p q m : ℤ) : Palabra :=
  (clip b ((m + (-2) * p) / q), clip b ((m + (-1) * p) / q), clip b ((m + 0 * p) / q),
   clip b ((m + 1 * p) / q), clip b ((m + 2 * p) / q))

theorem floor_cell (p q : ℕ) (hq : 0 < q) (m h : ℤ) (Λ : ℝ)
    (h0 : (m : ℝ) / q < Λ) (h1 : Λ < ((m : ℝ) + 1) / q) :
    ⌊Λ + (h : ℝ) * ((p : ℝ) / q)⌋ = (m + h * p) / (q : ℤ) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have e1 : (m : ℝ) < Λ * q := by
    have := (div_lt_iff₀ hqpos).mp h0
    linarith
  have e2 : Λ * q < (m : ℝ) + 1 := (lt_div_iff₀ hqpos).mp h1
  set z : ℤ := (m + h * p) / (q : ℤ) with hz
  have hz1 : z * (q : ℤ) ≤ m + h * p := by
    rw [hz]; exact Int.ediv_mul_le _ (by omega)
  have hz2 : m + h * p < (z + 1) * (q : ℤ) := by
    rw [hz]
    exact Int.lt_ediv_add_one_mul_self _ hqz
  have hz1' : (z : ℝ) * q ≤ (m : ℝ) + h * p := by exact_mod_cast hz1
  have hz2'' : m + h * p + 1 ≤ (z + 1) * (q : ℤ) := Int.add_one_le_of_lt hz2
  have hz2' : (m : ℝ) + h * p + 1 ≤ ((z : ℝ) + 1) * q := by exact_mod_cast hz2''
  have eq : Λ + (h : ℝ) * ((p : ℝ) / q) = (Λ * q + h * p) / q := by
    field_simp
  rw [Int.floor_eq_iff, eq, le_div_iff₀ hqpos, div_lt_iff₀ hqpos]
  constructor <;> nlinarith

theorem cellWord_cell (b : ℤ) (p q : ℕ) (hq : 0 < q) (m : ℤ) (Λ : ℝ)
    (h0 : (m : ℝ) / q < Λ) (h1 : Λ < ((m : ℝ) + 1) / q) :
    cellWord b Λ ((p : ℝ) / q) = zWord b p q m := by
  unfold cellWord zWord
  rw [floor_cell p q hq m (-2) Λ h0 h1, floor_cell p q hq m (-1) Λ h0 h1,
    floor_cell p q hq m 0 Λ h0 h1, floor_cell p q hq m 1 Λ h0 h1, floor_cell p q hq m 2 Λ h0 h1]

/-- Section `θ = p/q` of the ambiguous set: its measure is the number of marked unit cells over `q`. -/
theorem section_volume (b p q : ℕ) (hq : 0 < q) (R : Palabra → Bool) :
    volume {Λ : ℝ | 0 ≤ Λ ∧ Λ ≤ (b : ℝ) + 2 * ((p : ℝ) / q) ∧ R (cellWord b Λ ((p : ℝ) / q)) = true} =
      (((Finset.range (b * q + 2 * p)).filter (fun m : ℕ => R (zWord b p q m) = true)).card : ENNReal)
        * ENNReal.ofReal (1 / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  set M : ℕ := b * q + 2 * p with hM
  set I : Finset ℕ := (Finset.range M).filter (fun m : ℕ => R (zWord b p q m) = true) with hI
  set s : Set ℝ := {Λ : ℝ | 0 ≤ Λ ∧ Λ ≤ (b : ℝ) + 2 * ((p : ℝ) / q) ∧ R (cellWord b Λ ((p : ℝ) / q)) = true}
    with hs
  set U : Set ℝ := ⋃ m ∈ I, Set.Ioo ((m : ℝ) / q) (((m : ℝ) + 1) / q) with hU
  set E : Set ℝ := (fun m : ℕ => (m : ℝ) / q) '' (Finset.range (M + 1) : Set ℕ) with hE
  have hMq : ((M : ℕ) : ℝ) / q = (b : ℝ) + 2 * ((p : ℝ) / q) := by
    rw [hM]; push_cast; field_simp
  have hUvol : volume U = (I.card : ENNReal) * ENNReal.ofReal (1 / (q : ℝ)) := by
    rw [hU, measure_biUnion_finset]
    · rw [Finset.sum_congr rfl (g := fun _ => ENNReal.ofReal (1 / (q : ℝ)))]
      · simp
      · intro m _
        rw [Real.volume_Ioo]
        congr 1
        field_simp
        ring
    · intro m _ m' _ hne
      simp only [Function.onFun]
      rw [Set.Ioo_disjoint_Ioo]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hlt
        have h2 : ((m : ℝ) + 1) / q ≤ (m' : ℝ) / q := by gcongr
        exact le_trans (min_le_left _ _) (le_trans h2 (le_max_right _ _))
      · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hlt
        have h2 : ((m' : ℝ) + 1) / q ≤ (m : ℝ) / q := by gcongr
        exact le_trans (min_le_right _ _) (le_trans h2 (le_max_left _ _))
    · intro m _
      exact measurableSet_Ioo
  have hUs : U ⊆ s := by
    intro Λ hΛ
    simp only [hU, Set.mem_iUnion] at hΛ
    obtain ⟨m, hm, h0, h1⟩ := hΛ
    have hmI := Finset.mem_filter.mp hm
    have hmM : m < M := Finset.mem_range.mp hmI.1
    have hmM' : (m : ℝ) + 1 ≤ M := by exact_mod_cast hmM
    refine ⟨?_, ?_, ?_⟩
    · have : (0 : ℝ) ≤ (m : ℝ) / q := by positivity
      linarith
    · rw [← hMq]
      have : ((m : ℝ) + 1) / q ≤ (M : ℝ) / q := by gcongr
      linarith
    · have := cellWord_cell (b : ℤ) p q hq (m : ℤ) Λ (by rw [Int.cast_natCast]; exact h0) (by rw [Int.cast_natCast]; exact h1)
      rw [this]
      exact hmI.2
  have hsU : s ⊆ U ∪ E := by
    intro Λ hΛ
    obtain ⟨hΛ0, hΛ1, hΛ2⟩ := hΛ
    have hLq0 : 0 ≤ Λ * q := by positivity
    have hLq1 : Λ * q ≤ M := by
      rw [← hMq] at hΛ1
      have := (le_div_iff₀ hqpos).mp hΛ1
      exact this
    set m : ℕ := ⌊Λ * q⌋₊ with hm
    have hm1 : (m : ℝ) ≤ Λ * q := Nat.floor_le hLq0
    have hm2 : Λ * q < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    by_cases heq : (m : ℝ) = Λ * q
    · right
      refine ⟨m, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_range]
        have : (m : ℝ) ≤ M := by linarith
        have : m ≤ M := by exact_mod_cast this
        omega
      · simp only
        rw [heq]; field_simp
    · left
      have hlt : (m : ℝ) < Λ * q := lt_of_le_of_ne hm1 heq
      simp only [hU, Set.mem_iUnion]
      have hmM : m < M := by
        have : (m : ℝ) < M := lt_of_lt_of_le hlt hLq1
        exact_mod_cast this
      have h0 : (m : ℝ) / q < Λ := by
        rw [div_lt_iff₀ hqpos]; linarith
      have h1 : Λ < ((m : ℝ) + 1) / q := by
        rw [lt_div_iff₀ hqpos]; linarith
      refine ⟨m, ?_, h0, h1⟩
      rw [hI, Finset.mem_filter, Finset.mem_range]
      refine ⟨hmM, ?_⟩
      have := cellWord_cell (b : ℤ) p q hq (m : ℤ) Λ (by rw [Int.cast_natCast]; exact h0) (by rw [Int.cast_natCast]; exact h1)
      rw [this] at hΛ2
      exact hΛ2
  have hE0 : volume E = 0 := by
    apply Set.Finite.measure_zero
    exact (Finset.finite_toSet _).image _
  apply le_antisymm
  · calc volume s ≤ volume (U ∪ E) := measure_mono hsU
      _ ≤ volume U + volume E := measure_union_le _ _
      _ = volume U := by rw [hE0, add_zero]
      _ = _ := hUvol
  · rw [← hUvol]
    exact measure_mono hUs

/-- Integer interval `lo, lo+1, …, lo+n-1`. -/
def irange (lo : ℤ) (n : ℕ) : List ℤ := (List.range n).map (fun i : ℕ => lo + (i : ℤ))

theorem mem_irange {lo : ℤ} {n : ℕ} {x : ℤ} : x ∈ irange lo n ↔ lo ≤ x ∧ x < lo + n := by
  unfold irange
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [List.mem_range] at ha
    omega
  · intro h
    exact ⟨(x - lo).toNat, List.mem_range.mpr (by omega), by omega⟩

def wl1 (b : ℤ) : List Palabra :=
  (irange 0 (b.toNat + 1)).flatMap (fun m1 =>
     [(-(min b (2 * m1)) - 1, -(min b m1) - 1, 0, min b m1, min b (2 * m1)),
      (-(min b (2 * m1 + 1)) - 1, -(min b m1) - 1, 0, min b m1, min b (2 * m1 + 1))])

def wl2 (b : ℤ) : List Palabra :=
  (irange 1 (3 * b).toNat).flatMap (fun s => if O1 b s ≠ O2 b s then [O1 b s, O2 b s] else [])

def wl3 (b : ℤ) : List Palabra :=
  (irange 1 (b / 2).toNat).flatMap (fun k => [(-2 * k - 1, -k, 0, k, 2 * k), (-2 * k, -k, 0, k, 2 * k - 1)])

def wl4 (b : ℤ) : List Palabra :=
  if 1 ≤ (b - 2) / 3 ∧ b = 3 * ((b - 2) / 3) + 2 then
     [(-((b - 2) / 3) - 2, -1, (b - 2) / 3, 2 * ((b - 2) / 3) + 2, b),
      (-((b - 2) / 3) - 1, -1, (b - 2) / 3, 2 * ((b - 2) / 3) + 1, b),
      (-((b - 2) / 3) - 2, -1, (b - 2) / 3 + 1, 2 * ((b - 2) / 3) + 2, b),
      (-((b - 2) / 3) - 1, 0, (b - 2) / 3, 2 * ((b - 2) / 3) + 1, b),
      (-((b - 2) / 3) - 2, 0, (b - 2) / 3 + 1, 2 * ((b - 2) / 3) + 2, b),
      (-((b - 2) / 3) - 1, 0, (b - 2) / 3 + 1, 2 * ((b - 2) / 3) + 1, b)] else []

def wl5 (b : ℤ) : List Palabra :=
  [(-b, -1, b - 1, b, b), G b b, (-b, 0, b - 1, b, b), G b (b + 1)]

def wl6 (b : ℤ) : List Palabra :=
  (irange 0 ((b - 5) / 3 + 1).toNat).flatMap (fun i => (irange 0 2).flatMap (fun e =>
     [(b - 6 - 3 * i, b - 4 - 2 * i + e, b - 1 - i, b, b),
      (b - 5 - 3 * i, b - 4 - 2 * i + e, b - 2 - i, b, b)]))

def wl7 (b : ℤ) : List Palabra :=
  (irange 0 ((b - 5) / 2 + 1).toNat).flatMap (fun i =>
     [(b - 6 - 2 * i, b - 2 - i, b, b, b), (b - 5 - 2 * i, b - 3 - i, b, b, b)])

def wl8 (b : ℤ) : List Palabra :=
  (irange (-1) (b - 1).toNat).flatMap (fun x =>
     [(x, b - 1, b, b, b), G b (2 * b + 2 + x)] ++ (if x = b - 4 then [(b - 3, b - 2, b, b, b)] else []))

/-- The list of words of Lemma 9.3 of Part I (`enLista`), as an explicit finite list. -/
def wlist (b : ℤ) : List Palabra :=
  wl1 b ++ wl2 b ++ wl3 b ++ wl4 b ++ wl5 b ++ wl6 b ++ wl7 b ++ wl8 b

theorem fam1 (b : ℤ) (hb : 0 ≤ b) (w : Palabra) :
    (∃ m1 m2 : Int, 0 ≤ m1 ∧ (m2 = 2 * m1 ∨ m2 = 2 * m1 + 1) ∧
      w = (-(min b m2) - 1, -(min b m1) - 1, 0, min b m1, min b m2)) ↔ w ∈ wl1 b := by
  simp only [wl1, List.mem_flatMap, mem_irange, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨m1, m2, h0, h2, hw⟩
    refine ⟨min m1 b, ⟨by omega, by omega⟩, ?_⟩
    rcases h2 with h2 | h2 <;> subst h2 <;> subst hw
    · left; simp only [Prod.mk.injEq, true_and]; omega
    · right; simp only [Prod.mk.injEq, true_and]; omega
  · rintro ⟨a, ⟨ha0, ha1⟩, h⟩
    rcases h with h | h
    · exact ⟨a, 2 * a, ha0, Or.inl rfl, h⟩
    · exact ⟨a, 2 * a + 1, ha0, Or.inr rfl, h⟩

theorem fam2 (b : ℤ) (hb : 0 ≤ b) (w : Palabra) :
    (∃ s : Int, 1 ≤ s ∧ s ≤ 3 * b ∧ O1 b s ≠ O2 b s ∧ (w = O1 b s ∨ w = O2 b s)) ↔ w ∈ wl2 b := by
  simp only [wl2, List.mem_flatMap, mem_irange]
  constructor
  · rintro ⟨s, h1, h2, h3, h4⟩
    refine ⟨s, ⟨h1, by omega⟩, ?_⟩
    rw [ite_eq_left h3]
    simpa using h4
  · rintro ⟨s, ⟨h1, h2⟩, h⟩
    by_cases hne : O1 b s ≠ O2 b s
    · rw [ite_eq_left hne] at h
      exact ⟨s, h1, by omega, hne, by simpa using h⟩
    · rw [ite_eq_right hne] at h
      simp at h

theorem fam3 (b : ℤ) (_hb : 0 ≤ b) (w : Palabra) :
    (∃ k : Int, 1 ≤ k ∧ 2 * k ≤ b ∧
      (w = (-2 * k - 1, -k, 0, k, 2 * k) ∨ w = (-2 * k, -k, 0, k, 2 * k - 1))) ↔ w ∈ wl3 b := by
  simp only [wl3, List.mem_flatMap, mem_irange, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    exact ⟨k, ⟨h1, by omega⟩, h3⟩
  · rintro ⟨k, ⟨h1, h2⟩, h3⟩
    exact ⟨k, h1, by omega, h3⟩

theorem fam4 (b : ℤ) (w : Palabra) :
    (∃ v : Int, 1 ≤ v ∧ b = 3 * v + 2 ∧
      (w = (-v - 2, -1, v, 2 * v + 2, b) ∨ w = (-v - 1, -1, v, 2 * v + 1, b) ∨
       w = (-v - 2, -1, v + 1, 2 * v + 2, b) ∨ w = (-v - 1, 0, v, 2 * v + 1, b) ∨
       w = (-v - 2, 0, v + 1, 2 * v + 2, b) ∨ w = (-v - 1, 0, v + 1, 2 * v + 1, b))) ↔ w ∈ wl4 b := by
  unfold wl4
  constructor
  · rintro ⟨v, h1, h2, h3⟩
    have hv : (b - 2) / 3 = v := by omega
    rw [ite_eq_left ⟨by omega, by omega⟩, hv]
    simpa [List.mem_cons] using h3
  · intro h
    by_cases hc : 1 ≤ (b - 2) / 3 ∧ b = 3 * ((b - 2) / 3) + 2
    · rw [ite_eq_left hc] at h
      refine ⟨(b - 2) / 3, hc.1, hc.2, ?_⟩
      simpa [List.mem_cons] using h
    · rw [ite_eq_right hc] at h
      simp at h

theorem fam5 (b : ℤ) (w : Palabra) :
    (w = (-b, -1, b - 1, b, b) ∨ w = G b b ∨ w = (-b, 0, b - 1, b, b) ∨ w = G b (b + 1)) ↔ w ∈ wl5 b := by
  simp [wl5, List.mem_cons]

theorem fam6 (b : ℤ) (_hb : 5 ≤ b) (w : Palabra) :
    (∃ i e : Int, 0 ≤ i ∧ 3 * i ≤ b - 5 ∧ 0 ≤ e ∧ e ≤ 1 ∧
      (w = (b - 6 - 3 * i, b - 4 - 2 * i + e, b - 1 - i, b, b) ∨
       w = (b - 5 - 3 * i, b - 4 - 2 * i + e, b - 2 - i, b, b))) ↔ w ∈ wl6 b := by
  simp only [wl6, List.mem_flatMap, mem_irange, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, e, h1, h2, h3, h4, h5⟩
    exact ⟨i, ⟨h1, by omega⟩, e, ⟨h3, by omega⟩, h5⟩
  · rintro ⟨i, ⟨h1, h2⟩, e, ⟨h3, h4⟩, h5⟩
    exact ⟨i, e, h1, by omega, h3, by omega, h5⟩

theorem fam7 (b : ℤ) (_hb : 5 ≤ b) (w : Palabra) :
    (∃ i : Int, 0 ≤ i ∧ 2 * i ≤ b - 5 ∧
      (w = (b - 6 - 2 * i, b - 2 - i, b, b, b) ∨ w = (b - 5 - 2 * i, b - 3 - i, b, b, b))) ↔ w ∈ wl7 b := by
  simp only [wl7, List.mem_flatMap, mem_irange, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    exact ⟨i, ⟨h1, by omega⟩, h3⟩
  · rintro ⟨i, ⟨h1, h2⟩, h3⟩
    exact ⟨i, h1, by omega, h3⟩

theorem fam8 (b : ℤ) (hb : 5 ≤ b) (w : Palabra) :
    (∃ x : Int, -1 ≤ x ∧ x ≤ b - 3 ∧
      (w = (x, b - 1, b, b, b) ∨ w = G b (2 * b + 2 + x) ∨ (x = b - 4 ∧ w = (b - 3, b - 2, b, b, b)))) ↔
      w ∈ wl8 b := by
  simp only [wl8, List.mem_flatMap, mem_irange, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨x, h1, h2, h3⟩
    refine ⟨x, ⟨h1, by omega⟩, ?_⟩
    rcases h3 with h3 | h3 | ⟨h3, h4⟩
    · exact Or.inl (Or.inl h3)
    · exact Or.inl (Or.inr h3)
    · right
      rw [ite_eq_left h3]
      simpa using h4
  · rintro ⟨x, ⟨h1, h2⟩, h3⟩
    refine ⟨x, h1, by omega, ?_⟩
    rcases h3 with (h3 | h3) | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
    · by_cases hx : x = b - 4
      · rw [ite_eq_left hx] at h3
        exact Or.inr (Or.inr ⟨hx, by simpa using h3⟩)
      · rw [ite_eq_right hx] at h3
        simp at h3

theorem enLista_iff_wlist (b : ℤ) (hb : 5 ≤ b) (w : Palabra) : enLista b w ↔ w ∈ wlist b := by
  unfold enLista wlist
  rw [fam1 b (by omega), fam2 b (by omega), fam3 b (by omega), fam4, fam5, fam6 b hb, fam7 b hb, fam8 b hb]
  simp only [List.mem_append]
  tauto


/-- Injective numeric code of a word whose coordinates lie in `[-64, 63]`. -/
def wcode (w : Palabra) : ℕ :=
  ((((w.1 + 64).toNat * 128 + (w.2.1 + 64).toNat) * 128 + (w.2.2.1 + 64).toNat) * 128
    + (w.2.2.2.1 + 64).toNat) * 128 + (w.2.2.2.2 + 64).toNat

/-- The coordinates of a word lie in `[-64, 63]`. -/
abbrev inR (w : Palabra) : Prop :=
  -64 ≤ w.1 ∧ w.1 < 64 ∧ -64 ≤ w.2.1 ∧ w.2.1 < 64 ∧ -64 ≤ w.2.2.1 ∧ w.2.2.1 < 64 ∧
  -64 ≤ w.2.2.2.1 ∧ w.2.2.2.1 < 64 ∧ -64 ≤ w.2.2.2.2 ∧ w.2.2.2.2 < 64

theorem wcode_inj (w w' : Palabra) (h : inR w) (h' : inR w') (e : wcode w = wcode w') : w = w' := by
  obtain ⟨a, b, c, d, f⟩ := w
  obtain ⟨a', b', c', d', f'⟩ := w'
  simp only [inR, wcode] at h h' e
  simp only [Prod.mk.injEq]
  omega

/-- Lookup table of the classification list, by numeric code. -/
def cset (b : ℤ) : Std.TreeSet ℕ compare := Std.TreeSet.ofList ((wlist b).map wcode) compare

/-- Decidable membership in the classification list (through the table). -/
def inTab (b : ℤ) (w : Palabra) : Bool := (cset b).contains (wcode w)

theorem inTab_iff (b : ℤ) (hb : 5 ≤ b) (hr : ∀ w ∈ wlist b, inR w) (w : Palabra) (hw : inR w) :
    inTab b w = true ↔ enLista b w := by
  rw [enLista_iff_wlist b hb]
  unfold inTab cset
  rw [Std.TreeSet.contains_ofList]
  constructor
  · intro h
    have h' : wcode w ∈ (wlist b).map wcode := by simpa using h
    obtain ⟨w', hw', e⟩ := List.mem_map.mp h'
    have := wcode_inj w' w (hr w' hw') hw e
    subst this
    exact hw'
  · intro h
    simpa using List.mem_map_of_mem (f := wcode) h

theorem cellWord_inR (b : ℤ) (hb0 : 0 ≤ b) (hb1 : b < 64) (Λ θ : ℝ) : inR (cellWord b Λ θ) := by
  unfold cellWord inR clip
  simp only
  omega

/-- The ambiguous length `L_b(θ)` of the section: the measure of the set of `Λ` in `[0, b+2θ]` whose
cell word is ambiguous (`Amb`). -/
noncomputable def secLen (Amb : ℤ → Palabra → Prop) (b : ℕ) (θ : ℝ) : ℝ :=
  (volume {Λ : ℝ | 0 ≤ Λ ∧ Λ ≤ (b : ℝ) + 2 * θ ∧ Amb (b : ℤ) (cellWord (b : ℤ) Λ θ)}).toReal

/-- Number of unit cells `(m/q, (m+1)/q)` of the section `θ = p/q` whose word is in the list. -/
def cnt (b p q : ℕ) : ℕ :=
  ((Finset.range (b * q + 2 * p)).filter (fun m : ℕ => inTab (b : ℤ) (zWord (b : ℤ) (p : ℤ) (q : ℤ) (m : ℤ)) = true)).card

theorem secLen_eq (Amb : ℤ → Palabra → Prop) (b p q : ℕ) (hq : 0 < q) (hb : 5 ≤ b) (hb2 : b < 64)
    (hr : ∀ w ∈ wlist (b : ℤ), inR w) (hcl : ∀ w, Amb (b : ℤ) w ↔ enLista (b : ℤ) w)
    (θ : ℝ) (hθ : (p : ℝ) / q = θ) :
    secLen Amb b θ = (cnt b p q : ℝ) / q := by
  subst hθ
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hset : {Λ : ℝ | 0 ≤ Λ ∧ Λ ≤ (b : ℝ) + 2 * ((p : ℝ) / q) ∧
        Amb (b : ℤ) (cellWord (b : ℤ) Λ ((p : ℝ) / q))} =
      {Λ : ℝ | 0 ≤ Λ ∧ Λ ≤ (b : ℝ) + 2 * ((p : ℝ) / q) ∧
        inTab (b : ℤ) (cellWord (b : ℤ) Λ ((p : ℝ) / q)) = true} := by
    ext Λ
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨h0, h1, (inTab_iff (b : ℤ) (by omega) hr _ (cellWord_inR _ (by omega) (by omega) _ _)).mpr
        ((hcl _).mp h2)⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨h0, h1, (hcl _).mpr ((inTab_iff (b : ℤ) (by omega) hr _
        (cellWord_inR _ (by omega) (by omega) _ _)).mp h2)⟩
  unfold secLen
  rw [hset, section_volume b p q hq (inTab (b : ℤ))]
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
  unfold cnt
  field_simp

theorem hr30 : ∀ w ∈ wlist 30, inR w := by decide +kernel
theorem hr31 : ∀ w ∈ wlist 31, inR w := by decide +kernel
theorem hr32 : ∀ w ∈ wlist 32, inR w := by decide +kernel

/-- The eighteen slopes of the finite certificate: two interior points of each Farey chamber of order four and its right endpoint. -/
noncomputable def thetaPts : List ℝ :=
  [(1 : ℝ) / 12, (1 : ℝ) / 6, (1 : ℝ) / 4, (5 : ℝ) / 18, (11 : ℝ) / 36, (1 : ℝ) / 3, (7 : ℝ) / 18, (4 : ℝ) / 9, (1 : ℝ) / 2, (5 : ℝ) / 9, (11 : ℝ) / 18, (2 : ℝ) / 3, (25 : ℝ) / 36, (13 : ℝ) / 18, (3 : ℝ) / 4, (5 : ℝ) / 6, (11 : ℝ) / 12, 1]

theorem cnt_30_1_12 : cnt 30 1 12 = 61 := by decide +kernel

theorem sec_30_1_12 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((1 : ℝ) / 12) =
      ((30 : ℕ) : ℝ) * F2 ((1 : ℝ) / 12) + kappa ((1 : ℝ) / 12) + epsilon (30 % 3) / 3 * delta ((1 : ℝ) / 12) := by
  rw [secLen_eq Amb 30 1 12 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((1 : ℝ) / 12) (by norm_num),
    cnt_30_1_12]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_1_6 : cnt 30 1 6 = 61 := by decide +kernel

theorem sec_30_1_6 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((1 : ℝ) / 6) =
      ((30 : ℕ) : ℝ) * F2 ((1 : ℝ) / 6) + kappa ((1 : ℝ) / 6) + epsilon (30 % 3) / 3 * delta ((1 : ℝ) / 6) := by
  rw [secLen_eq Amb 30 1 6 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((1 : ℝ) / 6) (by norm_num),
    cnt_30_1_6]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_1_4 : cnt 30 1 4 = 61 := by decide +kernel

theorem sec_30_1_4 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((1 : ℝ) / 4) =
      ((30 : ℕ) : ℝ) * F2 ((1 : ℝ) / 4) + kappa ((1 : ℝ) / 4) + epsilon (30 % 3) / 3 * delta ((1 : ℝ) / 4) := by
  rw [secLen_eq Amb 30 1 4 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((1 : ℝ) / 4) (by norm_num),
    cnt_30_1_4]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_5_18 : cnt 30 5 18 = 365 := by decide +kernel

theorem sec_30_5_18 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((5 : ℝ) / 18) =
      ((30 : ℕ) : ℝ) * F2 ((5 : ℝ) / 18) + kappa ((5 : ℝ) / 18) + epsilon (30 % 3) / 3 * delta ((5 : ℝ) / 18) := by
  rw [secLen_eq Amb 30 5 18 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((5 : ℝ) / 18) (by norm_num),
    cnt_30_5_18]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_11_36 : cnt 30 11 36 = 911 := by decide +kernel

theorem sec_30_11_36 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((11 : ℝ) / 36) =
      ((30 : ℕ) : ℝ) * F2 ((11 : ℝ) / 36) + kappa ((11 : ℝ) / 36) + epsilon (30 % 3) / 3 * delta ((11 : ℝ) / 36) := by
  rw [secLen_eq Amb 30 11 36 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((11 : ℝ) / 36) (by norm_num),
    cnt_30_11_36]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_1_3 : cnt 30 1 3 = 91 := by decide +kernel

theorem sec_30_1_3 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((1 : ℝ) / 3) =
      ((30 : ℕ) : ℝ) * F2 ((1 : ℝ) / 3) + kappa ((1 : ℝ) / 3) + epsilon (30 % 3) / 3 * delta ((1 : ℝ) / 3) := by
  rw [secLen_eq Amb 30 1 3 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((1 : ℝ) / 3) (by norm_num),
    cnt_30_1_3]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_7_18 : cnt 30 7 18 = 370 := by decide +kernel

theorem sec_30_7_18 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((7 : ℝ) / 18) =
      ((30 : ℕ) : ℝ) * F2 ((7 : ℝ) / 18) + kappa ((7 : ℝ) / 18) + epsilon (30 % 3) / 3 * delta ((7 : ℝ) / 18) := by
  rw [secLen_eq Amb 30 7 18 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((7 : ℝ) / 18) (by norm_num),
    cnt_30_7_18]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_4_9 : cnt 30 4 9 = 97 := by decide +kernel

theorem sec_30_4_9 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((4 : ℝ) / 9) =
      ((30 : ℕ) : ℝ) * F2 ((4 : ℝ) / 9) + kappa ((4 : ℝ) / 9) + epsilon (30 % 3) / 3 * delta ((4 : ℝ) / 9) := by
  rw [secLen_eq Amb 30 4 9 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((4 : ℝ) / 9) (by norm_num),
    cnt_30_4_9]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_1_2 : cnt 30 1 2 = 2 := by decide +kernel

theorem sec_30_1_2 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((1 : ℝ) / 2) =
      ((30 : ℕ) : ℝ) * F2 ((1 : ℝ) / 2) + kappa ((1 : ℝ) / 2) + epsilon (30 % 3) / 3 * delta ((1 : ℝ) / 2) := by
  rw [secLen_eq Amb 30 1 2 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((1 : ℝ) / 2) (by norm_num),
    cnt_30_1_2]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_5_9 : cnt 30 5 9 = 39 := by decide +kernel

theorem sec_30_5_9 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((5 : ℝ) / 9) =
      ((30 : ℕ) : ℝ) * F2 ((5 : ℝ) / 9) + kappa ((5 : ℝ) / 9) + epsilon (30 % 3) / 3 * delta ((5 : ℝ) / 9) := by
  rw [secLen_eq Amb 30 5 9 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((5 : ℝ) / 9) (by norm_num),
    cnt_30_5_9]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_11_18 : cnt 30 11 18 = 138 := by decide +kernel

theorem sec_30_11_18 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((11 : ℝ) / 18) =
      ((30 : ℕ) : ℝ) * F2 ((11 : ℝ) / 18) + kappa ((11 : ℝ) / 18) + epsilon (30 % 3) / 3 * delta ((11 : ℝ) / 18) := by
  rw [secLen_eq Amb 30 11 18 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((11 : ℝ) / 18) (by norm_num),
    cnt_30_11_18]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_2_3 : cnt 30 2 3 = 33 := by decide +kernel

theorem sec_30_2_3 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((2 : ℝ) / 3) =
      ((30 : ℕ) : ℝ) * F2 ((2 : ℝ) / 3) + kappa ((2 : ℝ) / 3) + epsilon (30 % 3) / 3 * delta ((2 : ℝ) / 3) := by
  rw [secLen_eq Amb 30 2 3 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((2 : ℝ) / 3) (by norm_num),
    cnt_30_2_3]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_25_36 : cnt 30 25 36 = 336 := by decide +kernel

theorem sec_30_25_36 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((25 : ℝ) / 36) =
      ((30 : ℕ) : ℝ) * F2 ((25 : ℝ) / 36) + kappa ((25 : ℝ) / 36) + epsilon (30 % 3) / 3 * delta ((25 : ℝ) / 36) := by
  rw [secLen_eq Amb 30 25 36 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((25 : ℝ) / 36) (by norm_num),
    cnt_30_25_36]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_13_18 : cnt 30 13 18 = 138 := by decide +kernel

theorem sec_30_13_18 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((13 : ℝ) / 18) =
      ((30 : ℕ) : ℝ) * F2 ((13 : ℝ) / 18) + kappa ((13 : ℝ) / 18) + epsilon (30 % 3) / 3 * delta ((13 : ℝ) / 18) := by
  rw [secLen_eq Amb 30 13 18 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((13 : ℝ) / 18) (by norm_num),
    cnt_30_13_18]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_3_4 : cnt 30 3 4 = 24 := by decide +kernel

theorem sec_30_3_4 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((3 : ℝ) / 4) =
      ((30 : ℕ) : ℝ) * F2 ((3 : ℝ) / 4) + kappa ((3 : ℝ) / 4) + epsilon (30 % 3) / 3 * delta ((3 : ℝ) / 4) := by
  rw [secLen_eq Amb 30 3 4 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((3 : ℝ) / 4) (by norm_num),
    cnt_30_3_4]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_5_6 : cnt 30 5 6 = 24 := by decide +kernel

theorem sec_30_5_6 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((5 : ℝ) / 6) =
      ((30 : ℕ) : ℝ) * F2 ((5 : ℝ) / 6) + kappa ((5 : ℝ) / 6) + epsilon (30 % 3) / 3 * delta ((5 : ℝ) / 6) := by
  rw [secLen_eq Amb 30 5 6 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((5 : ℝ) / 6) (by norm_num),
    cnt_30_5_6]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_11_12 : cnt 30 11 12 = 24 := by decide +kernel

theorem sec_30_11_12 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 ((11 : ℝ) / 12) =
      ((30 : ℕ) : ℝ) * F2 ((11 : ℝ) / 12) + kappa ((11 : ℝ) / 12) + epsilon (30 % 3) / 3 * delta ((11 : ℝ) / 12) := by
  rw [secLen_eq Amb 30 11 12 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl ((11 : ℝ) / 12) (by norm_num),
    cnt_30_11_12]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_30_1_1 : cnt 30 1 1 = 0 := by decide +kernel

theorem sec_30_1_1 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((30 : ℕ) : ℤ) w ↔ enLista ((30 : ℕ) : ℤ) w) :
    secLen Amb 30 (1) =
      ((30 : ℕ) : ℝ) * F2 (1) + kappa (1) + epsilon (30 % 3) / 3 * delta (1) := by
  rw [secLen_eq Amb 30 1 1 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr30) hcl (1) (by norm_num),
    cnt_30_1_1]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_1_12 : cnt 31 1 12 = 63 := by decide +kernel

theorem sec_31_1_12 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((1 : ℝ) / 12) =
      ((31 : ℕ) : ℝ) * F2 ((1 : ℝ) / 12) + kappa ((1 : ℝ) / 12) + epsilon (31 % 3) / 3 * delta ((1 : ℝ) / 12) := by
  rw [secLen_eq Amb 31 1 12 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((1 : ℝ) / 12) (by norm_num),
    cnt_31_1_12]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_1_6 : cnt 31 1 6 = 63 := by decide +kernel

theorem sec_31_1_6 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((1 : ℝ) / 6) =
      ((31 : ℕ) : ℝ) * F2 ((1 : ℝ) / 6) + kappa ((1 : ℝ) / 6) + epsilon (31 % 3) / 3 * delta ((1 : ℝ) / 6) := by
  rw [secLen_eq Amb 31 1 6 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((1 : ℝ) / 6) (by norm_num),
    cnt_31_1_6]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_1_4 : cnt 31 1 4 = 63 := by decide +kernel

theorem sec_31_1_4 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((1 : ℝ) / 4) =
      ((31 : ℕ) : ℝ) * F2 ((1 : ℝ) / 4) + kappa ((1 : ℝ) / 4) + epsilon (31 % 3) / 3 * delta ((1 : ℝ) / 4) := by
  rw [secLen_eq Amb 31 1 4 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((1 : ℝ) / 4) (by norm_num),
    cnt_31_1_4]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_5_18 : cnt 31 5 18 = 377 := by decide +kernel

theorem sec_31_5_18 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((5 : ℝ) / 18) =
      ((31 : ℕ) : ℝ) * F2 ((5 : ℝ) / 18) + kappa ((5 : ℝ) / 18) + epsilon (31 % 3) / 3 * delta ((5 : ℝ) / 18) := by
  rw [secLen_eq Amb 31 5 18 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((5 : ℝ) / 18) (by norm_num),
    cnt_31_5_18]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_11_36 : cnt 31 11 36 = 941 := by decide +kernel

theorem sec_31_11_36 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((11 : ℝ) / 36) =
      ((31 : ℕ) : ℝ) * F2 ((11 : ℝ) / 36) + kappa ((11 : ℝ) / 36) + epsilon (31 % 3) / 3 * delta ((11 : ℝ) / 36) := by
  rw [secLen_eq Amb 31 11 36 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((11 : ℝ) / 36) (by norm_num),
    cnt_31_11_36]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_1_3 : cnt 31 1 3 = 94 := by decide +kernel

theorem sec_31_1_3 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((1 : ℝ) / 3) =
      ((31 : ℕ) : ℝ) * F2 ((1 : ℝ) / 3) + kappa ((1 : ℝ) / 3) + epsilon (31 % 3) / 3 * delta ((1 : ℝ) / 3) := by
  rw [secLen_eq Amb 31 1 3 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((1 : ℝ) / 3) (by norm_num),
    cnt_31_1_3]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_7_18 : cnt 31 7 18 = 382 := by decide +kernel

theorem sec_31_7_18 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((7 : ℝ) / 18) =
      ((31 : ℕ) : ℝ) * F2 ((7 : ℝ) / 18) + kappa ((7 : ℝ) / 18) + epsilon (31 % 3) / 3 * delta ((7 : ℝ) / 18) := by
  rw [secLen_eq Amb 31 7 18 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((7 : ℝ) / 18) (by norm_num),
    cnt_31_7_18]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_4_9 : cnt 31 4 9 = 100 := by decide +kernel

theorem sec_31_4_9 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((4 : ℝ) / 9) =
      ((31 : ℕ) : ℝ) * F2 ((4 : ℝ) / 9) + kappa ((4 : ℝ) / 9) + epsilon (31 % 3) / 3 * delta ((4 : ℝ) / 9) := by
  rw [secLen_eq Amb 31 4 9 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((4 : ℝ) / 9) (by norm_num),
    cnt_31_4_9]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_1_2 : cnt 31 1 2 = 2 := by decide +kernel

theorem sec_31_1_2 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((1 : ℝ) / 2) =
      ((31 : ℕ) : ℝ) * F2 ((1 : ℝ) / 2) + kappa ((1 : ℝ) / 2) + epsilon (31 % 3) / 3 * delta ((1 : ℝ) / 2) := by
  rw [secLen_eq Amb 31 1 2 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((1 : ℝ) / 2) (by norm_num),
    cnt_31_1_2]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_5_9 : cnt 31 5 9 = 40 := by decide +kernel

theorem sec_31_5_9 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((5 : ℝ) / 9) =
      ((31 : ℕ) : ℝ) * F2 ((5 : ℝ) / 9) + kappa ((5 : ℝ) / 9) + epsilon (31 % 3) / 3 * delta ((5 : ℝ) / 9) := by
  rw [secLen_eq Amb 31 5 9 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((5 : ℝ) / 9) (by norm_num),
    cnt_31_5_9]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_11_18 : cnt 31 11 18 = 142 := by decide +kernel

theorem sec_31_11_18 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((11 : ℝ) / 18) =
      ((31 : ℕ) : ℝ) * F2 ((11 : ℝ) / 18) + kappa ((11 : ℝ) / 18) + epsilon (31 % 3) / 3 * delta ((11 : ℝ) / 18) := by
  rw [secLen_eq Amb 31 11 18 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((11 : ℝ) / 18) (by norm_num),
    cnt_31_11_18]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_2_3 : cnt 31 2 3 = 34 := by decide +kernel

theorem sec_31_2_3 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((2 : ℝ) / 3) =
      ((31 : ℕ) : ℝ) * F2 ((2 : ℝ) / 3) + kappa ((2 : ℝ) / 3) + epsilon (31 % 3) / 3 * delta ((2 : ℝ) / 3) := by
  rw [secLen_eq Amb 31 2 3 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((2 : ℝ) / 3) (by norm_num),
    cnt_31_2_3]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_25_36 : cnt 31 25 36 = 347 := by decide +kernel

theorem sec_31_25_36 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((25 : ℝ) / 36) =
      ((31 : ℕ) : ℝ) * F2 ((25 : ℝ) / 36) + kappa ((25 : ℝ) / 36) + epsilon (31 % 3) / 3 * delta ((25 : ℝ) / 36) := by
  rw [secLen_eq Amb 31 25 36 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((25 : ℝ) / 36) (by norm_num),
    cnt_31_25_36]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_13_18 : cnt 31 13 18 = 143 := by decide +kernel

theorem sec_31_13_18 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((13 : ℝ) / 18) =
      ((31 : ℕ) : ℝ) * F2 ((13 : ℝ) / 18) + kappa ((13 : ℝ) / 18) + epsilon (31 % 3) / 3 * delta ((13 : ℝ) / 18) := by
  rw [secLen_eq Amb 31 13 18 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((13 : ℝ) / 18) (by norm_num),
    cnt_31_13_18]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_3_4 : cnt 31 3 4 = 25 := by decide +kernel

theorem sec_31_3_4 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((3 : ℝ) / 4) =
      ((31 : ℕ) : ℝ) * F2 ((3 : ℝ) / 4) + kappa ((3 : ℝ) / 4) + epsilon (31 % 3) / 3 * delta ((3 : ℝ) / 4) := by
  rw [secLen_eq Amb 31 3 4 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((3 : ℝ) / 4) (by norm_num),
    cnt_31_3_4]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_5_6 : cnt 31 5 6 = 25 := by decide +kernel

theorem sec_31_5_6 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((5 : ℝ) / 6) =
      ((31 : ℕ) : ℝ) * F2 ((5 : ℝ) / 6) + kappa ((5 : ℝ) / 6) + epsilon (31 % 3) / 3 * delta ((5 : ℝ) / 6) := by
  rw [secLen_eq Amb 31 5 6 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((5 : ℝ) / 6) (by norm_num),
    cnt_31_5_6]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_11_12 : cnt 31 11 12 = 25 := by decide +kernel

theorem sec_31_11_12 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 ((11 : ℝ) / 12) =
      ((31 : ℕ) : ℝ) * F2 ((11 : ℝ) / 12) + kappa ((11 : ℝ) / 12) + epsilon (31 % 3) / 3 * delta ((11 : ℝ) / 12) := by
  rw [secLen_eq Amb 31 11 12 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl ((11 : ℝ) / 12) (by norm_num),
    cnt_31_11_12]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_31_1_1 : cnt 31 1 1 = 0 := by decide +kernel

theorem sec_31_1_1 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((31 : ℕ) : ℤ) w ↔ enLista ((31 : ℕ) : ℤ) w) :
    secLen Amb 31 (1) =
      ((31 : ℕ) : ℝ) * F2 (1) + kappa (1) + epsilon (31 % 3) / 3 * delta (1) := by
  rw [secLen_eq Amb 31 1 1 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr31) hcl (1) (by norm_num),
    cnt_31_1_1]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_1_12 : cnt 32 1 12 = 65 := by decide +kernel

theorem sec_32_1_12 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((1 : ℝ) / 12) =
      ((32 : ℕ) : ℝ) * F2 ((1 : ℝ) / 12) + kappa ((1 : ℝ) / 12) + epsilon (32 % 3) / 3 * delta ((1 : ℝ) / 12) := by
  rw [secLen_eq Amb 32 1 12 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((1 : ℝ) / 12) (by norm_num),
    cnt_32_1_12]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_1_6 : cnt 32 1 6 = 65 := by decide +kernel

theorem sec_32_1_6 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((1 : ℝ) / 6) =
      ((32 : ℕ) : ℝ) * F2 ((1 : ℝ) / 6) + kappa ((1 : ℝ) / 6) + epsilon (32 % 3) / 3 * delta ((1 : ℝ) / 6) := by
  rw [secLen_eq Amb 32 1 6 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((1 : ℝ) / 6) (by norm_num),
    cnt_32_1_6]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_1_4 : cnt 32 1 4 = 65 := by decide +kernel

theorem sec_32_1_4 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((1 : ℝ) / 4) =
      ((32 : ℕ) : ℝ) * F2 ((1 : ℝ) / 4) + kappa ((1 : ℝ) / 4) + epsilon (32 % 3) / 3 * delta ((1 : ℝ) / 4) := by
  rw [secLen_eq Amb 32 1 4 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((1 : ℝ) / 4) (by norm_num),
    cnt_32_1_4]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_5_18 : cnt 32 5 18 = 389 := by decide +kernel

theorem sec_32_5_18 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((5 : ℝ) / 18) =
      ((32 : ℕ) : ℝ) * F2 ((5 : ℝ) / 18) + kappa ((5 : ℝ) / 18) + epsilon (32 % 3) / 3 * delta ((5 : ℝ) / 18) := by
  rw [secLen_eq Amb 32 5 18 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((5 : ℝ) / 18) (by norm_num),
    cnt_32_5_18]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_11_36 : cnt 32 11 36 = 971 := by decide +kernel

theorem sec_32_11_36 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((11 : ℝ) / 36) =
      ((32 : ℕ) : ℝ) * F2 ((11 : ℝ) / 36) + kappa ((11 : ℝ) / 36) + epsilon (32 % 3) / 3 * delta ((11 : ℝ) / 36) := by
  rw [secLen_eq Amb 32 11 36 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((11 : ℝ) / 36) (by norm_num),
    cnt_32_11_36]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_1_3 : cnt 32 1 3 = 97 := by decide +kernel

theorem sec_32_1_3 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((1 : ℝ) / 3) =
      ((32 : ℕ) : ℝ) * F2 ((1 : ℝ) / 3) + kappa ((1 : ℝ) / 3) + epsilon (32 % 3) / 3 * delta ((1 : ℝ) / 3) := by
  rw [secLen_eq Amb 32 1 3 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((1 : ℝ) / 3) (by norm_num),
    cnt_32_1_3]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_7_18 : cnt 32 7 18 = 394 := by decide +kernel

theorem sec_32_7_18 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((7 : ℝ) / 18) =
      ((32 : ℕ) : ℝ) * F2 ((7 : ℝ) / 18) + kappa ((7 : ℝ) / 18) + epsilon (32 % 3) / 3 * delta ((7 : ℝ) / 18) := by
  rw [secLen_eq Amb 32 7 18 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((7 : ℝ) / 18) (by norm_num),
    cnt_32_7_18]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_4_9 : cnt 32 4 9 = 103 := by decide +kernel

theorem sec_32_4_9 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((4 : ℝ) / 9) =
      ((32 : ℕ) : ℝ) * F2 ((4 : ℝ) / 9) + kappa ((4 : ℝ) / 9) + epsilon (32 % 3) / 3 * delta ((4 : ℝ) / 9) := by
  rw [secLen_eq Amb 32 4 9 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((4 : ℝ) / 9) (by norm_num),
    cnt_32_4_9]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_1_2 : cnt 32 1 2 = 2 := by decide +kernel

theorem sec_32_1_2 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((1 : ℝ) / 2) =
      ((32 : ℕ) : ℝ) * F2 ((1 : ℝ) / 2) + kappa ((1 : ℝ) / 2) + epsilon (32 % 3) / 3 * delta ((1 : ℝ) / 2) := by
  rw [secLen_eq Amb 32 1 2 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((1 : ℝ) / 2) (by norm_num),
    cnt_32_1_2]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_5_9 : cnt 32 5 9 = 41 := by decide +kernel

theorem sec_32_5_9 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((5 : ℝ) / 9) =
      ((32 : ℕ) : ℝ) * F2 ((5 : ℝ) / 9) + kappa ((5 : ℝ) / 9) + epsilon (32 % 3) / 3 * delta ((5 : ℝ) / 9) := by
  rw [secLen_eq Amb 32 5 9 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((5 : ℝ) / 9) (by norm_num),
    cnt_32_5_9]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_11_18 : cnt 32 11 18 = 146 := by decide +kernel

theorem sec_32_11_18 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((11 : ℝ) / 18) =
      ((32 : ℕ) : ℝ) * F2 ((11 : ℝ) / 18) + kappa ((11 : ℝ) / 18) + epsilon (32 % 3) / 3 * delta ((11 : ℝ) / 18) := by
  rw [secLen_eq Amb 32 11 18 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((11 : ℝ) / 18) (by norm_num),
    cnt_32_11_18]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_2_3 : cnt 32 2 3 = 35 := by decide +kernel

theorem sec_32_2_3 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((2 : ℝ) / 3) =
      ((32 : ℕ) : ℝ) * F2 ((2 : ℝ) / 3) + kappa ((2 : ℝ) / 3) + epsilon (32 % 3) / 3 * delta ((2 : ℝ) / 3) := by
  rw [secLen_eq Amb 32 2 3 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((2 : ℝ) / 3) (by norm_num),
    cnt_32_2_3]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_25_36 : cnt 32 25 36 = 361 := by decide +kernel

theorem sec_32_25_36 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((25 : ℝ) / 36) =
      ((32 : ℕ) : ℝ) * F2 ((25 : ℝ) / 36) + kappa ((25 : ℝ) / 36) + epsilon (32 % 3) / 3 * delta ((25 : ℝ) / 36) := by
  rw [secLen_eq Amb 32 25 36 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((25 : ℝ) / 36) (by norm_num),
    cnt_32_25_36]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_13_18 : cnt 32 13 18 = 151 := by decide +kernel

theorem sec_32_13_18 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((13 : ℝ) / 18) =
      ((32 : ℕ) : ℝ) * F2 ((13 : ℝ) / 18) + kappa ((13 : ℝ) / 18) + epsilon (32 % 3) / 3 * delta ((13 : ℝ) / 18) := by
  rw [secLen_eq Amb 32 13 18 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((13 : ℝ) / 18) (by norm_num),
    cnt_32_13_18]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_3_4 : cnt 32 3 4 = 27 := by decide +kernel

theorem sec_32_3_4 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((3 : ℝ) / 4) =
      ((32 : ℕ) : ℝ) * F2 ((3 : ℝ) / 4) + kappa ((3 : ℝ) / 4) + epsilon (32 % 3) / 3 * delta ((3 : ℝ) / 4) := by
  rw [secLen_eq Amb 32 3 4 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((3 : ℝ) / 4) (by norm_num),
    cnt_32_3_4]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_5_6 : cnt 32 5 6 = 27 := by decide +kernel

theorem sec_32_5_6 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((5 : ℝ) / 6) =
      ((32 : ℕ) : ℝ) * F2 ((5 : ℝ) / 6) + kappa ((5 : ℝ) / 6) + epsilon (32 % 3) / 3 * delta ((5 : ℝ) / 6) := by
  rw [secLen_eq Amb 32 5 6 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((5 : ℝ) / 6) (by norm_num),
    cnt_32_5_6]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_11_12 : cnt 32 11 12 = 27 := by decide +kernel

theorem sec_32_11_12 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 ((11 : ℝ) / 12) =
      ((32 : ℕ) : ℝ) * F2 ((11 : ℝ) / 12) + kappa ((11 : ℝ) / 12) + epsilon (32 % 3) / 3 * delta ((11 : ℝ) / 12) := by
  rw [secLen_eq Amb 32 11 12 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl ((11 : ℝ) / 12) (by norm_num),
    cnt_32_11_12]
  norm_num [F2, kappa, delta, epsilon]

theorem cnt_32_1_1 : cnt 32 1 1 = 0 := by decide +kernel

theorem sec_32_1_1 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ w, Amb ((32 : ℕ) : ℤ) w ↔ enLista ((32 : ℕ) : ℤ) w) :
    secLen Amb 32 (1) =
      ((32 : ℕ) : ℝ) * F2 (1) + kappa (1) + epsilon (32 % 3) / 3 * delta (1) := by
  rw [secLen_eq Amb 32 1 1 (by norm_num) (by norm_num) (by norm_num) (by simpa using hr32) hcl (1) (by norm_num),
    cnt_32_1_1]
  norm_num [F2, kappa, delta, epsilon]


/-- BASE_54. The 54 finite-section identities of Theorem `thm:exact` (Paper III): for `b = 30, 31, 32`
and each of the eighteen slopes of `thetaPts`, the ambiguous length of the section equals
`b F₂(θ) + κ(θ) + ε_{b mod 3} δ(θ) / 3`.  The classification of Part I enters, as in `picos_condicional`,
as the named hypothesis `hcl` (a word is ambiguous iff it lies in the list `enLista`), here only for the
three values of `b` used. -/
theorem base_54 (Amb : ℤ → Palabra → Prop)
    (hcl : ∀ b : ℤ, (b = 30 ∨ b = 31 ∨ b = 32) → ∀ w, Amb b w ↔ enLista b w) :
    ∀ b : ℕ, (b = 30 ∨ b = 31 ∨ b = 32) → ∀ θ ∈ thetaPts,
      secLen Amb b θ = (b : ℝ) * F2 θ + kappa θ + epsilon (b % 3) / 3 * delta θ := by
  intro b hb θ hθ
  simp only [thetaPts, List.mem_cons, List.not_mem_nil, or_false] at hθ
  rcases hb with rfl | rfl | rfl
  · have h30 := hcl ((30 : ℕ) : ℤ) (by norm_num)
    rcases hθ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sec_30_1_12 Amb h30
    · exact sec_30_1_6 Amb h30
    · exact sec_30_1_4 Amb h30
    · exact sec_30_5_18 Amb h30
    · exact sec_30_11_36 Amb h30
    · exact sec_30_1_3 Amb h30
    · exact sec_30_7_18 Amb h30
    · exact sec_30_4_9 Amb h30
    · exact sec_30_1_2 Amb h30
    · exact sec_30_5_9 Amb h30
    · exact sec_30_11_18 Amb h30
    · exact sec_30_2_3 Amb h30
    · exact sec_30_25_36 Amb h30
    · exact sec_30_13_18 Amb h30
    · exact sec_30_3_4 Amb h30
    · exact sec_30_5_6 Amb h30
    · exact sec_30_11_12 Amb h30
    · exact sec_30_1_1 Amb h30
  · have h31 := hcl ((31 : ℕ) : ℤ) (by norm_num)
    rcases hθ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sec_31_1_12 Amb h31
    · exact sec_31_1_6 Amb h31
    · exact sec_31_1_4 Amb h31
    · exact sec_31_5_18 Amb h31
    · exact sec_31_11_36 Amb h31
    · exact sec_31_1_3 Amb h31
    · exact sec_31_7_18 Amb h31
    · exact sec_31_4_9 Amb h31
    · exact sec_31_1_2 Amb h31
    · exact sec_31_5_9 Amb h31
    · exact sec_31_11_18 Amb h31
    · exact sec_31_2_3 Amb h31
    · exact sec_31_25_36 Amb h31
    · exact sec_31_13_18 Amb h31
    · exact sec_31_3_4 Amb h31
    · exact sec_31_5_6 Amb h31
    · exact sec_31_11_12 Amb h31
    · exact sec_31_1_1 Amb h31
  · have h32 := hcl ((32 : ℕ) : ℤ) (by norm_num)
    rcases hθ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sec_32_1_12 Amb h32
    · exact sec_32_1_6 Amb h32
    · exact sec_32_1_4 Amb h32
    · exact sec_32_5_18 Amb h32
    · exact sec_32_11_36 Amb h32
    · exact sec_32_1_3 Amb h32
    · exact sec_32_7_18 Amb h32
    · exact sec_32_4_9 Amb h32
    · exact sec_32_1_2 Amb h32
    · exact sec_32_5_9 Amb h32
    · exact sec_32_11_18 Amb h32
    · exact sec_32_2_3 Amb h32
    · exact sec_32_25_36 Amb h32
    · exact sec_32_13_18 Amb h32
    · exact sec_32_3_4 Amb h32
    · exact sec_32_5_6 Amb h32
    · exact sec_32_11_12 Amb h32
    · exact sec_32_1_1 Amb h32


end BaseKappa

end CaballeroExact
