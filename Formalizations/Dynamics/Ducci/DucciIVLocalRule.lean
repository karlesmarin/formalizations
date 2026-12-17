/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIVLocal

/-!
# Ducci IV: the local rule proposition, from the rank and torsion facts

The proposition of the local rule, on the definitions of `DucciIVLocal`: if `R > 0` then
`h_ℓ(d) = a`; if `T = 0` then `h_ℓ(d) = 0`; in the case `R = 0 < T` there is a unique `t ∈ Pow`
with `b = v_ℓ(k_t) > 0` and `v_ℓ(g(d)/g(d/t)) = b`, and `h_ℓ(d) = min(a, b)`. The three
branches of `h` are `h_of_R_pos`, `h_of_T_zero`, `h_of_rest`; `bt`, defined by a supremum that is
`0` when no prime qualifies, equals `b` when exactly one prime does (`bt_of_Cand`, with
`card_Cand_eq_one_iff` as the uniqueness formulation). From the three facts the paper proves by
rank arguments (`R > 0 ⇒ T > 0`; in the case `R = 0 < T`, exactly one prime in `Cand`) the whole
proposition follows (`prop_local_of_facts`). Those facts are checked by kernel evaluation for
every odd `d < 200` outside the two trivial cases and every prime `ℓ ∣ d` (`facts_below`), so the
proposition holds unconditionally in that range (`prop_local_below`).
Not formalized here: the facts for all `d`, which are the content of the proof in the paper (the
identification of `R` with a rank and of `T` with a number of characters, and the lemma on lines
of prime order); this module proves only the passage from them to the stated proposition and the
finite check. Also not formalized: that the rule gives the maximum of `v_ℓ(I_n)` (the main
theorem of the paper).

## Main results

* `DucciIVLocal.bt_of_Cand`: `bt` is `v_ℓ(k_t)` when `t` is the only qualifying prime
* `DucciIVLocal.card_Cand_eq_one_iff`: one qualifying prime is the unique existence of the paper
* `DucciIVLocal.h_of_R_pos`: `R > 0` gives `h = a`
* `DucciIVLocal.h_of_T_zero`: `T = 0` (and not `R > 0`) gives `h = 0`
* `DucciIVLocal.h_of_rest`: otherwise `h = min(a, bt)`
* `DucciIVLocal.prop_local_of_facts`: the proposition from the facts of rank and torsion
* `DucciIVLocal.facts_below`: the facts for every odd `d < 200`
* `DucciIVLocal.prop_local_below`: the proposition for every odd `d < 200`

## References

* C. Marín, *The shifts that survive. From closure at the divisors to Ducci's problem at full length*, preprint (2026), no DOI yet; Proposition the local rule.
-/

@[expose] public section

namespace DucciIVLocal

/-- The cases of `h` that the proposition does not treat: `d` prime or a product of two distinct
primes. -/
def Triv (d : ℕ) : Prop :=
  (Nat.divisors d).card = 2 ∨ ((Nat.divisors d).card = 4 ∧ (pf d).card = 2)

instance (d : ℕ) : Decidable (Triv d) := by unfold Triv; infer_instance

/-- The primes `t ∈ Pow` with `b = v_ℓ(k_t) > 0` and `v_ℓ(g(d)/g(d/t)) = b`. -/
def Cand (ℓ d : ℕ) : Finset ℕ :=
  (Pow ℓ d).filter (fun t => 0 < vl ℓ (k d t) ∧ vl ℓ (g d / g (d / t)) = vl ℓ (k d t))

theorem bt_eq_sup (ℓ d : ℕ) : bt ℓ d = (Cand ℓ d).sup (fun t => vl ℓ (k d t)) := rfl

/-- When there is exactly one such prime, `bt` is its `b`. -/
theorem bt_of_Cand {ℓ d t : ℕ} (h : Cand ℓ d = {t}) : bt ℓ d = vl ℓ (k d t) := by
  rw [bt_eq_sup, h, Finset.sup_singleton]

/-- `Cand` has one element iff the prime of the proposition exists and is unique. -/
theorem card_Cand_eq_one_iff (ℓ d : ℕ) :
    (Cand ℓ d).card = 1 ↔ ∃! t, t ∈ Pow ℓ d ∧ 0 < vl ℓ (k d t) ∧
      vl ℓ (g d / g (d / t)) = vl ℓ (k d t) := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨t, ht⟩
    have mem : t ∈ Cand ℓ d := by rw [ht]; exact Finset.mem_singleton_self t
    refine ⟨t, Finset.mem_filter.mp mem |> fun hm => ⟨hm.1, hm.2⟩, ?_⟩
    intro s hs
    have : s ∈ Cand ℓ d := Finset.mem_filter.mpr ⟨hs.1, hs.2⟩
    rw [ht] at this
    exact Finset.mem_singleton.mp this
  · rintro ⟨t, ht, hu⟩
    refine ⟨t, ?_⟩
    ext s
    simp only [Cand, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hs; exact hu s hs
    · rintro rfl; exact ht

/-- `R > 0`: `h_ℓ(d) = a`. -/
theorem h_of_R_pos {ℓ d : ℕ} (hd : ¬ Triv d) (hR : 0 < R ℓ d) : h ℓ d = vl ℓ d := by
  unfold Triv at hd
  simp only [h, hd, ↓reduceIte, hR]

/-- `R ≤ 0` and `T = 0`: `h_ℓ(d) = 0`. -/
theorem h_of_T_zero {ℓ d : ℕ} (hd : ¬ Triv d) (hR : ¬ 0 < R ℓ d) (hT : T ℓ d = 0) :
    h ℓ d = 0 := by
  unfold Triv at hd
  simp only [h, hd, ↓reduceIte, hR, hT]

/-- `R ≤ 0` and `T ≠ 0`: `h_ℓ(d) = min(a, bt)`. -/
theorem h_of_rest {ℓ d : ℕ} (hd : ¬ Triv d) (hR : ¬ 0 < R ℓ d) (hT : T ℓ d ≠ 0) :
    h ℓ d = min (vl ℓ d) (bt ℓ d) := by
  unfold Triv at hd
  simp only [h, hd, ↓reduceIte, hR, hT]

/-- The local rule proposition, from the facts of rank and torsion (`R > 0 ⇒ T > 0`, from
the rank being positive on restricting a character; and, in the case `R = 0 < T`, the existence of
the prime of the lines lemma). Under them: if `R > 0` then `h = a`; if `T = 0` then `h = 0`; in
the case `R = 0 < T` there is a unique `t ∈ Pow` with `b = v_ℓ(k_t) > 0` and
`v_ℓ(g(d)/g(d/t)) = b`, and `h = min(a, b)`. -/
theorem prop_local_of_facts {ℓ d : ℕ} (hd : ¬ Triv d)
    (hRT : 0 < R ℓ d → 0 < T ℓ d)
    (hex : R ℓ d = 0 → 0 < T ℓ d → (Cand ℓ d).card = 1) :
    (0 < R ℓ d → h ℓ d = vl ℓ d) ∧ (T ℓ d = 0 → h ℓ d = 0) ∧
    (R ℓ d = 0 → 0 < T ℓ d → ∃ t, (t ∈ Pow ℓ d ∧ 0 < vl ℓ (k d t) ∧
        vl ℓ (g d / g (d / t)) = vl ℓ (k d t)) ∧
      (∀ s, s ∈ Pow ℓ d ∧ 0 < vl ℓ (k d s) ∧ vl ℓ (g d / g (d / s)) = vl ℓ (k d s) → s = t) ∧
      h ℓ d = min (vl ℓ d) (vl ℓ (k d t))) := by
  refine ⟨fun h1 => h_of_R_pos hd h1, fun h0 => ?_, fun h0 hpos => ?_⟩
  · have : ¬ 0 < R ℓ d := fun hp => by have := hRT hp; omega
    exact h_of_T_zero hd this h0
  · have hc := hex h0 hpos
    obtain ⟨t, hct⟩ := Finset.card_eq_one.mp hc
    have hu := (card_Cand_eq_one_iff ℓ d).mp hc
    obtain ⟨t', ht', hu'⟩ := hu
    have htt : t' = t := by
      have : t ∈ Cand ℓ d := by rw [hct]; exact Finset.mem_singleton_self t
      exact (hu' t (Finset.mem_filter.mp this)).symm
    subst htt
    refine ⟨t', ht', hu', ?_⟩
    rw [h_of_rest hd (by omega) hpos.ne', bt_of_Cand hct]

/-- The facts of rank and torsion used by `prop_local_of_facts`. -/
def Facts (ℓ d : ℕ) : Prop :=
  0 ≤ R ℓ d ∧ 0 ≤ T ℓ d ∧ (0 < R ℓ d → 0 < T ℓ d) ∧
    (R ℓ d = 0 → 0 < T ℓ d → (Cand ℓ d).card = 1)

instance (ℓ d : ℕ) : Decidable (Facts ℓ d) := by unfold Facts; infer_instance

/-- The predicate checked on a range of `d`. -/
def FactsAt (d : ℕ) : Prop := d % 2 = 1 → ¬ Triv d → ∀ ℓ ∈ pf d, Facts ℓ d

instance (d : ℕ) : Decidable (FactsAt d) := by unfold FactsAt; infer_instance

set_option maxHeartbeats 8000000 in
theorem facts_100 : ∀ d ∈ Finset.range 100, FactsAt d := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem facts_125 : ∀ d ∈ Finset.Ico 100 125, FactsAt d := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem facts_150 : ∀ d ∈ Finset.Ico 125 150, FactsAt d := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem facts_175 : ∀ d ∈ Finset.Ico 150 175, FactsAt d := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem facts_200 : ∀ d ∈ Finset.Ico 175 200, FactsAt d := by decide +kernel

/-- The facts hold, by kernel evaluation, for every odd `d < 200` outside the cases of `Triv`
and every prime `ℓ ∣ d` (all three branches of the proposition occur: for instance `(9, 3)` with
`R = 0 < T`, `(45, 3)` with `T = 0` and `(63, 3)` with `R > 0`). -/
theorem facts_below : ∀ d, d < 200 → FactsAt d := by
  intro d hd
  by_cases h1 : d < 100
  · exact facts_100 d (Finset.mem_range.mpr h1)
  · by_cases h2 : d < 125
    · exact facts_125 d (Finset.mem_Ico.mpr ⟨by omega, h2⟩)
    · by_cases h3 : d < 150
      · exact facts_150 d (Finset.mem_Ico.mpr ⟨by omega, h3⟩)
      · by_cases h4 : d < 175
        · exact facts_175 d (Finset.mem_Ico.mpr ⟨by omega, h4⟩)
        · exact facts_200 d (Finset.mem_Ico.mpr ⟨by omega, hd⟩)

/-- The local rule proposition, unconditionally, for every odd `d < 200` outside `Triv` and every
prime `ℓ ∣ d`. -/
theorem prop_local_below {ℓ d : ℕ} (hd : d < 200) (hodd : d % 2 = 1) (hn : ¬ Triv d)
    (hl : ℓ ∈ pf d) :
    (0 < R ℓ d → h ℓ d = vl ℓ d) ∧ (T ℓ d = 0 → h ℓ d = 0) ∧
    (R ℓ d = 0 → 0 < T ℓ d → ∃ t, (t ∈ Pow ℓ d ∧ 0 < vl ℓ (k d t) ∧
        vl ℓ (g d / g (d / t)) = vl ℓ (k d t)) ∧
      (∀ s, s ∈ Pow ℓ d ∧ 0 < vl ℓ (k d s) ∧ vl ℓ (g d / g (d / s)) = vl ℓ (k d s) → s = t) ∧
      h ℓ d = min (vl ℓ d) (vl ℓ (k d t))) := by
  obtain ⟨_, _, h3, h4⟩ := facts_below d hd hodd hn ℓ hl
  exact prop_local_of_facts hn h3 h4

end DucciIVLocal
