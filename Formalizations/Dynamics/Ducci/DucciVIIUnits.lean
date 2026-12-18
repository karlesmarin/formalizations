/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Ducci VII. Prime-to-p powers in the small cyclotomic components

This file isolates the algebraic content of the first Ducci VII draft. In a commutative
ring a value lifts here if it is killed by some positive power prime to p.
In the intended application the ring is a component modulo p squared.
The assertions use only the displayed cyclotomic equations. At level ten
the symmetric factor is 2 + φ, whereas at level five it is φ². Its square
is 5φ². Thus the simultaneous condition at 5 and 10 also tests the scalar 5.
The component calculation is separate from the CRT for the periodic module,
the identification of exceptional pairs and any question of priority.

Technical record. Codex based on GPT-6, version not exposed, effort not exposed
by the interface, Prometeox main thread. The results and their scope are stated above.
-/

@[expose] public section

namespace DucciVIIUnits

variable {M : Type*} [CommMonoid M] {p : ℕ} {a b : M}

/-- Positive prime-to-p torsion. This definition also works before bundling units. -/
def Lifts (p : ℕ) (a : M) : Prop := ∃ k : ℕ, 0 < k ∧ p.Coprime k ∧ a^k = 1

theorem lifts_one (p : ℕ) : Lifts p (1 : M) :=
  ⟨1, Nat.one_pos, Nat.coprime_one_right _, one_pow _⟩

theorem Lifts.mul (ha : Lifts p a) (hb : Lifts p b) : Lifts p (a*b) := by
  obtain ⟨i, hi, hpi, ei⟩ := ha
  obtain ⟨j, hj, hpj, ej⟩ := hb
  refine ⟨i*j, Nat.mul_pos hi hj, hpi.mul_right hpj, ?_⟩
  rw [mul_pow, pow_mul, ei, one_pow, one_mul, Nat.mul_comm, pow_mul, ej, one_pow]

theorem Lifts.pow (ha : Lifts p a) (k : ℕ) : Lifts p (a^k) := by
  obtain ⟨i, hi, hpi, ei⟩ := ha
  refine ⟨i, hi, hpi, ?_⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul, ei, one_pow]

theorem lifts_pow {k : ℕ} (hk : 0 < k) (hc : p.Coprime k) :
    Lifts p (a^k) ↔ Lifts p a := by
  constructor
  · rintro ⟨i, hi, hpi, ei⟩
    exact ⟨k*i, Nat.mul_pos hk hi, hc.mul_right hpi, by rw [pow_mul, ei]⟩
  · exact fun h => h.pow k

theorem cancel (ha : Lifts p a) : Lifts p (a*b) ↔ Lifts p b := by
  refine ⟨?_, fun hb => ha.mul hb⟩
  rintro ⟨j, hj, hpj, ej⟩
  obtain ⟨i, hi, hpi, ei⟩ := ha
  refine ⟨i*j, Nat.mul_pos hi hj, hpi.mul_right hpj, ?_⟩
  have he : (a*b)^(i*j) = 1 := by rw [Nat.mul_comm, pow_mul, ej, one_pow]
  rw [mul_pow, pow_mul, ei, one_pow, one_mul] at he
  exact he

theorem unit_of_lifts (ha : Lifts p a) : IsUnit a := by
  obtain ⟨i, hi, _, ei⟩ := ha
  apply isUnit_iff_exists_inv.mpr
  exact ⟨a^(i-1), by rw [← pow_succ', Nat.sub_add_cancel hi, ei]⟩

variable {R : Type*} [CommRing R] {w : R}

theorem three (hw : w^2 + w + 1 = 0) : 1 + w = -w^2 ∧ (1+w)^6 = 1 := by
  have he : 1 + w = -w^2 := by linear_combination hw
  have h3 : w^3 = 1 := by linear_combination (w-1) * hw
  exact ⟨he, by rw [he]; calc
    _ = (w^3)^4 := by ring
    _ = 1 := by rw [h3, one_pow]⟩

theorem four (hw : w^2 + 1 = 0) : (1+w)^2 = w*2 ∧ w^4 = 1 := by
  constructor
  · linear_combination hw
  · linear_combination (w^2-1) * hw

theorem six (hw : w^2 - w + 1 = 0) : (1+w)^2 = w*3 ∧ w^6 = 1 := by
  constructor
  · linear_combination hw
  · linear_combination (w+1) * (w^3-1) * hw

def r (w : R) := w - w^3

theorem eight (hw : w^4 + 1 = 0) :
    r w ^ 2 = 2 ∧ (1+w)^2 = w * r w * (1+r w) ∧
    (1+w)^4 = w^2 * 2 * (1+r w)^2 ∧ w^8 = 1 := by
  have e : r w ^ 2 = 2 := by
    unfold r
    linear_combination (w^2-2) * hw
  have u : (1+w)^2 = w * r w * (1+r w) := by
    calc
      _ = w * r w + w * 2 := by unfold r; linear_combination hw
      _ = w * r w + w * (r w ^ 2) := by rw [e]
      _ = _ := by ring
  refine ⟨e, u, ?_, ?_⟩
  · rw [show 4 = 2*2 by rfl, pow_mul, u, mul_pow, mul_pow, e]
  · linear_combination (w^4-1) * hw

/-- For a primitive tenth root this is the trace w + w⁻¹, in polynomial form. -/
def phi (w : R) := w - w^4

theorem ten (hw : w^4 - w^3 + w^2 - w + 1 = 0) :
    w^5 = -1 ∧ w^10 = 1 ∧ phi w ^ 2 = phi w + 1 ∧
    (1+w)^2 = w * (2+phi w) ∧ (1+w^2)^2 = w^2 * (phi w)^2 ∧
    (2+phi w)^2 = 5 * (phi w)^2 := by
  have h5 : w^5 = -1 := by linear_combination (w+1) * hw
  have he : w * phi w = 1 + w^2 := by
    unfold phi
    linear_combination -h5
  have hf : phi w ^ 2 = phi w + 1 := by
    unfold phi
    linear_combination (w^3-2) * h5 + hw
  refine ⟨h5, ?_, hf, ?_, ?_, ?_⟩
  · rw [show 10 = 5*2 by rfl, pow_mul, h5]
    ring
  · linear_combination -he
  · rw [← he, mul_pow]
  · linear_combination -4 * hf

/-- The order-five row and the order-ten row differ by one, even before lifting. -/
theorem norms (hw : w^4 - w^3 + w^2 - w + 1 = 0) :
    (1+w)*(1+w^9) = 2+phi w ∧ (1+w^2)*(1+w^8) = phi w ^ 2 ∧
    (1+w)*(1+w^9) - (1+w^2)*(1+w^8) = 1 := by
  obtain ⟨h5, h10, hf, _, h2, _⟩ := ten hw
  have e : (1+w)*(1+w^9) = 2+phi w := by
    unfold phi
    linear_combination h10 + w^4 * h5
  have e2 : (1+w^2)*(1+w^8) = phi w ^ 2 := by
    calc
      _ = (1+w^2)^2 * w^8 := by linear_combination -(1+w^2) * h10
      _ = _ := by rw [h2]; linear_combination (phi w)^2 * h10
  exact ⟨e, e2, by rw [e, e2]; linear_combination -hf⟩

theorem distinct [Nontrivial R] (hw : w^4 - w^3 + w^2 - w + 1 = 0) :
    (1+w)*(1+w^9) ≠ (1+w^2)*(1+w^8) := by
  intro he
  exact zero_ne_one ((sub_eq_zero.mpr he).symm.trans (norms hw).2.2)

theorem lifts_three (hc : p.Coprime 6) (hw : w^2 + w + 1 = 0) : Lifts p (1+w) :=
  ⟨6, by decide, hc, (three hw).2⟩

theorem lifts_four (hc : p.Coprime 4) (hw : w^2 + 1 = 0) :
    Lifts p (1+w) ↔ Lifts p (2 : R) := by
  have hw' : Lifts p w := ⟨4, by decide, hc, (four hw).2⟩
  rw [← lifts_pow (by decide : 0 < 2) (hc.coprime_dvd_right (by decide)) (a := 1+w),
    (four hw).1, cancel hw']

theorem lifts_six (hc : p.Coprime 6) (hw : w^2 - w + 1 = 0) :
    Lifts p (1+w) ↔ Lifts p (3 : R) := by
  have hw' : Lifts p w := ⟨6, by decide, hc, (six hw).2⟩
  rw [← lifts_pow (by decide : 0 < 2) (hc.coprime_dvd_right (by decide)) (a := 1+w),
    (six hw).1, cancel hw']

/-- The order-eight component, in the presence of the scalar condition from order one. -/
theorem pell (hc : p.Coprime 8) (hw : w^4 + 1 = 0) (h2 : Lifts p (2 : R)) :
    Lifts p (1+w) ↔ Lifts p (1+r w) := by
  have hw' : Lifts p w := ⟨8, by decide, hc, (eight hw).2.2.2⟩
  rw [← lifts_pow (by decide : 0 < 4) (hc.coprime_dvd_right (by decide)) (a := 1+w),
    (eight hw).2.2.1, cancel ((hw'.pow 2).mul h2),
    lifts_pow (by decide) (hc.coprime_dvd_right (by decide))]

theorem eight_criterion (hc : p.Coprime 8) (hw : w^4 + 1 = 0) :
    (Lifts p (2 : R) ∧ Lifts p (1+w^2) ∧ Lifts p (1+w)) ↔
      Lifts p (2 : R) ∧ Lifts p (1+r w) := by
  have h4 : (w^2)^2 + 1 = 0 := by rw [← pow_mul]; exact hw
  rw [lifts_four (hc.coprime_dvd_right (by decide)) h4]
  exact ⟨fun h => ⟨h.1, (pell hc hw h.1).mp h.2.2⟩,
    fun h => ⟨h.1, h.1, (pell hc hw h.1).mpr h.2⟩⟩

theorem lifts_five (hc : p.Coprime 10) (hw : w^4 - w^3 + w^2 - w + 1 = 0) :
    Lifts p (1+w^2) ↔ Lifts p (phi w) := by
  have hw' : Lifts p w := ⟨10, by decide, hc, (ten hw).2.1⟩
  rw [← lifts_pow (by decide : 0 < 2) (hc.coprime_dvd_right (by decide)) (a := 1+w^2),
    (ten hw).2.2.2.2.1, cancel (hw'.pow 2),
    lifts_pow (by decide) (hc.coprime_dvd_right (by decide))]

/-- Accounting for both components reveals the extra scalar condition at length ten. -/
theorem ten_criterion (hc : p.Coprime 10) (hw : w^4 - w^3 + w^2 - w + 1 = 0) :
    (Lifts p (1+w^2) ∧ Lifts p (1+w)) ↔ Lifts p (phi w) ∧ Lifts p (5 : R) := by
  have hw' : Lifts p w := ⟨10, by decide, hc, (ten hw).2.1⟩
  have h2 := hc.coprime_dvd_right (by decide : 2 ∣ 10)
  rw [lifts_five hc hw, ← lifts_pow (by decide : 0 < 2) h2 (a := 1+w),
    (ten hw).2.2.2.1, cancel hw', ← lifts_pow (by decide : 0 < 2) h2 (a := 2+phi w),
    (ten hw).2.2.2.2.2, mul_comm (5 : R)]
  exact ⟨fun h => ⟨h.1, (cancel (h.1.pow 2)).mp h.2⟩,
    fun h => ⟨h.1, (cancel (h.1.pow 2)).mpr h.2⟩⟩

end DucciVIIUnits
