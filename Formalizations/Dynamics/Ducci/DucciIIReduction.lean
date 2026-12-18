/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIVIndex
public import Formalizations.Dynamics.Ducci.DucciReductionLaw
public import Formalizations.Dynamics.Ducci.DucciSixSize
public import Formalizations.Dynamics.Ducci.DucciSixWitness

/-!
# Ducci II. Consequences of reduction and a test for first returns

With p prime, l positive and nonzero periodic part at p, scaling by p^k
identifies the shift sets at r and n = p^k r. We prove the cardinality
and index conclusions of the reduction corollary. At length six, all
powers of three have the same shift set, yet the least positive time
is 2 times the modulus. The latter is a check on the paragraph following
the corollary, not a counterexample to the corollary itself.

Technical record. Codex based on GPT-6, version not exposed, effort not exposed
by the interface, Prometeox main thread. The results and their scope are stated above.
-/

@[expose] public section

namespace DucciIIReduction

noncomputable section

open Papers.arxiv_2502_03345 DucciFitting DucciRadical DucciIVIndex DucciReturn

variable {p l k r n : ℕ} [Fact p.Prime] [NeZero r]

/-- Every realised shift has a unique preimage under scaling. -/
theorem image (hl : 1 ≤ l) (hn : n = p^k * r)
    (hx : ∃ x : cycleSubgroup p n, x.val ≠ 0) :
    ∃ f : Fin r → Fin n, Function.Injective f ∧ (∀ j, (f j).val = p^k * j.val) ∧
      B (p^l) n = f '' B (p^l) r := by
  have hp := pow_pos (Fact.out : p.Prime).pos k
  let f : Fin r → Fin n := fun j => ⟨p^k*j.val, by rw [hn]; exact Nat.mul_lt_mul_of_pos_left j.isLt hp⟩
  refine ⟨f, ?_, fun _ => rfl, ?_⟩
  · intro i j h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp (congrArg Fin.val h))
  ext j
  rw [DucciReductionLaw.reduction hl hn hx j, Set.mem_image]
  constructor
  · rintro ⟨hd, i, hi, hmem⟩
    refine ⟨i, hmem, Fin.ext ?_⟩
    change p^k * i.val = j.val
    rw [hi, Nat.mul_div_cancel' hd]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨dvd_mul_right _ _, i, (Nat.mul_div_cancel_left _ hp).symm, hi⟩

theorem cardinality (hl : 1 ≤ l) (hn : n = p^k * r)
    (hx : ∃ x : cycleSubgroup p n, x.val ≠ 0) :
    (B (p^l) n).ncard = (B (p^l) r).ncard := by
  obtain ⟨f, hf, _, he⟩ := image hl hn hx
  rw [he, Set.ncard_image_of_injective _ hf]

theorem index (hl : 1 ≤ l) (hn : n = p^k * r)
    (hx : ∃ x : cycleSubgroup p n, x.val ≠ 0) :
    I (p^l) n = p^k * I (p^l) r := by
  have hd : (B (p^l) r).ncard ∣ r := by
    obtain ⟨e, he0, her, he⟩ := exists_generator (p^l) r
    rw [ncard_B (p^l) r he0 her he]
    exact Nat.div_dvd_of_dvd her
  rw [I, I, cardinality hl hn hx, hn, Nat.mul_div_assoc _ hd]

theorem nonzero_at_three : ∃ x : cycleSubgroup 3 6, x.val ≠ 0 := by
  refine ⟨⟨DucciSixWitness.B 3, DucciSixWitness.B_mem (by decide)⟩, ?_⟩
  intro h
  have h0 := congrFun h 0
  exact one_ne_zero (show (1 : ZMod 3) = 0 from h0)

theorem first_three (hl : 0 < l) : First (3^l) 6 (2 * 3^l) (3^l) := by
  have hu : Nat.Coprime 1 6 := by decide
  obtain ⟨d, hd, _, _, h⟩ := DucciSixFirst.first 0 l 1 hu
  have he := hd rfl
  subst d
  simp only [DucciSixSize.pure l hu, pow_zero, one_mul, mul_one, mul_zero, add_zero] at h
  exact h (one_lt_pow₀ (by decide) hl.ne')

theorem shifts_three (hl : 0 < l) : B (3^l) 6 = {0, 3} :=
  DucciPureThree.classes hl (first_three hl)

theorem same_index (hl : 0 < l) : I (3^l) 6 = 3 := by
  rw [I, shifts_three hl, Set.ncard_pair (by decide : (0 : Fin 6) ≠ 3)]

/-- Concrete regression. The first time is six modulo three and eighteen modulo nine. -/
theorem radical_counterexample :
    B 3 6 = B 9 6 ∧ I 3 6 = I 9 6 ∧ First 3 6 6 3 ∧ First 9 6 18 9 ∧
    ¬ ∃ j, DucciStride.Rel 9 6 6 j := by
  have h := first_three (by decide : 0 < 2)
  refine ⟨(shifts_three (by decide : 0 < 1)).trans (shifts_three (by decide : 0 < 2)).symm,
    (same_index (by decide : 0 < 1)).trans (same_index (by decide : 0 < 2)).symm,
    first_three (by decide : 0 < 1), h, ?_⟩
  rintro ⟨j, hj⟩
  exact (by decide : ¬ 2 * 3^2 ≤ 6) (h.2.2 6 j (by decide) hj)

end

end DucciIIReduction
