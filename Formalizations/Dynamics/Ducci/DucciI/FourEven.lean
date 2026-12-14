/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.FourExt

/-!
# Ducci I: length four, even moduli and powers of two

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper. For
even moduli `m = 2^k u` with `u` odd, the relations on the cyclic part of `ℤ_m^4` coincide with
those of `ℤ_u^4`; for powers of two the cyclic part is zero.

## Main results

* `DucciI.thm_four_even`: for `u` odd `> 1`, `m = 2^k u`: same relations and closure as for `u`
* `DucciI.cycleSubgroup_pow_two`: the cyclic part of `ℤ_{2^k}^4` is trivial

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

/-- Joint surjectivity of the CRT projections on tuples. -/
theorem castTuple_crt_surj {a b n : ℕ} [NeZero a] [NeZero b] (hc : Nat.Coprime a b)
    (x : Fin n → ZMod a) (y : Fin n → ZMod b) :
    ∃ v : Fin n → ZMod (a * b), castTuple (dvd_mul_right a b) v = x ∧
      castTuple (dvd_mul_left b a) v = y := by
  let crt := ZMod.chineseRemainder hc
  have fst_crt (c : ZMod (a * b)) : (crt c).1 = ZMod.castHom (dvd_mul_right a b) (ZMod a) c := by
    have onNat (k : ℕ) :
        (crt (k : ZMod (a * b))).1 = ZMod.castHom (dvd_mul_right a b) (ZMod a) k := by
      simp only [map_natCast]
      rfl
    simpa only [ZMod.natCast_zmod_val] using onNat c.val
  have snd_crt (c : ZMod (a * b)) : (crt c).2 = ZMod.castHom (dvd_mul_left b a) (ZMod b) c := by
    have onNat (k : ℕ) :
        (crt (k : ZMod (a * b))).2 = ZMod.castHom (dvd_mul_left b a) (ZMod b) k := by
      simp only [map_natCast]
      rfl
    simpa only [ZMod.natCast_zmod_val] using onNat c.val
  refine ⟨fun i => crt.symm (x i, y i), ?_, ?_⟩
  · funext i
    rw [castTuple_apply, ← fst_crt]
    simp
  · funext i
    rw [castTuple_apply, ← snd_crt]
    simp

/-- Even moduli: for `u` odd `> 1` and `m = 2^k u`, the relations `D^α = H^β` on `K(ℤ_m^4)` are the same as on `K(ℤ_u^4)`; likewise strong and weak closure. -/
theorem thm_four_even {u : ℕ} [NeZero u] (hu : Odd u) (k : ℕ) (α : ℕ) (β : ℤ) :
    (∀ v ∈ cycleSubgroup (2 ^ k * u) 4, (map^[α]) v = shiftZPow β v) ↔
      (∀ w ∈ cycleSubgroup u 4, (map^[α]) w = shiftZPow β w) := by
  have hc : Nat.Coprime (2 ^ k) u := Nat.Coprime.pow_left k hu.coprime_two_right.symm
  have hd2 : 2 ^ k ∣ 2 ^ k * u := dvd_mul_right _ _
  have hd1 : u ∣ 2 ^ k * u := dvd_mul_left _ _
  constructor
  · intro h w hw
    obtain ⟨v, hv2, hv1⟩ := castTuple_crt_surj hc (0 : Fin 4 → ZMod (2 ^ k)) w
    have hvK : v ∈ cycleSubgroup (2 ^ k * u) 4 := by
      apply mem_cycleSubgroup_of_iterate_eq (maxPer_pos u 4)
      apply castTuple_crt_inj hc
      · rw [← map_iterate_castTuple, hv2, map_iterate_zero]
      · rw [← map_iterate_castTuple, hv1]
        exact (mem_cycleSubgroup_iff_iterate_maxPer_eq w).mp hw
    have := h v hvK
    have h2 := congrArg (castTuple hd1) this
    rwa [← map_iterate_castTuple, ← shiftZPow_castTuple, hv1] at h2
  · intro h v hv
    apply castTuple_crt_inj hc
    · have hw2 : castTuple hd2 v = 0 := cycleSubgroup_pow_two_trivial (h := 2) _ (cast_cycle' hd2 v hv)
      rw [← map_iterate_castTuple, ← shiftZPow_castTuple, hw2, map_iterate_zero,
        shiftZPow_zero_vec]
    · rw [← map_iterate_castTuple, ← shiftZPow_castTuple]
      exact h _ (cast_cycle' hd1 v hv)

theorem cycleSubgroup_pow_two (k : ℕ) :
    cycleSubgroup (2 ^ k) 4 = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  exact (AddSubgroup.mem_bot).mpr (cycleSubgroup_pow_two_trivial (h := 2) w hw)

end DucciI
