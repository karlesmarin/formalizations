/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.ThmC

/-!
# Ducci I: closure as relations on the cyclic part

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper.
`H`-closedness and weak `H`-closedness of `ℤ_m^n` reformulated as relations `D^α = H^β` on the
cyclic part `K`.

## Main results

* `DucciI.isHClosed_iff_relation`: `ℤ_m^n` is `H`-closed iff `D^α = H` on `K` for some `α ≥ 1`
* `DucciI.isWeaklyHClosed_iff_relation`: weak `H`-closedness iff `D^α = H^β` on `K` with `β ≠ 0`
* `DucciI.relation_id_iff_maxPer_dvd`: `D^α = id` on `K` iff `maxPer ∣ α`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

variable {m n : ℕ} [NeZero m]

theorem mem_cycleSubgroup_of_mem_cycle {u v : Fin n → ZMod m} (hv : v ∈ cycle u) :
    v ∈ cycleSubgroup m n :=
  (mem_cycleAddSubgroup_iff v).mpr ⟨u, hv⟩

theorem gen_mem_cycle (m n : ℕ) [NeZero m] : gen m n ∈ cycle (gen m n) :=
  (mem_cycleSubgroup_iff_mem_cycle_self _).mp (gen_mem m n)

/-- `ℤ_m^n` is `H`-closed iff there is `α ≥ 1` with `D^α = H` on `K`. -/
theorem isHClosed_iff_relation (m n : ℕ) [NeZero m] :
    IsHClosed m n ↔ ∃ α, 0 < α ∧ ∀ v ∈ cycleSubgroup m n, (map^[α]) v = shift v := by
  constructor
  · intro h
    obtain ⟨α, hα, hstep⟩ := (isHClosedSeq_iff_exists_iterate_eq_shift (gen m n)).mp (h _)
    refine ⟨α, hα, ?_⟩
    have h1 : (map^[α]) (gen m n) = shiftZPow 1 (gen m n) := by
      rw [shiftZPow_one]; exact hstep _ (gen_mem_cycle m n)
    intro v hv
    have := ((lem_basic m n).2 α 1).mp h1 v hv
    rwa [shiftZPow_one] at this
  · rintro ⟨α, hα, hstep⟩ u
    rw [isHClosedSeq_iff_exists_iterate_eq_shift]
    exact ⟨α, hα, fun v hv => hstep v (mem_cycleSubgroup_of_mem_cycle hv)⟩

/-- `ℤ_m^n` is weakly `H`-closed iff `D^α = H^β` on `K` with `-n < β < n`, `β ≠ 0`. -/
theorem isWeaklyHClosed_iff_relation (m n : ℕ) [NeZero m] :
    IsWeaklyHClosed m n ↔ ∃ α, 0 < α ∧ ∃ β : ℤ, -(n : ℤ) < β ∧ β < n ∧ β ≠ 0 ∧
      ∀ v ∈ cycleSubgroup m n, (map^[α]) v = shiftZPow β v := by
  constructor
  · intro h
    obtain ⟨α, hα, β, hlo, hhi, hne, hstep⟩ :=
      (isWeaklyHClosedSeq_iff_exists_iterate_eq_shiftZPow (gen m n)).mp (h _)
    refine ⟨α, hα, β, hlo, hhi, hne, ?_⟩
    intro v hv
    exact ((lem_basic m n).2 α β).mp (hstep _ (gen_mem_cycle m n)) v hv
  · rintro ⟨α, hα, β, hlo, hhi, hne, hstep⟩ u
    rw [isWeaklyHClosedSeq_iff_exists_iterate_eq_shiftZPow]
    exact ⟨α, hα, β, hlo, hhi, hne, fun v hv => hstep v (mem_cycleSubgroup_of_mem_cycle hv)⟩

/-- `D^α = id` on `K` iff `maxPer ∣ α`. -/
theorem relation_id_iff_maxPer_dvd (m n : ℕ) [NeZero m] (α : ℕ) :
    (∀ v ∈ cycleSubgroup m n, (map^[α]) v = v) ↔ maxPer m n ∣ α := by
  constructor
  · intro h
    have hv := map_iterate_maxLen_mem_cycleSubgroup (basicTuple m n)
    have h1 := h _ hv
    have h2 : (map^[0 + α]) ((map^[maxLen m n]) (basicTuple m n)) =
        (map^[0]) ((map^[maxLen m n]) (basicTuple m n)) := by simpa using h1
    have h3 := per_dvd_of_iterate_eq h2
    have h4 : per ((map^[maxLen m n]) (basicTuple m n)) = maxPer m n := by
      rw [per_map_iterate]; rfl
    rwa [h4] at h3
  · rintro ⟨c, rfl⟩ v hv
    have hfix := (mem_cycleSubgroup_iff_iterate_maxPer_eq v).mp hv
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hfix c

end DucciI
