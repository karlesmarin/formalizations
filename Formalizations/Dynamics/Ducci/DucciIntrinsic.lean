module

public import Formalizations.Dynamics.Ducci.DucciFitting

/-!
# Identifying transient time and eventual period in the original tuple coordinates


## Results and constructions

* `DucciIntrinsic.iterate_mem_cycleSubgroup_iff`
* `DucciIntrinsic.fst_eq_zero_iff`
* `DucciIntrinsic.a_iterate_eq_zero_iff`
* `DucciIntrinsic.len_eq_iff`
* `DucciIntrinsic.p_iterate_val`
* `DucciIntrinsic.minimalPeriod_p`
* `DucciIntrinsic.per_eq_iff`
* `DucciIntrinsic.spectrum`
-/

@[expose] public section
namespace DucciIntrinsic

open Papers.arxiv_2502_03345 DucciFitting DucciTransientComplete
open scoped Classical

variable {m n : ℕ} [NeZero m]

/-- The orbit belongs to the cycle subgroup precisely from its original entry time on. -/
theorem iterate_mem_cycleSubgroup_iff (x : X m n) (t : ℕ) :
    map^[t] x ∈ cycleSubgroup m n ↔ len x ≤ t := by
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
  constructor
  · rintro ⟨d, hd, heq⟩
    apply len_le_of_iterate_eq hd
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact heq
  · intro ht
    refine ⟨per x, per_pos x, ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_comm]
    exact map_iterate_add_per_of_ge ht

/-- The zero fibre of the nilpotent coordinate is exactly the cycle subgroup. -/
theorem fst_eq_zero_iff (x : X m n) :
    (split m n x).1 = 0 ↔ x ∈ cycleSubgroup m n := by
  rw [Subtype.ext_iff]
  change x - proj x = 0 ↔ x ∈ cycleSubgroup m n
  rw [sub_eq_zero]
  exact ⟨fun h => h.symm ▸ lands x, fun hx => (on_cycle x hx).symm⟩

/-- The entire vanishing condition, including time zero, in the original coordinates. -/
theorem a_iterate_eq_zero_iff (x : X m n) (t : ℕ) :
    a^[t] (split m n x).1 = 0 ↔ len x ≤ t := by
  rw [← iterate_mem_cycleSubgroup_iff, ← fst_eq_zero_iff,
    decomposition_iterate (split m n) map a p conjugacy t x]

/-- Minimality of the entry time is the exact killing-time condition. -/
theorem len_eq_iff (x : X m n) (t : ℕ) :
    len x = t ↔ ExactTransient a t (split m n x).1 := by
  constructor
  · rintro rfl
    exact ⟨(a_iterate_eq_zero_iff x _).mpr le_rfl,
      fun s hs h => hs.not_ge ((a_iterate_eq_zero_iff x s).mp h)⟩
  · rintro ⟨ht, hmin⟩
    exact le_antisymm ((a_iterate_eq_zero_iff x t).mp ht)
      (le_of_not_gt fun h => hmin _ h ((a_iterate_eq_zero_iff x _).mpr le_rfl))

/-- Iterating the restriction agrees with iterating the Ducci map on the ambient tuples. -/
theorem p_iterate_val (k : cycleSubgroup m n) (d : ℕ) :
    (p^[d] k).val = map^[d] k.val := by
  have h : Function.Semiconj (fun z : cycleSubgroup m n => z.val) p map := fun _ => rfl
  exact h.iterate_right d k

/-- On the cycle subgroup, the original eventual period equals the minimal period. -/
theorem minimalPeriod_p (k : cycleSubgroup m n) :
    Function.minimalPeriod p k = per k.val := by
  apply eq_of_forall_dvd
  intro d
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  change p^[d] k = k ↔ per k.val ∣ d
  rw [Subtype.ext_iff, p_iterate_val]
  have hk := (mem_cycleSubgroup_iff_len_eq_zero k.val).mp k.property
  simpa only [zero_add, Function.iterate_zero_apply] using
    (map_iterate_add_eq_iff_per_dvd (d := d) hk.le)

/-- Projection is an iterate, so it preserves the eventual period of any tuple. -/
theorem per_eq_iff (x : X m n) (d : ℕ) :
    per x = d ↔ ExactPeriod p d (split m n x).2 := by
  rw [ExactPeriod, minimalPeriod_p]
  change per x = d ↔ per (map^[T m n] x) = d
  rw [per_map_iterate]

/-- Joint spectrum of the original tuples, with no choice of splitting in the predicate. -/
theorem spectrum (m n : ℕ) [NeZero m] (t d : ℕ) :
    Nat.card {x : X m n // len x = t ∧ per x = d} =
      Q (nil m n) a t * C (cycleSubgroup m n) p d := by
  refine Eq.trans ?_ (DucciFitting.spectrum m n t d)
  unfold JointSpectrum
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x =>
    and_congr (len_eq_iff x t) (per_eq_iff x d))

end DucciIntrinsic
