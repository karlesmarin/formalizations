module

public import Formalizations.Dynamics.Ducci.DucciFitting

/-!
# Successive kernel sizes and the number of tuples with a given transient time


## Results and constructions

* `DucciKernelDiff.mem_nil_of_iterate_eq_zero`
* `DucciKernelDiff.iterate_eq_zero_iff`
* `DucciKernelDiff.Q_zero`
* `DucciKernelDiff.Q_succ`
-/

@[expose] public section
noncomputable section
namespace DucciKernelDiff

open Papers.arxiv_2502_03345 DucciFitting DucciTransientComplete
open scoped Classical

variable {m n : ℕ} [NeZero m]

/-- Every tuple killed by any iterate belongs to the nilpotent factor. -/
theorem mem_nil_of_iterate_eq_zero {x : X m n} {r : ℕ} (hx : map^[r] x = 0) :
    x ∈ nil m n := by
  change proj x = 0
  have hp : Function.IsPeriodicPt map (maxPer m n) (proj x) :=
    (mem_cycleSubgroup_iff_iterate_maxPer_eq _).mp (lands x)
  have hz : Function.IsPeriodicPt map (maxPer m n) (0 : X m n) := map_iterate_zero _
  apply (hp.iterate r).eq_of_apply_eq_same (hz.iterate r) (maxPer_pos m n)
  unfold proj
  rw [← Function.iterate_add_apply, Nat.add_comm r, Function.iterate_add_apply, hx,
    map_iterate_zero, map_iterate_zero]

theorem iterate_eq_zero_iff (x : nil m n) (r : ℕ) :
    a^[r] x = 0 ↔ map^[r] x.val = 0 := by
  have h : (a^[r] x).val = map^[r] x.val := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply' a, Function.iterate_succ_apply' map]
      exact congrArg map ih
  rw [← h]
  exact Subtype.ext_iff

theorem Q_zero (m n : ℕ) [NeZero m] : Q (nil m n) a 0 = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  exact ⟨⟨0, rfl, fun s hs => (Nat.not_lt_zero s hs).elim⟩, fun y => Subtype.ext y.property.1⟩

/-- Successive kernel sizes count the tuples first killed at time `t + 1`. -/
theorem Q_succ (m n : ℕ) [NeZero m] (t : ℕ) :
    Q (nil m n) a (t + 1) =
      Nat.card {x : X m n // map^[t + 1] x = 0} -
      Nat.card {x : X m n // map^[t] x = 0} := by
  let K : ℕ → Set (X m n) := fun r => {x | map^[r] x = 0}
  have mono : Monotone K := by
    intro r s hrs x hx
    change map^[r] x = 0 at hx
    change map^[s] x = 0
    rw [← Nat.sub_add_cancel hrs, Function.iterate_add_apply, hx, map_iterate_zero]
  let e : {x : nil m n // ExactTransient a (t + 1) x} ≃ ↥(K (t + 1) \ K t) :=
    { toFun := fun x => ⟨x.val.val, (iterate_eq_zero_iff _ _).mp x.property.1,
        fun h => x.property.2 t (Nat.lt_succ_self t) ((iterate_eq_zero_iff _ _).mpr h)⟩
      invFun := fun x => ⟨⟨x.val, mem_nil_of_iterate_eq_zero (r := t + 1) x.property.1⟩,
        (iterate_eq_zero_iff _ _).mpr x.property.1, fun s hs h =>
          x.property.2 (mono (Nat.le_of_lt_succ hs) ((iterate_eq_zero_iff _ _).mp h))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Set.ncard_sdiff' (mono (Nat.le_succ t)))

end DucciKernelDiff
