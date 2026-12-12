module
public import Formalizations.Dynamics.Ducci.FormalPapers.TransitionGraphs
public import Formalizations.Dynamics.Ducci.DucciStride

/-!
# Reduction of periodic tuples, surjectivity and kernel divisibility


## Results and constructions

* `DucciReduce.cycle_cast`
* `DucciReduce.cycle_onto`
* `DucciReduce.down`
* `DucciReduce.multiple`
* `DucciReduce.cycle_multiple`
-/

@[expose] public section
noncomputable section
namespace DucciReduce
open Papers.arxiv_2502_03345 DucciFitting DucciStride

variable {q m n : ℕ} [NeZero q] [NeZero m] (hd : q ∣ m)

theorem cycle_cast (x : cycleSubgroup m n) :
    castTuple hd x.val ∈ cycleSubgroup q n := by
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
  refine ⟨_, maxPer_pos m n, ?_⟩
  rw [map_iterate_castTuple, (mem_cycleSubgroup_iff_iterate_maxPer_eq _).mp x.property]

theorem cycle_onto (y : cycleSubgroup q n) :
    ∃ x : cycleSubgroup m n, castTuple hd x.val = y.val := by
  obtain ⟨v, hv⟩ := castTuple_surjective hd y.val
  let t := maxPer q n * (maxLen m n + 1)
  have ht : maxLen m n ≤ t :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (maxPer_pos q n))
  refine ⟨⟨map^[t] v, (DucciIntrinsic.iterate_mem_cycleSubgroup_iff _ _).mpr
    ((len_le_maxLen v).trans ht)⟩, ?_⟩
  change castTuple hd (map^[t] v) = y.val
  rw [← map_iterate_castTuple, hv]
  unfold t
  rw [Function.iterate_mul]
  exact Function.IsFixedPt.iterate (show Function.IsFixedPt (map^[maxPer q n]) y.val from
    (mem_cycleSubgroup_iff_iterate_maxPer_eq _).mp y.property) _

include hd in
theorem down {a b : ℕ} (h : Rel m n a b) : Rel q n a b := by
  intro y
  obtain ⟨x, hx⟩ := cycle_onto hd y
  rw [← hx, map_iterate_castTuple, h x, ← shiftZPow_ofNat, ← shiftZPow_ofNat,
    shiftZPow_castTuple]

omit [NeZero q] in
theorem multiple (x : X m n) (hx : castTuple hd x = 0) : ∃ v : X m n, x = q • v := by
  have h (i : Fin n) : q ∣ (x i).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have eq : ZMod.castHom hd (ZMod q) (x i) = 0 := congrFun hx i
    simpa using (show ZMod.castHom hd (ZMod q) ((x i).val : ZMod m) = 0 by
      rw [ZMod.natCast_zmod_val, eq])
  refine ⟨fun i => ((x i).val / q : ℕ), ?_⟩
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (h i),
    ZMod.natCast_zmod_val]

omit [NeZero q] in
theorem cycle_multiple (x : cycleSubgroup m n) (hx : castTuple hd x.val = 0) :
    ∃ y : cycleSubgroup m n, x = q • y := by
  obtain ⟨z, hz⟩ := multiple hd x.val hx
  refine ⟨⟨proj z, lands z⟩, Subtype.ext ?_⟩
  change x.val = q • proj z
  calc
    _ = proj x.val := (on_cycle _ x.property).symm
    _ = _ := by rw [hz]; exact map_iterate_smul _ _ _

end DucciReduce
