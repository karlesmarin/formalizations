/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciRadical

/-!
# Ducci III: projection of realised shifts to a divisor length

If `d ∣ n`, the periodic extension of tuples of length `d` to length `n` commutes with the Ducci map
and the cyclic shift and preserves the cyclic part. Hence a relation `D^α = H^β` on the cyclic part
at length `n` restricts to `D^α = H^(β mod d)` at length `d`: the projection `β ↦ β mod d` sends the
set `B p n` of realised shifts into `B p d`.

## Main results

* `DucciIIIProjection.mem_B_proj`: for `d ∣ n`, a realised shift `β ∈ B p n` gives `β mod d ∈ B p d`
* `DucciIIIProjection.proj_image_subset`: the image of `B p n` under `β ↦ β mod d` lies in `B p d`

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; second sentence of Lemma `lem:frob`.
-/

@[expose] public section

noncomputable section
namespace DucciIIIProjection
open Papers.arxiv_2502_03345 DucciFitting DucciStride DucciRadical

variable {p d n : ℕ}

/-- Periodic extension of a length-`d` tuple to length `n`. -/
def ext [NeZero d] (y : X p d) : X p n := fun i => y ⟨i.val % d, Nat.mod_lt _ (NeZero.pos d)⟩

theorem shift_ext [NeZero d] [NeZero n] (hd : d ∣ n) (y : X p d) : shift (ext (n := n) y) = ext (shift y) := by
  funext i
  change y ⟨((i.val + 1) % n) % d, _⟩ = y ⟨((i.val % d) + 1) % d, _⟩
  congr 1
  apply Fin.ext
  change ((i.val + 1) % n) % d = ((i.val % d) + 1) % d
  rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mod (i.val % d), Nat.mod_mod, ← Nat.add_mod]

theorem map_ext [NeZero d] [NeZero n] (hd : d ∣ n) (y : X p d) : map (ext (n := n) y) = ext (map y) := by
  rw [map_eq_add_shift, shift_ext hd, map_eq_add_shift]
  rfl

theorem shift_iterate_ext [NeZero d] [NeZero n] (hd : d ∣ n) (k : ℕ) (y : X p d) :
    shift^[k] (ext (n := n) y) = ext (shift^[k] y) :=
  ((show Function.Semiconj (ext (p := p) (d := d) (n := n)) shift shift
    from fun y => (shift_ext hd y).symm).iterate_right k y).symm

theorem map_iterate_ext [NeZero d] [NeZero n] (hd : d ∣ n) (k : ℕ) (y : X p d) :
    map^[k] (ext (n := n) y) = ext (map^[k] y) :=
  ((show Function.Semiconj (ext (p := p) (d := d) (n := n)) map map
    from fun y => (map_ext hd y).symm).iterate_right k y).symm

theorem ext_mem [NeZero p] [NeZero d] [NeZero n] (hd : d ∣ n) {y : X p d} (hy : y ∈ cycleSubgroup p d) :
    ext (n := n) y ∈ cycleSubgroup p n := by
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq] at hy
  obtain ⟨k, hk, h⟩ := hy
  exact ⟨k, hk, by rw [map_iterate_ext hd, h]⟩

theorem ext_apply_of_lt [NeZero d] [NeZero n] (hd : d ∣ n) (y : X p d) (i : Fin d) :
    ext (n := n) y ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_dvd (NeZero.pos n) hd)⟩ = y i := by
  change y ⟨i.val % d, _⟩ = y i
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem ext_injective [NeZero d] [NeZero n] (hd : d ∣ n) {y z : X p d} (h : ext (n := n) y = ext (n := n) z) :
    y = z := by
  funext i
  rw [← ext_apply_of_lt hd y i, ← ext_apply_of_lt hd z i, h]

theorem shift_iterate_mod [NeZero d] (b : ℕ) (y : X p d) : shift^[b % d] y = shift^[b] y := by
  conv_rhs => rw [← Nat.mod_add_div b d, Function.iterate_add_apply, Function.iterate_mul]
  rw [Function.iterate_fixed (shift_iterate_self y)]

/-- A relation `D^α = H^β` at length `n` restricts to `D^α = H^(β mod d)` at length `d ∣ n`. -/
theorem rel_proj [NeZero p] [NeZero d] [NeZero n] (hd : d ∣ n) {a b : ℕ} (h : Rel p n a b) : Rel p d a (b % d) := by
  intro y
  apply ext_injective (n := n) hd
  have := h ⟨ext (n := n) y.val, ext_mem hd y.property⟩
  change map^[a] (ext (n := n) y.val) = shift^[b] (ext (n := n) y.val) at this
  change ext (n := n) (map^[a] y.val) = ext (n := n) (shift^[b % d] y.val)
  rw [← map_iterate_ext hd, shift_iterate_mod, ← shift_iterate_ext hd]
  exact this

/-- If `d ∣ n`, the projection `β ↦ β mod d` sends a realised shift at length `n` to a realised
shift at length `d`. -/
theorem mem_B_proj [NeZero p] [NeZero d] [NeZero n] (hd : d ∣ n) {j : Fin n} (hj : j ∈ B p n) :
    (⟨j.val % d, Nat.mod_lt _ (NeZero.pos d)⟩ : Fin d) ∈ B p d := by
  obtain ⟨a, ha, h⟩ := hj
  exact ⟨a, ha, rel_proj hd h⟩

/-- The image of `B p n` under the projection `Fin n → Fin d` (reduction modulo `d`) lies in
`B p d`. -/
theorem proj_image_subset [NeZero p] [NeZero d] [NeZero n] (hd : d ∣ n) :
    (fun j : Fin n => (⟨j.val % d, Nat.mod_lt _ (NeZero.pos d)⟩ : Fin d)) '' B p n ⊆ B p d := by
  rintro _ ⟨j, hj, rfl⟩
  exact mem_B_proj hd hj

end DucciIIIProjection
