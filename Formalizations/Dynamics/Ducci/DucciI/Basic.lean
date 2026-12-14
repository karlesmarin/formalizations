/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Stab

/-!
# Ducci I: the basic vector

The vector `g = D^N e₁`, `N = n Ω(m)`: its shifts `H^j g` generate the cyclic part `K`, and
`D^α g = H^β g` holds if and only if `D^α = H^β` on `K`.

## Main results

* `DucciI.e1`: the vector `e₁ = (1, 0, …, 0)`
* `DucciI.gen`: the basic vector `g = D^(n Ω(m)) e₁`
* `DucciI.lem_basic`: the shifts of `g` generate `K`; `D^α g = H^β g` iff `D^α = H^β` on `K`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345
open scoped ArithmeticFunction.Omega

namespace DucciI

/-- The vector `e₁ = (1, 0, …, 0)` of `ℤ_m^n`. -/
def e1 (m n : ℕ) : Fin n → ZMod m := fun i => if i.val = 0 then 1 else 0

/-- The basic vector `g = D^N e₁` with `N = n Ω(m)`. -/
noncomputable def gen (m n : ℕ) : Fin n → ZMod m := (map^[n * Ω m]) (e1 m n)

theorem shift_e1 (m n : ℕ) : shift (e1 m n) = basicTuple m n := by
  funext i
  have hi := i.isLt
  have hn : 0 < n := by omega
  rw [shift_apply_mk, e1, basicTuple_apply]
  simp only
  by_cases h : i.val + 1 = n
  · simp [h]
  · have : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    simp [h, this]

theorem basicTuple_eq_shiftZPow (m n : ℕ) : basicTuple m n = shiftZPow 1 (e1 m n) := by
  rw [shiftZPow_one, shift_e1]

theorem sum_form (m n : ℕ) (u : Fin n → ZMod m) :
    u = ∑ j : Fin n, u j • shiftZPow (-(j.val : ℤ)) (e1 m n) := by
  conv_lhs => rw [eq_sum_smul_shiftZPow_basicTuple u]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [basicTuple_eq_shiftZPow, ← shiftZPow_add]
  congr 2
  push_cast
  ring

theorem map_iterate_sum_form (m n N : ℕ) (u : Fin n → ZMod m) :
    (map^[N]) u = ∑ j : Fin n, u j • shiftZPow (-(j.val : ℤ)) ((map^[N]) (e1 m n)) := by
  conv_lhs => rw [sum_form m n u]
  rw [map_iterate_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_iterate_smul, map_iterate_shiftZPow]

theorem gen_mem (m n : ℕ) [NeZero m] : gen m n ∈ cycleSubgroup m n := by
  rw [← lem_stable_group m n, mem_imgD_iff]
  exact ⟨e1 m n, rfl⟩

/-- With `g = D^N e₁`, `N = n Ω(m)`, the shifts `H^j g` generate `K`, and for `α ≥ 0`, `β ∈ ℤ`: `D^α g = H^β g` if and only if `D^α = H^β` on `K`. -/
theorem lem_basic (m n : ℕ) [NeZero m] :
    AddSubgroup.closure (Set.range fun j : ℤ => shiftZPow j (gen m n)) = cycleSubgroup m n ∧
    ∀ (α : ℕ) (β : ℤ), (map^[α]) (gen m n) = shiftZPow β (gen m n) ↔
      ∀ v ∈ cycleSubgroup m n, (map^[α]) v = shiftZPow β v := by
  have hclos : AddSubgroup.closure (Set.range fun j : ℤ => shiftZPow j (gen m n)) =
      cycleSubgroup m n := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      exact shiftZPow_mem_cycleSubgroup (gen_mem m n) j
    · intro v hv
      rw [← lem_stable_group m n, mem_imgD_iff] at hv
      obtain ⟨u, rfl⟩ := hv
      rw [map_iterate_sum_form]
      refine AddSubgroup.sum_mem _ fun j _ => ?_
      have hmem : shiftZPow (-(j.val : ℤ)) (gen m n) ∈
          AddSubgroup.closure (Set.range fun j : ℤ => shiftZPow j (gen m n)) :=
        AddSubgroup.subset_closure ⟨_, rfl⟩
      have hc : u j = ((u j).val : ZMod m) := (ZMod.natCast_zmod_val (u j)).symm
      rw [hc, Nat.cast_smul_eq_nsmul]
      exact AddSubgroup.nsmul_mem _ hmem _
  refine ⟨hclos, fun α β => ⟨fun h => ?_, fun h => h _ (gen_mem m n)⟩⟩
  let f1 : (Fin n → ZMod m) →+ (Fin n → ZMod m) :=
    { toFun := fun v => (map^[α]) v
      map_zero' := map_iterate_zero α
      map_add' := fun a b => map_iterate_add α a b }
  let f2 : (Fin n → ZMod m) →+ (Fin n → ZMod m) :=
    { toFun := fun v => shiftZPow β v
      map_zero' := shiftZPow_zero_vec β
      map_add' := fun a b => shiftZPow_add_vec β a b }
  have hle : AddSubgroup.closure (Set.range fun j : ℤ => shiftZPow j (gen m n)) ≤
      AddMonoidHom.eqLocus f1 f2 := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    show (map^[α]) (shiftZPow j (gen m n)) = shiftZPow β (shiftZPow j (gen m n))
    rw [map_iterate_shiftZPow, h, shiftZPow_comm]
  intro v hv
  rw [← hclos] at hv
  exact hle hv

end DucciI
