/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Local slopes and attainable exponents

The starting point is the four slopes per sector of the local classification, with the phases of
the three-branch section. The boolean leptons selects the lepton sector when it is true and the
quark sector when it is false. The nonzero slopes, their squared moduli and all attainable sums,
including the parity restrictions, are checked.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Boundary
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

def slope (leptons : Bool) (i : Fin 4) : ℂ :=
  if leptons then ((Real.sqrt 2 : ℝ) : ℂ) * ![1,-1/2,-2,1/4] i
  else ((Real.sqrt 3 : ℝ) : ℂ) * ![1,-1/3,-1,1/3] i

def weight (leptons : Bool) : Fin 4 → ℤ :=
  if leptons then ![1,-1,3,-3] else ![1,-1,1,-1]

def base (leptons : Bool) : ℝ := if leptons then 2 else 3
def width (leptons : Bool) : ℤ := if leptons then 3 else 1

def valid (leptons : Bool) (g : ℕ) (m : ℤ) :=
  -(width leptons * g) ≤ m ∧ m ≤ width leptons * g ∧ m%2 = (g:ℤ)%2

theorem base_pos (l : Bool) : 0 < base l := by cases l <;> norm_num [base]

theorem slope_sq (l : Bool) (i : Fin 4) : ‖slope l i‖^2 = (base l)^(weight l i) := by
  cases l <;> fin_cases i <;>
    norm_num [slope,weight,base,norm_mul,norm_div,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Real.sq_sqrt]

theorem slope_ne (l : Bool) (i : Fin 4) : slope l i ≠ 0 := by
  intro hz
  have hp := zpow_pos (base_pos l) (weight l i)
  rw [← slope_sq,hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hp
  exact lt_irrefl _ hp

theorem lepton_floor (i : Fin 4) : 1/8 ≤ ‖slope true i‖^2 := by
  rw [slope_sq]
  fin_cases i <;> norm_num [base,weight]

private theorem append_valid {l : Bool} {g : ℕ} {m : ℤ} (h : valid l g m)
    (i : Fin 4) : valid l (g+1) (weight l i + m) := by
  cases l <;> fin_cases i <;> norm_num [valid,width,weight] at h ⊢ <;> omega

private theorem remove_valid {l : Bool} {g : ℕ} {m : ℤ} (h : valid l (g+1) m) :
    ∃ i : Fin 4, valid l g (m - weight l i) := by
  cases l
  · have hs : valid false g (m-weight false 0) ∨ valid false g (m-weight false 1) := by
      norm_num [valid,width,weight] at h ⊢
      omega
    exact hs.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  · have hs : valid true g (m-weight true 0) ∨ valid true g (m-weight true 1) ∨
        valid true g (m-weight true 2) ∨ valid true g (m-weight true 3) := by
      norm_num [valid,width,weight] at h ⊢
      omega
    rcases hs with h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩

theorem reachable (l : Bool) (g : ℕ) (m : ℤ) :
    valid l g m ↔ ∃ k : Fin g → Fin 4, ∑ i, weight l (k i) = m := by
  induction g generalizing m with
  | zero =>
    simp [valid]
    exact ⟨fun h => by omega,fun h => by omega⟩
  | succ g ih =>
    constructor
    · intro h
      obtain ⟨i,hi⟩ := remove_valid h
      obtain ⟨k,hk⟩ := (ih _).mp hi
      refine ⟨Fin.cons i k,?_⟩
      rw [Fin.sum_univ_succ]
      simp [hk]
    · rintro ⟨k,rfl⟩
      rw [Fin.sum_univ_succ]
      exact append_valid ((ih _).mpr ⟨fun j => k j.succ,rfl⟩) _

variable {ι : Type*} [Fintype ι]

theorem total_valid (l : Bool) (k : ι → Fin 4) :
    valid l (Fintype.card ι) (∑ i, weight l (k i)) := by
  apply (reachable _ _ _).mpr
  exact ⟨k ∘ (Fintype.equivFin ι).symm,Equiv.sum_comp _ (fun i => weight l (k i))⟩

theorem total_weight (l : Bool) (k : ι → Fin 4) :
    ‖∏ i, slope l (k i)‖^2 = base l ^ (∑ i, weight l (k i)) := by
  classical
  rw [norm_prod,← Finset.prod_pow]
  simp_rw [slope_sq]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,zpow_add₀ (base_pos l).ne',ih]

end GHUX.Boundary
