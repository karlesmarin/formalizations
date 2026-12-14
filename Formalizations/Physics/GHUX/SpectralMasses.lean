/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralBaseline

/-!
# Interlacing by absolute value

The exact permutation of the thirteen positions, the signs and the monotonicity of the physical
masses are proved for the whole real box. Ties of masses within a pair and minimal mass zero are
allowed.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
open GHUX.Spectral.Gap
noncomputable section

def massIndex : Fin 13 ≃ Fin 13 :=
  Equiv.ofBijective ![6,7,5,8,4,9,3,10,2,11,1,12,0] <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨by intro i j; revert i j; decide,rfl⟩

def orient (i : Fin 13) : ℝ := if i.val%2 = 0 then 1 else -1

theorem orient_sq (i : Fin 13) : orient i * orient i = 1 := by
  unfold orient
  split <;> norm_num

namespace Parameters

variable {p : Parameters}

def folded (p : Parameters) (i : Fin 13) : ℝ := orient i * p.levels (massIndex i)

theorem mass_order (hp : Box p) : Monotone p.folded := by
  rw [Fin.monotone_iff_le_succ]
  intro i
  fin_cases i
  · have h₁ : p.levels 6 ≤ (0)+1/5000 := (band hp 6).2
    have h₂ : p.levels 7 ≤ (-sigma hp 0)+1/5000 := (band hp 7).2
    change (1:ℝ)*p.levels 6 ≤ (-1:ℝ)*p.levels 7
    linarith only [h₁,h₂,(sigma_bounds hp 0).1]
  · have h₁ : (-sigma hp 0) ≤ p.levels 7 := (band hp 7).1
    have h₂ : (sigma hp 0) ≤ p.levels 5 := (band hp 5).1
    change (-1:ℝ)*p.levels 7 ≤ (1:ℝ)*p.levels 5
    linarith only [h₁,h₂]
  · have h₁ : p.levels 5 ≤ (sigma hp 0)+1/5000 := (band hp 5).2
    have h₂ : p.levels 8 ≤ (-sigma hp 1)+1/5000 := (band hp 8).2
    change (1:ℝ)*p.levels 5 ≤ (-1:ℝ)*p.levels 8
    linarith only [h₁,h₂,show (1:ℝ)/1000 < sigma hp 1 - sigma hp 0 from sigma_gap hp 0]
  · have h₁ : (-sigma hp 1) ≤ p.levels 8 := (band hp 8).1
    have h₂ : (sigma hp 1) ≤ p.levels 4 := (band hp 4).1
    change (-1:ℝ)*p.levels 8 ≤ (1:ℝ)*p.levels 4
    linarith only [h₁,h₂]
  · have h₁ : p.levels 4 ≤ (sigma hp 1)+1/5000 := (band hp 4).2
    have h₂ : p.levels 9 ≤ (-sigma hp 2)+1/5000 := (band hp 9).2
    change (1:ℝ)*p.levels 4 ≤ (-1:ℝ)*p.levels 9
    linarith only [h₁,h₂,show (1:ℝ)/1000 < sigma hp 2 - sigma hp 1 from sigma_gap hp 1]
  · have h₁ : (-sigma hp 2) ≤ p.levels 9 := (band hp 9).1
    have h₂ : (sigma hp 2) ≤ p.levels 3 := (band hp 3).1
    change (-1:ℝ)*p.levels 9 ≤ (1:ℝ)*p.levels 3
    linarith only [h₁,h₂]
  · have h₁ : p.levels 3 ≤ (sigma hp 2)+1/5000 := (band hp 3).2
    have h₂ : p.levels 10 ≤ (-sigma hp 3)+1/5000 := (band hp 10).2
    change (1:ℝ)*p.levels 3 ≤ (-1:ℝ)*p.levels 10
    linarith only [h₁,h₂,show (1:ℝ)/1000 < sigma hp 3 - sigma hp 2 from sigma_gap hp 2]
  · have h₁ : (-sigma hp 3) ≤ p.levels 10 := (band hp 10).1
    have h₂ : (sigma hp 3) ≤ p.levels 2 := (band hp 2).1
    change (-1:ℝ)*p.levels 10 ≤ (1:ℝ)*p.levels 2
    linarith only [h₁,h₂]
  · have h₁ : p.levels 2 ≤ (sigma hp 3)+1/5000 := (band hp 2).2
    have h₂ : p.levels 11 ≤ (-sigma hp 4)+1/5000 := (band hp 11).2
    change (1:ℝ)*p.levels 2 ≤ (-1:ℝ)*p.levels 11
    linarith only [h₁,h₂,show (1:ℝ)/1000 < sigma hp 4 - sigma hp 3 from sigma_gap hp 3]
  · have h₁ : (-sigma hp 4) ≤ p.levels 11 := (band hp 11).1
    have h₂ : (sigma hp 4) ≤ p.levels 1 := (band hp 1).1
    change (-1:ℝ)*p.levels 11 ≤ (1:ℝ)*p.levels 1
    linarith only [h₁,h₂]
  · have h₁ : p.levels 1 ≤ (sigma hp 4)+1/5000 := (band hp 1).2
    have h₂ : p.levels 12 ≤ (-sigma hp 5)+1/5000 := (band hp 12).2
    change (1:ℝ)*p.levels 1 ≤ (-1:ℝ)*p.levels 12
    linarith only [h₁,h₂,show (1:ℝ)/1000 < sigma hp 5 - sigma hp 4 from sigma_gap hp 4]
  · have h₁ : (-sigma hp 5) ≤ p.levels 12 := (band hp 12).1
    have h₂ : (sigma hp 5) ≤ p.levels 0 := (band hp 0).1
    change (-1:ℝ)*p.levels 12 ≤ (1:ℝ)*p.levels 0
    linarith only [h₁,h₂]

theorem folded_pos (hp : Box p) (i : Fin 13) : 0 ≤ p.folded i := by
  apply le_trans _ (mass_order hp (Fin.zero_le i))
  change 0 ≤ (1:ℝ)*p.levels 6
  rw [one_mul]
  exact (band hp 6).1

def masses (p : Parameters) (i : Fin 13) := p.f * p.folded i

theorem ordered_masses (hp : Box p) : Monotone p.masses :=
  fun _ _ h => mul_le_mul_of_nonneg_left (mass_order hp h) hp.fpos.le

theorem signed_mass (p : Parameters) (i : Fin 13) :
    orient i * p.masses i = p.f * p.levels (massIndex i) := by
  rw [masses,folded,mul_left_comm,← mul_assoc (orient i),orient_sq,one_mul]

theorem mass_abs (hp : Box p) (i : Fin 13) :
    |p.f * p.levels (massIndex i)| = p.masses i := by
  rw [← signed_mass,abs_mul,abs_of_nonneg (show 0 ≤ p.masses i from
    mul_nonneg hp.fpos.le (folded_pos hp i))]
  simp [orient,apply_ite abs]

theorem mass_bounds (hp : Box p) (i : Fin 13) : p.masses i ∈ Set.Icc (0:ℝ) 25000 := by
  rw [← mass_abs hp]
  exact ⟨abs_nonneg _,by
    rw [abs_mul,abs_of_pos hp.fpos]
    exact (mul_le_mul hp.f.2 (signed_bounds hp _).le (abs_nonneg _) (by norm_num)).trans
      (by norm_num)⟩

end Parameters
end
end GHUX.Spectral
