/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Phase
public import Formalizations.Physics.GHUX.RayCubic

/-!
# Three triangles from the mixing rows

The orthogonality relations between the electron and muon rows and between distinct columns of
the three-flavour matrix are used, with nonzero Jarlskog invariant. For two common windows whose
cross product has no zeros, the number of indistinguishable pairs is counted and stability is
characterized using the moduli of the three rows.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.ThreeTests
noncomputable section
open scoped ComplexConjugate
open GHUX.Secant

variable {r s p W : R3} {z : X} {J : ℝ}

def link : Fin 3 → Fin 3 × Fin 3 := ![(2,0),(0,1),(2,1)]
def overlap (e μ : X) : X := fun j => μ j*conj (e j)
def jarlskog (e μ : X) := (overlap e μ 0 * conj (overlap e μ 1)).im
def weights (e : X) : R3 := fun i =>
  Complex.normSq (e (link i).1) * Complex.normSq (e (link i).2)
def ratios (e μ : X) : X := fun i =>
  (μ (link i).1/e (link i).1)*conj (μ (link i).2/e (link i).2)

structure Rows (e μ τ : X) : Prop where
  row : overlap e μ 0 + overlap e μ 1 + overlap e μ 2 = 0
  col : ∀ j k, j ≠ k →
    e j * conj (e k) + μ j * conj (μ k) + τ j * conj (τ k) = 0
  cp : jarlskog e μ ≠ 0

variable {e μ τ : X}

private theorem slice_real (a b c : ℂ) :
    ((c*conj a)*(a*conj b)*conj (c*conj b)).im = 0 := by
  have he : (c*conj a)*(a*conj b)*conj (c*conj b) =
      (a*conj a)*(b*conj b)*(c*conj c) := by
    rw [map_mul,starRingEnd_self_apply]
    ring
  rw [he,Complex.mul_conj,Complex.mul_conj,Complex.mul_conj]
  simp

theorem ratios_real (e μ : X) : aligned (ratios e μ) :=
  slice_real (μ 0/e 0) (μ 1/e 1) (μ 2/e 2)

private theorem link_distinct (i : Fin 3) : (link i).1 ≠ (link i).2 := by
  fin_cases i <;> decide

namespace Rows

theorem e_ne (h : Rows e μ τ) (i : Fin 3) : e i ≠ 0 := by
  have hh : ∃ j : Fin 3, i ≠ j := by
    by_cases hi : i = 0
    · exact ⟨1,by omega⟩
    exact ⟨0,hi⟩
  obtain ⟨j,hj⟩ := hh
  have hn := GHUX.Phase.oriented_edges (overlap e μ) h.row h.cp hj
  intro hi
  exact hn (by simp [overlap,hi])

theorem third (h : Rows e μ τ) : ratios e τ = -1-ratios e μ := by
  funext i
  let j := (link i).1
  let k := (link i).2
  have hs : e j*conj (e k)+μ j*conj (μ k)+τ j*conj (τ k) = 0 :=
    h.col _ _ (link_distinct i)
  have hj := h.e_ne j
  have hk : conj (e k) ≠ 0 := by simpa using h.e_ne k
  change τ j/e j*conj (τ k/e k) = -1-μ j/e j*conj (μ k/e k)
  rw [map_div₀,map_div₀]
  field_simp
  linear_combination hs

theorem areas (h : Rows e μ τ) (i : Fin 3) :
    weights e i*(ratios e μ i).im = orient (jarlskog e μ) i := by
  have hz : (↑(weights e i):ℂ)*ratios e μ i =
      overlap e μ (link i).1 * conj (overlap e μ (link i).2) := by
    let j := (link i).1
    let k := (link i).2
    have hj := h.e_ne j
    have hk : conj (e k) ≠ 0 := by simpa using h.e_ne k
    change (↑(Complex.normSq (e j)*Complex.normSq (e k)):ℂ)*(μ j/e j*conj (μ k/e k)) =
      μ j*conj (e j)*conj (μ k*conj (e k))
    rw [Complex.ofReal_mul,← Complex.mul_conj,← Complex.mul_conj,map_div₀,map_mul,
      starRingEnd_self_apply]
    field_simp
  have hh := congrArg Complex.im hz
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hh
  rw [hh]
  have hs := eq_neg_of_add_eq_zero_right h.row
  fin_cases i
  · change (overlap e μ 2*conj (overlap e μ 0)).im = jarlskog e μ
    rw [hs,jarlskog]
    simp [Complex.mul_im]
    ring
  · rfl
  · change (overlap e μ 2*conj (overlap e μ 1)).im = -jarlskog e μ
    rw [hs,jarlskog]
    simp [Complex.mul_im]
    ring

theorem coefficients (h : Rows e μ τ) : Coeff (weights e) (ratios e μ) (jarlskog e μ) where
  pos i := mul_pos (Complex.normSq_pos.mpr (h.e_ne _)) (Complex.normSq_pos.mpr (h.e_ne _))
  nz := h.cp
  area := h.areas
  mu := ratios_real _ _
  tau := by rw [← h.third]; exact ratios_real _ _

theorem first (h : Rows e μ τ) : ratios e e = 1 := by
  funext i
  simp [ratios,div_self (h.e_ne _)]

end Rows

def sides (p : R3) (e μ τ : X) (i : Fin 3) : R3 :=
  fun j => |p j| * ‖ratios e (![e,μ,τ] i) j‖

theorem three_triangles (h : Rows e μ τ) (hp : ∀ j, normal r s j ≠ 0) :
    let L := measures r s (weights e) (ratios e μ)
    let g := fun i => margin (sides (normal r s) e μ τ i)
    (collisions L).Finite ∧ (collisions L).ncard = {i | g i < 0}.ncard ∧
    (BiLip L ↔ ∀ i, 0 < g i) := by
  have he : sides (normal r s) e μ τ = legs (normal r s) (ratios e μ) := by
    funext i j
    fin_cases i
    · change |normal r s j| * ‖ratios e e j‖ = |normal r s j| * ‖(1:X) j‖
      rw [h.first]
    · rfl
    · change |normal r s j| * ‖ratios e τ j‖ = |normal r s j| * ‖(-1-ratios e μ) j‖
      rw [h.third]
  dsimp only
  rw [he]
  exact h.coefficients.three_tests hp

end
end GHUX.ThreeTests
