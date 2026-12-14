/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Sector
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Separation of the origin and construction of cancellation weights

For a finite family of scalars without a common half-plane a null convex combination is
recovered. The strict separation is applied to the compact hull. The real weights are converted
into a nonzero vector for the construction of a channel at x=1.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Sector
open Matrix
open scoped ComplexConjugate

variable {S E I : Type*} [Fintype S] [Fintype E] [Fintype I]
variable {p : ℂ} {b : S → ℂ} {A T : Matrix S S ℂ} {F : Matrix S E ℂ}

structure Balance (b : S → ℂ) (w : S → ℝ) : Prop where
  positive : ∀ i, 0 ≤ w i
  normed : ∑ i, w i = 1
  vanishes : ∑ i, (w i:ℂ)*b i = 0

theorem balance_of_no_halfplane (hn : ¬ HalfPlane b) : ∃ w, Balance b w := by
  classical
  have hc : (0:ℂ) ∈ convexHull ℝ (Set.range b) := by
    by_contra ht
    have hs : IsClosed (convexHull ℝ (Set.range b)) :=
      ((Set.finite_range b).isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨f,u,hu,hf⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ)
      (convex_convexHull ℝ _) hs ht
    apply hn
    refine ⟨f 1,?_⟩
    intro i
    have he : f (b i) = f 1 * b i := by
      calc
        _ = f (b i • (1:ℂ)) := by rw [smul_eq_mul,mul_one]
        _ = _ := by rw [map_smul,smul_eq_mul,mul_comm]
    have hi := hu.trans (hf (b i) (subset_convexHull ℝ _ ⟨i,rfl⟩))
    rw [map_zero,he] at hi
    exact hi
  rw [convexHull_range_eq_exists_affineCombination] at hc
  obtain ⟨s,w,hp,hs,hb⟩ := hc
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hb
  refine ⟨fun i => if i ∈ s then w i else 0,?_⟩
  constructor
  · intro i
    split
    · exact hp i ‹_›
    · exact le_rfl
  · simpa [← Finset.sum_filter] using hs
  · simp only [Complex.real_smul] at hb
    simpa [apply_ite Complex.ofReal,ite_mul,← Finset.sum_filter] using hb

def weight (b : S → ℂ) (w : S → ℝ) (i : S) :=
  Real.sqrt (w i * (1 + Complex.normSq (b i)/4))

namespace Balance

theorem square {w : S → ℝ} (h : Balance b w) (i : S) :
    (weight b w i)^2 = w i * (1 + Complex.normSq (b i)/4) := by
  have hp := h.positive i
  have hn := Complex.normSq_nonneg (b i)
  exact Real.sq_sqrt (by positivity)

theorem nonzero {w : S → ℝ} (h : Balance b w) : weight b w ≠ 0 := by
  intro hz
  have hh (i : S) : w i = 0 := by
    have hi := h.square i
    rw [hz,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0)] at hi
    have hn := Complex.normSq_nonneg (b i)
    exact (mul_eq_zero.mp hi.symm).resolve_right (by positivity)
  have he := h.normed
  simp [hh] at he

end Balance

end GHUX.Sector
