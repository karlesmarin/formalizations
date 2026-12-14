/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.KrylovBridge
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Vanishing on the support of the matrix integral

For a measure on the positive half-axis, the vanishing of the absolutely convergent integral on a
vector forces vanishing on the whole support when the coefficients lie in one half-plane. The
proof constructs the real functionals and derives their sign, the detection of zeros and the
continuity from the matrix of the network.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Observability
open Matrix
open scoped ComplexConjugate

open GHUX.Sector GHUX.Smith MeasureTheory
open scoped ComplexOrder Matrix.Norms.Elementwise
variable {E S : Type*} [Fintype E] [Fintype S]

def evaluate (z : E → ℂ) : Matrix E E ℂ →L[ℝ] (E → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => M *ᵥ z
    map_add' := fun M N => add_mulVec M N z
    map_smul' := fun c M => smul_mulVec c M z }

def detect (p : ℂ) (z : E → ℂ) : (E → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => (p * (star z ⬝ᵥ v)).re
    map_add' := by intro v w; rw [dotProduct_add,mul_add,Complex.add_re]
    map_smul' := by intro c v; rw [dotProduct_smul,mul_smul_comm,Complex.smul_re]; rfl }

omit [Fintype S] in
theorem kernel_rank (M : Matrix E E ℂ) (N : Matrix S E ℂ)
    (he : ∀ z, M *ᵥ z = 0 ↔ N *ᵥ z = 0) : M.rank = N.rank := by
  have hk : LinearMap.ker M.mulVecLin = LinearMap.ker N.mulVecLin := by
    ext z
    exact he z
  have hm := M.mulVecLin.finrank_range_add_finrank_ker
  have hn := N.mulVecLin.finrank_range_add_finrank_ker
  rw [hk] at hm
  exact Nat.add_right_cancel (hm.trans hn.symm)

abbrev PositiveLine := Set.Ioi (0 : ℝ)
variable {L R : Type*} [DecidableEq S] [DecidableEq L] [DecidableEq R]
variable [Fintype L] [Fintype R]
variable {p : ℂ} {b : S → ℂ} {μ : Measure PositiveLine}

def family (D : Matrix L R ℝ) (s : S → L ⊕ R) (e : E → L ⊕ R)
    (b : S → ℂ) (x : PositiveLine) := measured D s e b x.val

omit [Fintype E] in
theorem continuous_family (D : Matrix L R ℝ) (s : S → L ⊕ R) (e : E → L ⊕ R)
    (hp : Positive p b) : Continuous (family D s e b) := by
  apply continuous_matrix
  intro i j
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (measured_regular D x.property s e hp i j).continuousAt.comp
    continuous_subtype_val.continuousAt

theorem test_family (D : Matrix L R ℝ) (s : S → L ⊕ R) (e : E → L ⊕ R)
    (hp : Positive p b) (z : E → ℂ) (x : PositiveLine) :
    0 ≤ detect (conj p) z (evaluate z (family D s e b x)) ∧
    (detect (conj p) z (evaluate z (family D s e b x)) = 0 ↔
      field (bare D x) s e *ᵥ z = 0) := by
  change 0 ≤ form (conj p) (measured D s e b x) z ∧
    (form (conj p) (measured D s e b x) z = 0 ↔ _)
  rw [measured_eq D x.property s e hp,compression]
  have h := (positive_core (x := x.val) D s hp).inverse
  exact ⟨h.nonneg _,h.detects _⟩

def integrated (D : Matrix L R ℝ) (s : S → L ⊕ R) (e : E → L ⊕ R)
    (b : S → ℂ) (μ : Measure PositiveLine) := ∫ x, family D s e b x ∂μ

abbrev absolute {V : Type*} [NormedAddCommGroup V] (f : PositiveLine → V)
    (μ : Measure PositiveLine) := Integrable f μ

theorem support_zero {D : Matrix L R ℝ} {s : S → L ⊕ R} {e : E → L ⊕ R}
    (hb : HalfPlane b) (hi : absolute (family D s e b) μ) {z : E → ℂ}
    (hz : integrated D s e b μ *ᵥ z = 0) {x : PositiveLine} (hx : x ∈ μ.support) :
    field (bare D x) s e *ᵥ z = 0 := by
  obtain ⟨p,hp⟩ := hb
  have he := test_family D s e hp z
  apply (he x).2.mp
  apply GHUX.Integrated.zero_on_support ((evaluate z).integrable_comp hi)
    (detect (conj p) z) _ (fun y => (he y).1) _ hx
  · exact (detect (conj p) z).continuous.comp
      ((evaluate z).continuous.comp (continuous_family D s e hp))
  · rw [(evaluate z).integral_comp_comm hi]
    exact hz

theorem integrated_zero {D : Matrix L R ℝ} {s : S → L ⊕ R} {e : E → L ⊕ R}
    (hb : HalfPlane b) (hi : absolute (family D s e b) μ) {z : E → ℂ}
    (hz : ∀ x, 0 < x → field (bare D x) s e *ᵥ z = 0) :
    integrated D s e b μ *ᵥ z = 0 := by
  have he : (fun x => evaluate z (family D s e b x)) = fun _ => 0 := by
    funext x
    exact (network_kernel (bipartite_network _ D) (Real.sqrt_pos.mpr x.property)
      hb s e z).mpr (hz _ x.property)
  change evaluate z (∫ x, family D s e b x ∂μ) = 0
  refine ((evaluate z).integral_comp_comm hi).symm.trans ?_
  exact (congrArg (fun f : PositiveLine → (E → ℂ) => ∫ x, f x ∂μ) he).trans
    (by simp)

end GHUX.Observability
