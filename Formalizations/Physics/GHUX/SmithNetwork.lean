/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SectorPhysical
public import Formalizations.Physics.GHUX.SmithCompression

/-!
# Local orders of the physical response

For a rectangular real D, positive x and coefficients in an open half-plane, the compression of
the doubled inverse has minimal orders that are the doubles of those of the free block. The proof
covers any number of sources and channels. The reading as local Smith exponent uses the
difference of the finite orders of two successive sizes.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Smith
open Matrix Filter GHUX.Sector
open scoped Topology ComplexConjugate

variable {S E L R : Type*} [DecidableEq L] [DecidableEq R]
variable {p : ℂ} {b : S → ℂ} {x : ℝ}

def bare (D : Matrix L R ℝ) (x : ℝ) := bipartite (Real.sqrt x) D

theorem regular_bare (D : Matrix L R ℝ) (hx : 0 < x) :
    Regular (fun y => liftReal (bare D y)) x := by
  intro i j
  have ha := GHUX.AnalyticMinor.analytic_sqrt hx
  have he : AnalyticAt ℝ (fun y => bare D y i j) x := by
    cases i <;> cases j <;> simp only [bare,bipartite,fromBlocks_apply₁₁,
      fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.smul_apply,smul_eq_mul]
    · exact ha.mul analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
    · exact ha.neg.mul analyticAt_const
  exact (Complex.ofRealCLM.analyticAt _).comp he

variable [Fintype L] [Fintype R]

theorem left_bare (D : Matrix L R ℝ) (hx : 0 < x) :
    liftReal (bare D x) * liftReal (bare D x)⁻¹ = 1 := by
  rw [← lift_mul,bare,mul_nonsing_inv _ ((bipartite_network _ D).nonsingular
    (Real.sqrt_pos.mpr hx)),lift_one]

theorem regular_field (D : Matrix L R ℝ) (hx : 0 < x) (s : S → L ⊕ R) (e : E → L ⊕ R) :
    Regular (fun y => field (bare D y) s e) x := by
  have hu : IsUnit (liftReal (bare D x)).det := by
    apply isUnit_of_mul_isUnit_left (y := (liftReal (bare D x)⁻¹).det)
    rw [← det_mul,left_bare D hx,det_one]
    exact isUnit_one
  intro a c
  apply ((regular_bare D hx).inverse hu (s a) (e c)).congr
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [Matrix.inv_eq_right_inv (left_bare D hy)]
  rfl

variable [Fintype S] [DecidableEq S]

def density (D : Matrix L R ℝ) (s : S → L ⊕ R) (b : S → ℂ) (x : ℝ) :=
  (core b (field (bare D x) s s))⁻¹

theorem positive_core (D : Matrix L R ℝ) (s : S → L ⊕ R) (hp : Positive p b) :
    Accretive p (core b (field (bare D x) s s)) := by
  have hs : (bare D x)ᵀ = bare D x := (bipartite_network _ D).sym
  apply core_positive hp
  rw [field,← selected]
  exact restriction_sym (lift_adjoint (by rw [transpose_nonsing_inv,hs])) _

theorem regular_density (D : Matrix L R ℝ) (hx : 0 < x) (s : S → L ⊕ R)
    (hp : Positive p b) : Regular (density D s b) x := by
  have hf := regular_field D hx s s
  exact ((Regular.const _).plus ((hf.product (Regular.const (diagonal b))).product hf)).inverse
    (positive_core D s hp).nonsingular

def measured (D : Matrix L R ℝ) (s : S → L ⊕ R) (e : E → L ⊕ R)
    (b : S → ℂ) (x : ℝ) := observed (bare D x) s e b

theorem measured_eq (D : Matrix L R ℝ) (hx : 0 < x) (s : S → L ⊕ R)
    (e : E → L ⊕ R) (hp : Positive p b) :
    measured D s e b x =
      (field (bare D x) s e)ᴴ * density D s b x * field (bare D x) s e := by
  have hs : (bare D x)ᵀ = bare D x := (bipartite_network _ D).sym
  have hu := (positive_core (x := x) D s hp).nonsingular
  rw [field,← selected] at hu
  rw [measured,observed,factorization (left_bare D hx)
    (lift_adjoint (by rw [transpose_nonsing_inv,hs])) hp.ne hu,response,feed,
    Sector.restrict,selected,selected]
  rfl

theorem measured_regular (D : Matrix L R ℝ) (hx : 0 < x) (s : S → L ⊕ R)
    (e : E → L ⊕ R) (hp : Positive p b) : Regular (measured D s e b) x := by
  have hf := regular_field D hx s e
  intro i j
  apply (((hf.adj.product (regular_density D hx s hp)).product hf) i j).congr
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [measured_eq D hy s e hp]

theorem network_orders (I : Type*) [Fintype I] [DecidableEq I] (D : Matrix L R ℝ)
    (hx : 0 < x) (s : S → L ⊕ R) (e : E → L ⊕ R) (hb : HalfPlane b) :
    let A := fun y => field (bare D y) s e
    delta I (measured D s e b) x = delta I A x + delta I A x := by
  obtain ⟨p,hp⟩ := hb
  have hd : Accretive (conj p) (density D s b x) := (positive_core D s hp).inverse
  dsimp only
  rw [← doubles I (regular_field D hx s e) (regular_density D hx s hp) hd]
  apply iInf_congr
  intro i
  apply iInf_congr
  intro j
  apply analyticOrderAt_congr
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [minor,minor,measured_eq D hy s e hp]

theorem network_det [Fintype E] [DecidableEq E] (D : Matrix L R ℝ)
    (hx : 0 < x) (s : S → L ⊕ R) (e : E → L ⊕ R) (hb : HalfPlane b) :
    let A := fun y => field (bare D y) s e
    analyticOrderAt (fun y => (measured D s e b y).det) x =
      analyticOrderAt (fun y => ((A y)ᴴ*A y).det) x ∧
    analyticOrderAt (fun y => (measured D s e b y).det) x =
      delta E A x + delta E A x := by
  obtain ⟨p,hp⟩ := hb
  dsimp only
  rw [gram (regular_field D hx s e),← square (measured_regular D hx s e hp),
    network_orders E D hx s e ⟨p,hp⟩]
  exact ⟨rfl,rfl⟩

theorem network_exponent (D : Matrix L R ℝ) (hx : 0 < x) (s : S → L ⊕ R)
    (e : E → L ⊕ R) (hb : HalfPlane b) {j : ℕ}
    (hf : delta (Fin (j+1)) (fun y => field (bare D y) s e) x ≠ ⊤)
    (hg : delta (Fin j) (fun y => field (bare D y) s e) x ≠ ⊤) :
    exponent (measured D s e b) j x =
      2 * exponent (fun y => field (bare D y) s e) j x := by
  unfold exponent
  rw [network_orders _ D hx _ _ hb,network_orders _ D hx _ _ hb,
    ENat.toNat_add hf hf,ENat.toNat_add hg hg]
  omega

end GHUX.Smith
