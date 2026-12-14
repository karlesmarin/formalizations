/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SectorCore
public import Mathlib.Tactic.Module
public import Mathlib.Topology.Instances.Matrix

/-!
# Rational dilation of a real arrow

For a real column v the symmetric arrow L is formed. The identity L³=‖v‖²L allows an involutive
dilation to be constructed by rational functions of a real parameter. The family of conservative
matrices with unitary transfer is obtained without resorting to a matrix square root.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Sector
open Matrix
open scoped Topology
open Filter

variable {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]

abbrev Lane (S : Type*) := S ⊕ Unit
abbrev World (S : Type*) := Lane S ⊕ Lane S

def lengthSq (v : S → ℝ) := ∑ i, v i^2
def col (v : S → ℝ) : Matrix S Unit ℝ := Matrix.of fun i _ => v i

def arrow (v : S → ℝ) : Matrix (Lane S) (Lane S) ℝ :=
  fromBlocks 0 (col v) (col v)ᵀ 0

def scale (q t : ℝ) := t/(1+t^2*q)
def beta (q t : ℝ) := 2*t^2/(1+t^2*q)

def fill (A : Matrix I I ℝ) (q t : ℝ) := 1 - beta q t • (A*A)
def dilate (A : Matrix I I ℝ) (q t : ℝ) :=
  fromBlocks ((2*scale q t) • A) (fill A q t) (fill A q t) (-((2*scale q t) • A))

omit [DecidableEq S] in
theorem lengthSq_nonneg (v : S → ℝ) : 0 ≤ lengthSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype S] [DecidableEq S] in
theorem arrow_sym (v : S → ℝ) : (arrow v)ᵀ = arrow v := by
  simp [arrow,fromBlocks_transpose]

omit [DecidableEq S] in
theorem arrow_cube (v : S → ℝ) : arrow v*arrow v*arrow v = lengthSq v • arrow v := by
  have he : (col v)ᵀ * col v = lengthSq v • (1 : Matrix Unit Unit ℝ) := by
    ext i j
    cases i; cases j
    simp [col,Matrix.mul_apply,lengthSq,sq]
  simp only [arrow,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
    Matrix.mul_assoc,he,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul]
  ext i j
  cases i <;> cases j <;> simp [Matrix.smul_apply]

private theorem scale_identity {q : ℝ} (hq : 0 ≤ q) (t : ℝ) :
    (2*scale q t)^2 = 2*beta q t - beta q t^2*q := by
  have hd : 0 < 1+t^2*q := by positivity
  unfold scale beta
  field_simp
  ring

theorem dilate_sq {A : Matrix I I ℝ} {q : ℝ} (hq : 0 ≤ q)
    (ha : A*A*A = q • A) (t : ℝ) : dilate A q t * dilate A q t = 1 := by
  let B := (2*scale q t) • A
  let D := fill A q t
  have hc : B*D = D*B := by
    simp only [B,D,fill,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_assoc,Matrix.mul_one,Matrix.one_mul]
    module
  have hs : B*B+D*D = 1 := by
    have hh : A*A*(A*A) = q • (A*A) := by rw [← Matrix.mul_assoc,ha,Matrix.smul_mul]
    change (2*scale q t) • A * ((2*scale q t) • A) +
      (1-beta q t • (A*A))*(1-beta q t • (A*A)) = _
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,
      Matrix.mul_smul,hh,smul_smul]
    rw [← sq,scale_identity hq]
    module
  change fromBlocks B D D (-B) * fromBlocks B D D (-B) = _
  rw [fromBlocks_multiply,hs,Matrix.mul_neg,Matrix.neg_mul,neg_mul_neg,hc,
    add_neg_cancel,add_comm (D*D),hs,fromBlocks_one]

theorem dilate_sym {A : Matrix I I ℝ} (h : Aᵀ = A) (q t : ℝ) :
    (dilate A q t)ᵀ = dilate A q t := by
  simp [dilate,fill,fromBlocks_transpose,h]

def signLane (j : S → ℝ) : Lane S → ℝ := Sum.elim j (fun _ => 1)
def signWorld (j : S → ℝ) : World S → ℝ :=
  Sum.elim (signLane j) (fun i => -signLane j i)

def candidate (j v : S → ℝ) (t : ℝ) : Matrix (World S) (World S) ℝ :=
  (1/2:ℝ) • (diagonal (signWorld j) + dilate (arrow v) (lengthSq v) t)

omit [Fintype S] [DecidableEq S] in
theorem sign_sq {j : S → ℝ} (hj : ∀ i, j i*j i = 1) (i : World S) :
    signWorld j i * signWorld j i = 1 := by
  rcases i with (i|i)|(i|i) <;> simp [signWorld,signLane,hj]

omit [Fintype S] in
theorem grade_blocks (j : S → ℝ) :
    diagonal (signWorld j) =
    fromBlocks (diagonal (signLane j)) 0 0 (-(diagonal (signLane j))) := by
  ext i k
  rcases i with i|i <;> rcases k with k|k <;> simp [diagonal_apply,signWorld]

theorem candidate_sym (j v : S → ℝ) (t : ℝ) :
    (candidate j v t)ᵀ = candidate j v t := by
  rw [candidate,transpose_smul,transpose_add,diagonal_transpose,dilate_sym (arrow_sym v)]

private theorem origin {j : S → ℝ} (hj : ∀ i, j i*j i = 1) (v : S → ℝ) :
    (candidate j v 0).det ≠ 0 := by
  let G := diagonal (signLane j)
  have hg : G*G = 1 := by
    have hh : (fun i => signLane j i*signLane j i) = fun _ => 1 := by
      funext i
      cases i <;> simp [signLane,hj]
    rw [show G = _ from rfl,diagonal_mul_diagonal,hh,diagonal_one]
  let A := fromBlocks G (1:Matrix (Lane S) (Lane S) ℝ) 1 (-G)
  have ha : A*A = (2:ℝ) • (1 : Matrix (World S) (World S) ℝ) := by
    simp only [A,fromBlocks_multiply,hg,Matrix.one_mul,Matrix.mul_one,neg_mul_neg,add_neg_cancel]
    rw [show (2:ℝ) = 1+1 by norm_num,add_smul,one_smul]
    exact (fromBlocks_one (l := Lane S) (m := Lane S) (α := ℝ) ▸ by
      rw [fromBlocks_add]; simp)
  have he : candidate j v 0 = (1/2:ℝ) • A := by
    rw [candidate,grade_blocks]
    congr 1
    have hz : dilate (arrow v) (lengthSq v) 0 = fromBlocks 0 (1:Matrix (Lane S) (Lane S) ℝ) 1 0 := by
      simp [dilate,fill,beta,scale]
    rw [hz,fromBlocks_add,add_zero,zero_add,add_zero]
  have hi : candidate j v 0 * A = 1 := by
    rw [he,Matrix.smul_mul,ha,smul_smul]
    norm_num
  have hh := congrArg Matrix.det hi
  rw [det_mul,det_one] at hh
  exact left_ne_zero_of_mul (hh ▸ one_ne_zero : (candidate j v 0).det * A.det ≠ 0)

theorem candidate_continuous (j v : S → ℝ) : Continuous (candidate j v) := by
  have hn := lengthSq_nonneg v
  have hd (t : ℝ) : 1 + t^2 * lengthSq v ≠ 0 := by positivity
  unfold candidate dilate fill scale beta
  fun_prop

theorem small_parameter {j : S → ℝ} (hj : ∀ i, j i*j i = 1) (v : S → ℝ) :
    ∃ t : ℝ, 0 < t ∧ (candidate j v t).det ≠ 0 := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, (candidate j v t).det ≠ 0 :=
    (candidate_continuous j v).matrix_det.continuousAt.eventually_ne (origin hj v)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists

theorem candidate_law {j : S → ℝ} (hj : ∀ i, j i*j i = 1) (v : S → ℝ) (t : ℝ)
    (hd : IsUnit (candidate j v t).det) :
    diagonal (signWorld j) * (candidate j v t)⁻¹ +
    (candidate j v t)⁻¹ * diagonal (signWorld j) = (2:ℝ) • (1 : Matrix (World S) (World S) ℝ) := by
  let G := diagonal (signWorld j)
  let U := dilate (arrow v) (lengthSq v) t
  let A := candidate j v t
  have hg : G*G = 1 := by rw [show G = _ from rfl,diagonal_mul_diagonal,
    show (fun i => signWorld j i*signWorld j i) = fun _ => 1 from funext (sign_sq hj),
    diagonal_one]
  have hu : U*U = 1 := dilate_sq (lengthSq_nonneg _) (arrow_cube v) t
  have he : G*A + A*G = (2:ℝ) • (A*A) := by
    change G*((1/2:ℝ) • (G+U)) + ((1/2:ℝ) • (G+U))*G =
      (2:ℝ) • (((1/2:ℝ) • (G+U))*((1/2:ℝ) • (G+U)))
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,hg,hu]
    module
  have hh := congrArg (fun M => A⁻¹ * M * A⁻¹) he
  have hl : A⁻¹*A = 1 := nonsing_inv_mul _ hd
  have hr : A*A⁻¹ = 1 := mul_nonsing_inv _ hd
  change G*A⁻¹ + A⁻¹*G = _
  change A⁻¹*(G*A+A*G)*A⁻¹ = A⁻¹*((2:ℝ) • (A*A))*A⁻¹ at hh
  rw [Matrix.mul_add,← Matrix.mul_assoc A⁻¹ A,hl,Matrix.one_mul,Matrix.add_mul,
    Matrix.mul_assoc A⁻¹ (G*A),Matrix.mul_assoc G A,hr,Matrix.mul_one,
    Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc A⁻¹ A,hl,Matrix.one_mul,hr,add_comm]
    at hh
  exact hh

end GHUX.Sector
