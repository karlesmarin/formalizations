/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SmithFrame

/-!
# Doubling of the Smith exponents by sectorial compression

For analytic real-parameter matrices with complex values, the minimal orders of all sizes of
minors of A are doubled when passing to AᴴTA. It is only required that T be strictly accretive
after a rotation at the point studied. The finite exponents are taken as the differences of
consecutive minimal orders. The identity includes null germs.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Smith
open Matrix Filter
open scoped Topology ComplexConjugate

variable {S E I R : Type*} {x : ℝ} {f g : ℝ → ℂ}
variable [Fintype R] [DecidableEq R]
variable {A : ℝ → Matrix S E ℂ} {B : ℝ → Matrix E I ℂ}

open GHUX.Sector

private theorem left_identity {G : Matrix S R ℂ} {i : R → S}
    (hi : G.submatrix i id = 1) : ∀ v, G *ᵥ v = 0 → v = 0 := by
  intro v hv
  have hh : G.submatrix i id *ᵥ v = 0 := by
    change G.submatrix i (Equiv.refl R) *ᵥ v = 0
    rw [submatrix_mulVec_equiv]
    change (G *ᵥ v) ∘ i = 0
    rw [hv]
    rfl
  rwa [hi,one_mulVec] at hh

variable [Fintype S] {T : ℝ → Matrix S S ℂ} {p : ℂ}

private theorem projected (M : Matrix S E ℂ) (U : Matrix S S ℂ)
    (j : R → E) {G : Matrix S R ℂ} {B : Matrix R R ℂ} (h : M.submatrix id j = G*B) :
    ((Mᴴ*U*M).submatrix j j).det = conj B.det * (Gᴴ*U*G).det * B.det := by
  rw [← submatrix_mul_equiv _ _ j (Equiv.refl S) j,
    ← submatrix_mul_equiv _ _ j (Equiv.refl S) (Equiv.refl S)]
  change ((M.submatrix id j)ᴴ * U * M.submatrix id j).det = _
  rw [h,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Bᴴ,Matrix.mul_assoc Bᴴ,
    det_mul,det_mul,det_conjTranspose]
  rfl

theorem doubles (R : Type*) [Fintype R] [DecidableEq R]
    (ha : Regular A x) (ht : Regular T x) (hp : Accretive p (T x)) :
    delta R (fun y => (A y)ᴴ*T y*A y) x = delta R A x + delta R A x := by
  apply le_antisymm _ (compression_lower R ha ht)
  by_cases hf : delta R A x = ⊤
  · rw [hf,top_add]
    exact le_top
  obtain ⟨i,j,hmin⟩ := attained hf
  obtain ⟨G,hg,hi,he⟩ := frame ha hmin hf
  let K := fun y => (G y)ᴴ*T y*G y
  have hk : Regular K x := (hg.adj.product ht).product hg
  have hu : IsUnit (K x).det := (hp.pullback (left_identity hi)).nonsingular
  have hk0 := hk.determinant.analyticOrderAt_eq_zero.mpr hu.ne_zero
  have hm : AnalyticAt ℝ (minor A i j) x := (ha.minor i j).determinant
  have hc : AnalyticAt ℝ (minor (fun y => (A y)ᴴ*T y*A y) j j) x :=
    (((ha.adj.product ht).product ha).minor j j).determinant
  have hh : minor (fun y => (A y)ᴴ*T y*A y) j j =ᶠ[𝓝 x]
      fun y => conj (minor A i j y) * (K y).det * minor A i j y := by
    apply punctured hc (((analytic_conj hm).mul hk.determinant).mul hm)
    filter_upwards [he] with y hy
    exact projected (A y) (T y) j hy
  refine (delta_le _ _ j j).trans ?_
  have hj : AnalyticAt ℝ (fun y => conj (minor A i j y) * (K y).det) x :=
    (analytic_conj hm).mul hk.determinant
  rw [analyticOrderAt_congr hh,order_mul hj hm,
    order_mul (analytic_conj hm) hk.determinant,order_conj hm,hk0,add_zero,hmin]

theorem square [DecidableEq S] (ht : Regular T x) :
    delta S T x = analyticOrderAt (fun y => (T y).det) x := by
  apply le_antisymm
  · exact delta_le T x id id
  apply le_iInf
  intro i
  apply le_iInf
  intro j
  let U := (1 : Matrix S S ℂ).submatrix i (Equiv.refl S)
  let V := (1 : Matrix S S ℂ).submatrix (Equiv.refl S) j
  have he : minor T i j = fun y => U.det * (T y).det * V.det := by
    funext y
    rw [minor,← det_mul,← det_mul]
    change _ = (U * (T y).submatrix (Equiv.refl S) (Equiv.refl S) * V).det
    unfold U V
    rw [submatrix_mul_equiv,submatrix_mul_equiv,Matrix.one_mul,Matrix.mul_one]
  have hu : AnalyticAt ℝ (fun _ => U.det) x := analyticAt_const
  have hh : AnalyticAt ℝ (fun y => U.det * (T y).det) x := hu.mul ht.determinant
  rw [he,order_mul hh analyticAt_const,order_mul hu ht.determinant]
  exact le_add_self.trans le_self_add

theorem gram [DecidableEq S] [Fintype E] [DecidableEq E] (ha : Regular A x) :
    analyticOrderAt (fun y => ((A y)ᴴ*A y).det) x = delta E A x + delta E A x := by
  rw [← square (ha.adj.product ha)]
  have hp : Accretive 1 (1:Matrix S S ℂ) := by
    rw [← diagonal_one]
    exact Positive.diag (by intro j; simp)
  simpa only [Matrix.mul_one] using doubles E ha (Regular.const _) hp

def exponent (A : ℝ → Matrix S E ℂ) (j : ℕ) (x : ℝ) :=
  (delta (Fin (j+1)) A x).toNat - (delta (Fin j) A x).toNat

theorem finite_exponent (ha : Regular A x) (ht : Regular T x)
    (hp : Accretive p (T x)) {j : ℕ}
    (hf : delta (Fin (j+1)) A x ≠ ⊤) (hg : delta (Fin j) A x ≠ ⊤) :
    exponent (fun y => (A y)ᴴ*T y*A y) j x = 2 * exponent A j x := by
  unfold exponent
  rw [doubles _ ha ht hp,doubles _ ha ht hp,ENat.toNat_add hf hf,ENat.toNat_add hg hg]
  omega

end GHUX.Smith
