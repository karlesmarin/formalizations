/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.LoopHorner
public import Formalizations.Physics.GHUX.RingBridge
public import Mathlib.Tactic.FinCases

/-!
# Certificate of the active column of the resolvent

The complete linear equation is evaluated with integer polynomials and the active entry is
deduced from the invertibility of the shifted Gram matrix. The certificate does not need to
isolate the thirteen eigenvalues or compute a determinant.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Loop

namespace Solve
open Poly Matrix RingMatrix Propagator

abbrev ZM := Site → Site → ℤ
abbrev CV := Site → P

def plusAll (p : CV) : P :=
  plus (plus (p (Sum.inl 0)) (plus (p (Sum.inl 1)) (plus (p (Sum.inl 2)) (plus (p (Sum.inl 3)) (plus (p (Sum.inl 4)) (plus (p (Sum.inl 5)) (p (Sum.inl 6))))))))
    (plus (p (Sum.inr 0)) (plus (p (Sum.inr 1)) (plus (p (Sum.inr 2)) (plus (p (Sum.inr 3)) (plus (p (Sum.inr 4)) (p (Sum.inr 5)))))))

def checkAll (f : Site → Bool) : Bool :=
  f (Sum.inl 0) &&
  f (Sum.inl 1) &&
  f (Sum.inl 2) &&
  f (Sum.inl 3) &&
  f (Sum.inl 4) &&
  f (Sum.inl 5) &&
  f (Sum.inl 6) &&
  f (Sum.inr 0) &&
  f (Sum.inr 1) &&
  f (Sum.inr 2) &&
  f (Sum.inr 3) &&
  f (Sum.inr 4) &&
  f (Sum.inr 5)

theorem plusAll_eq (p : CV) (x : ℝ) :
    (val x (plusAll p) : ℂ) = ∑ i, (val x (p i) : ℂ) := by
  simp only [plusAll, valPlus, Complex.ofReal_add, Fintype.sum_sum_type, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

theorem all_spec {f : Site → Bool} (t : checkAll f = true) : ∀ i, f i = true := by
  simp only [checkAll, Bool.and_eq_true] at t
  rcases t with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩
  rintro (i|j)
  · fin_cases i <;> assumption
  · fin_cases j <;> assumption

def annihilated (p : P) := p.all (fun n => decide (n = 0))

theorem vanish (x : ℝ) (p : P) (t : annihilated p = true) : val x p = 0 := by
  unfold annihilated at t
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at t
    rw [val, t.1, ih t.2, Int.cast_zero, mul_zero, add_zero]

def times (Z : ZM) (v : CV) : CV :=
  fun i => plusAll (fun j => mulC (Z i j) (v j))

def transposeZ (Z : ZM) : ZM := fun i j => Z j i

def residue (d : ℤ) (Z : ZM) (B : P) (v : CV) (i : Site) : P :=
  plus (0 :: mulC (d*d) (v i))
    (plus (times (transposeZ Z) (times Z v) i) (minus (mulC (d * Z (Sum.inl 0) i) B)))

def solved (d : ℤ) (Z : ZM) (B : P) (v : CV) :=
  checkAll (fun i => annihilated (residue d Z B v i))

noncomputable section

def cMat (Z : ZM) : Matrix Site Site ℂ := Matrix.of fun i j => (Z i j : ℂ)

def vector (x : ℝ) (v : CV) : Site → ℂ := fun i => (val x (v i) : ℂ)

theorem mv (x : ℝ) (Z : ZM) (v : CV) :
    vector x (times Z v) = cMat Z *ᵥ vector x v := by
  funext i
  simp only [vector, times, plusAll_eq, valMulC, Complex.ofReal_mul, Complex.ofReal_intCast,
    mulVec, dotProduct, cMat, Matrix.of_apply]

theorem adj (Z : ZM) : cMat (transposeZ Z) = (cMat Z)ᴴ := by
  ext i j
  simp [cMat,transposeZ,Matrix.conjTranspose_apply]

theorem linear {d : ℤ} {Z : ZM} {B : P} {v : CV} (x : ℝ)
    (ok : solved d Z B v = true) :
    ((x : ℂ) * (d : ℂ)^2) • vector x v + (cMat Z)ᴴ *ᵥ (cMat Z *ᵥ vector x v) =
    ((d : ℂ) * (val x B : ℂ)) • (cMat Z)ᴴ.col (Sum.inl 0) := by
  rw [← adj, ← mv, ← mv]
  funext i
  have e := vanish x _ (all_spec ok i)
  change val x (residue d Z B v i) = 0 at e
  have k := congrArg Complex.ofReal e
  simp only [residue, valPlus, val, valMulC, valMinus, Int.cast_mul, Int.cast_zero,
    Complex.ofReal_add, Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_intCast] at k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vector, Matrix.col, cMat,
    Matrix.transpose_apply, Matrix.of_apply, transposeZ]
  linear_combination k

theorem solved_active {d : ℤ} {Z : ZM} {B : P} {v : CV} {x : ℝ}
    (hx : 0 < x) (hd : (d : ℂ) ≠ 0) (H : Matrix Site Site ℂ)
    (data : cMat Z = (d : ℂ) • H) (ok : solved d Z B v = true) :
    (val x (v (Sum.inl 0)) : ℂ) =
    (val x B : ℂ) * amplitude H x (Sum.inl 0) (Sum.inl 0) := by
  have E := linear x ok
  have hstar : (cMat Z)ᴴ = (d : ℂ) • Hᴴ := by rw [data]; simp
  rw [hstar, data, smul_mulVec, smul_mulVec, mulVec_smul, smul_smul,
    ← sq, mulVec_mulVec] at E
  have colE : ((d : ℂ) • Hᴴ).col (Sum.inl 0) = (d : ℂ) • Hᴴ.col (Sum.inl 0) := rfl
  rw [colE, smul_smul, mul_comm (x : ℂ), mul_smul, ← smul_add,
    show (d : ℂ) * val x B * d = (d : ℂ)^2 * val x B by ring, mul_smul] at E
  have e : gram H x *ᵥ vector x v = (val x B : ℂ) • Hᴴ.col (Sum.inl 0) := by
    simp only [gram,add_mulVec,smul_mulVec,one_mulVec]
    exact smul_right_injective _ (pow_ne_zero 2 hd) E
  have m := congrArg (fun v => (gram H x)⁻¹ *ᵥ v) e
  simp only [mulVec_mulVec, nonsing_inv_mul _ (gram_unit H hx), one_mulVec, mulVec_smul] at m
  have r := congrFun m (Sum.inl 0)
  exact r

end
end Solve
end GHUX.Loop
