/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.LoopCol1
public import Formalizations.Physics.GHUX.LoopCol2
public import Formalizations.Physics.GHUX.LoopCol3
public import Formalizations.Physics.GHUX.LoopTheorem

/-!
# Cancellations of the nominal electron amplitude

The three integer polynomials are identified with the propagator entries of the three
thirteen-field matrices. The weights are the squares of the first mixing row with the phases
extracted. The common factor is positive.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Loop

namespace Solve
open Poly RingMatrix Set

def common : ℤ := 175211214500022205836094113766658000000000000000000000000000000000000000000

def aligned (C : P) (n : ℤ) (V : CV) (D E : P) : Bool :=
  annihilated (plus (mulC common C)
    (minus (mulC n (prod (V (Sum.inl 0)) (prod D E)))))

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem agreeA : aligned aList 5278608 firstCol secondDen thirdDen = true :=
  by decide +kernel
theorem agreeB : aligned bList 2358267 secondCol firstDen thirdDen = true :=
  by decide +kernel
theorem agreeC : aligned cList 175625 thirdCol firstDen secondDen = true :=
  by decide +kernel

noncomputable section

def response (a : ℤ) (x : ℝ) :=
  active mD 1 (3/10) (2/5) ((a : ℂ)/10^24) (1/2000000) x

theorem aligned_eq {C D E B : P} {n a : ℤ} {V : CV} {x : ℝ} (hx : 0 < x)
    (t : aligned C n V D E = true) (check : solved divisor (scaled a) B V = true) :
    (common : ℂ) * (val x C : ℂ) =
    (n : ℂ) * ((val x B : ℂ) * val x D * val x E) * response a x := by
  unfold aligned at t
  have r := congrArg Complex.ofReal (vanish x _ t)
  simp only [valPlus,valMulC,valMinus,valProd,Complex.ofReal_add,Complex.ofReal_neg,
    Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_zero] at r
  have ev : (val x (V (Sum.inl 0)) : ℂ) = val x B * response a x := from_data hx check
  rw [ev] at r
  linear_combination r

def signal (q : ℝ) (v w : Circle) (δ : ℝ) : ℂ :=
  let s12 : ℂ := 3088/10000
  let s13 : ℂ := 2248/100000
  ((1-s13)*(1-s12) * response firstAlpha (scale q) +
   (1-s13)*s12 * response secondAlpha (scale q) * (v : ℂ) +
   s13 * response thirdAlpha (scale q) * ((w * Circle.exp (-2*δ) : Circle) : ℂ)) / 1000

def factor (x : ℝ) : ℝ :=
  7812500000 * (val x firstDen * val x secondDen * val x thirdDen)

theorem factor_pos {x : ℝ} (hx : 0 < x) : 0 < factor x := by
  exact mul_pos (by norm_num)
    (mul_pos (mul_pos (firstDenPos hx) (secondDenPos hx)) (thirdDenPos hx))

theorem signal_eq {q : ℝ} (hq : 0 < q) (v w : Circle) (δ : ℝ) :
    (common : ℂ) * ((nominal.a (scale q) : ℂ) + nominal.b (scale q) * (v : ℂ) +
      nominal.c (scale q) * ((w * Circle.exp (-2*δ) : Circle) : ℂ)) =
    (factor (scale q) : ℂ) * signal q v w δ := by
  have hx : 0 < scale q := by unfold scale; positivity
  have ea := aligned_eq hx agreeA firstCheck
  have eb := aligned_eq hx agreeB secondCheck
  have ec := aligned_eq hx agreeC thirdCheck
  simp only [nominal, factor, signal, Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp only [Int.cast_ofNat] at ea eb ec
  linear_combination ea + (v : ℂ) * eb + ((w * Circle.exp (-2*δ) : Circle) : ℂ) * ec

theorem signal_zero {q : ℝ} (hq : 0 < q) (v w : Circle) (δ : ℝ) :
    signal q v w δ = 0 ↔ zeroQ q v w δ := by
  have h : (common : ℂ) ≠ 0 := by norm_num [common]
  have k : (factor (scale q) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (factor_pos (show 0 < scale q by unfold scale; positivity)).ne'
  have e := congrArg (fun z : ℂ => z = 0) (signal_eq hq v w δ)
  simp only [mul_eq_zero, h, k, false_or] at e
  exact Iff.of_eq e.symm

def physicalPair (i j : ℝ) : Prop :=
  ∀ (w : Circle) (δ : ℝ), ∃! p : ℝ × Circle,
    0 < p.1 ∧ scale p.1 ∈ Icc i j ∧ signal p.1 p.2 w δ = 0

theorem signal_pair {i j : ℝ} (t : OnePair i j) : physicalPair i j := by
  intro w δ
  obtain ⟨p,⟨hp,hm,hz⟩,un⟩ := t w δ
  refine ⟨p,⟨hp,hm,(signal_zero hp _ _ _).mpr hz⟩, ?_⟩
  rintro r ⟨hr,hy,hw⟩
  exact un r ⟨hr,hy,(signal_zero hr _ _ _).mp hw⟩

theorem benchmarkLoops :
    ∃ i j k u, L ≤ i ∧ j ≤ M ∧ R ≤ k ∧ u ≤ S ∧ TwoLoops i j k u ∧
      physicalPair i j ∧ physicalPair k u ∧
      (∀ q v w δ, 0 < q → signal q v w δ = 0 →
        (scale q ∈ Icc i j ∧ (v : ℂ).re < 0) ∨ (scale q ∈ Icc k u ∧ 0 < (v : ℂ).re)) ∧
      ∀ p q v w δ, 0 < p → 0 < q → signal p v w δ = 0 → signal q v w δ = 0 → p = q := by
  obtain ⟨i,j,k,u,l,m,r,s,all⟩ := twoLoops
  refine ⟨i,j,k,u,l,m,r,s,all, ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,p1,p2,_,bands,nr⟩ := all
  refine ⟨signal_pair p1,signal_pair p2,?_,?_⟩
  · intro q v w δ hq hz
    exact bands _ _ _ _ hq ((signal_zero hq v w δ).mp hz)
  · intro p q v w δ hp hq zp zq
    exact nr p q v w δ hp hq ((signal_zero hp v w δ).mp zp) ((signal_zero hq v w δ).mp zq)

end
end Solve
end GHUX.Loop
