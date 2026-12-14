/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralFirst
public import Formalizations.Physics.GHUX.SpectralFloor
public import Formalizations.Physics.GHUX.SpectralHigh
public import Formalizations.Physics.GHUX.SpectralLower
public import Formalizations.Physics.GHUX.SpectralUpper
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Six roots separated by open intervals

An alternative proof of the numerical step of the separation lemma is presented. The twelve
rational endpoints in t contain six distinct roots of the polynomial of the Gram matrix.
Separations and signs are uniform on the whole real box, faces included.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Gap
open GHUX.Spectral Parameters
noncomputable section

def lo (p : Parameters) : Fin 6 → ℝ :=
  ![1/56,1,p.A+(-(3226/1000)*p.t+8/1000),p.A+p.t/10,
    p.A+(1243/1000*p.t+8/1000),p.A+7/2*p.t]

def hi (p : Parameters) : Fin 6 → ℝ :=
  ![9/10,p.A+(-(3226/1000)*p.t),p.A+0,p.A+1243/1000*p.t,p.A+3*p.t,p.A+5*p.t]

variable {p : Parameters}

theorem widths (hp : Box p) (i : Fin 6) : lo p i < hi p i := by
  fin_cases i <;> norm_num [lo,hi,A,h] <;>
    nlinarith only [hp.t.1,hp.t.2,sq_nonneg (p.t-6/5)]

theorem separation (hp : Box p) (i : Fin 5) :
    hi p i.castSucc + 8/1000 ≤ lo p i.succ := by
  fin_cases i <;> norm_num [lo,hi] <;> linarith only [hp.t.1]

theorem opposite (hp : Box p) (i : Fin 6) : gram p (lo p i)*gram p (hi p i) < 0 := by
  fin_cases i
  · exact mul_neg_of_pos_of_neg (cutB0 p hp) (cutB1 p hp)
  · change gram p 1 * gram p (p.A+(-(3226/1000)*p.t)) < 0
    rw [gram_at]
    exact mul_neg_of_neg_of_pos (cutB1a p hp) (cutC1 p hp)
  · change gram p (p.A+(-(3226/1000)*p.t+8/1000)) * gram p (p.A+0) < 0
    rw [gram_at,gram_at]
    exact mul_neg_of_pos_of_neg (cutD1 p hp) (cutM p hp)
  · change gram p (p.A+p.t/10) * gram p (p.A+1243/1000*p.t) < 0
    rw [gram_at,gram_at]
    exact mul_neg_of_neg_of_pos (cutM1a p hp) (cutC2 p hp)
  · change gram p (p.A+(1243/1000*p.t+8/1000)) * gram p (p.A+3*p.t) < 0
    rw [gram_at,gram_at]
    exact mul_neg_of_pos_of_neg (cutD2 p hp) (cutM2 p hp)
  · change gram p (p.A+7/2*p.t) * gram p (p.A+5*p.t) < 0
    rw [gram_at,gram_at]
    exact mul_neg_of_neg_of_pos (cutM2a p hp) (cutTop p hp)

theorem inside (hp : Box p) (i : Fin 6) :
    ∃ x ∈ Set.Ioo (lo p i) (hi p i), gram p x = 0 := by
  have hc : Continuous (gram p) := by unfold gram base; fun_prop
  rcases mul_neg_iff.mp (opposite hp i) with h|h
  · exact intermediate_value_Ioo' (widths hp i).le hc.continuousOn ⟨h.2,h.1⟩
  · exact intermediate_value_Ioo (widths hp i).le hc.continuousOn h

def root (hp : Box p) (i : Fin 6) := (inside hp i).choose

theorem located (hp : Box p) (i : Fin 6) : root hp i ∈ Set.Ioo (lo p i) (hi p i) :=
  (inside hp i).choose_spec.1

theorem vanish (hp : Box p) (i : Fin 6) : gram p (root hp i) = 0 :=
  (inside hp i).choose_spec.2

theorem successive (hp : Box p) (i : Fin 5) :
    8/1000 < root hp i.succ - root hp i.castSucc := by
  linarith only [separation hp i,(located hp i.castSucc).2,(located hp i.succ).1]

theorem increasing (hp : Box p) : StrictMono (root hp) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  linarith only [successive hp i]

theorem left_end (hp : Box p) (i : Fin 6) : 1/56 < root hp i :=
  lt_of_lt_of_le (show 1/56 < root hp 0 from (located hp 0).1)
    ((increasing hp).monotone (Fin.zero_le i))

theorem right_end (hp : Box p) (i : Fin 6) : root hp i < 16 := by
  apply lt_of_le_of_lt ((increasing hp).monotone (Fin.le_last i))
  have h₀ : root hp (Fin.last 5) < p.A+5*p.t := (located hp (Fin.last 5)).2
  rw [A] at h₀
  linarith only [h₀,hp.t.2,hp.hbound]

def sigma (hp : Box p) (i : Fin 6) := Real.sqrt (root hp i)

theorem sigma_sq (hp : Box p) (i : Fin 6) : (sigma hp i)^2 = root hp i :=
  Real.sq_sqrt (le_trans (by norm_num : (0:ℝ) ≤ 1/56) (left_end hp i).le)

theorem sigma_min (hp : Box p) (i : Fin 6) : 1/Real.sqrt 56 < sigma hp i := by
  rw [← Real.sqrt_one,← Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)]
  exact Real.sqrt_lt_sqrt (by norm_num) (left_end hp i)

theorem sigma_bounds (hp : Box p) (i : Fin 6) : 1/8 < sigma hp i ∧ sigma hp i < 4 := by
  have hn : 0 ≤ sigma hp i := Real.sqrt_nonneg _
  constructor <;> nlinarith only [hn,sigma_sq hp i,left_end hp i,right_end hp i]

theorem sigma_gap (hp : Box p) (i : Fin 5) :
    1/1000 < sigma hp i.succ - sigma hp i.castSucc := by
  have he := successive hp i
  rw [← sigma_sq,← sigma_sq] at he
  by_contra! h
  have hm := mul_le_mul_of_nonneg_right h
    (show 0 ≤ sigma hp i.succ + sigma hp i.castSucc from
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  nlinarith only [he,hm,(sigma_bounds hp i.succ).2,(sigma_bounds hp i.castSucc).2]

end
end GHUX.Spectral.Gap
