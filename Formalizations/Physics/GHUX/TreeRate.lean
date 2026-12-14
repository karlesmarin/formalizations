/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Angular
public import Formalizations.Physics.GHUX.Envelope
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# From the mass matrix to the unpolarized integral

The amplitude is defined as an entry of the active block of the resolvent. The two pointwise
bounds and the continuity at physical transfers are deduced. The only rate formula used is
Asaka's for tree-level exchange, with the weights and normalization of
GHUX.Kinematic.differential.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
noncomputable section
namespace GHUX.Envelope
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] 
variable {P L K : (E →L[ℂ] E)} {x y : E}
variable {M V G : E →L[ℂ] E} {q d : ℝ}
variable {ι : Type*} [Fintype ι]
variable {u w : OrthonormalBasis ι ℂ E} {m : ι → ℝ}
variable [DecidableEq ι] [FiniteDimensional ℂ E] [CompleteSpace E]
variable {J : E →ₛₗ[starRingEnd ℂ] E} {D : E →L[ℂ] E}

open GHUX.Kinematic Set MeasureTheory

def amp (P M : E →L[ℂ] E) (x y : E) (p : ℝ) :=
  ⟪x,P ((Ring.inverse (shift M (Real.sqrt p))) (star M (P y)))⟫_ℂ

def shiftUnit (M : E →L[ℂ] E) (hq : 0 < q) : (E →L[ℂ] E)ˣ where
  val := shift M q
  inv := invShift M hq
  val_inv := by
    ext x
    exact solve M hq x
  inv_val := by
    ext x
    change invShift M hq (shift M q x) = x
    apply (regular M hq).injective
    exact solve M hq (shift M q x)

theorem amp_agrees (P M : E →L[ℂ] E) (x y : E) (hq : 0 < q) :
    amp P M x y q = ⟪x,block P M (Real.sqrt_pos.mpr hq) y⟫_ℂ := by
  let u := shiftUnit M (Real.sqrt_pos.mpr hq)
  change ⟪x,P (Ring.inverse (u : E →L[ℂ] E) (star M (P y)))⟫_ℂ = _
  rw [Ring.inverse_unit]
  rfl

theorem amp_continuous (P M : E →L[ℂ] E) (x y : E) (hq : 0 < q) :
    ContinuousAt (amp P M x y) q := by
  have ha : ContinuousAt (fun p => shift M (Real.sqrt p)) q := by
    unfold shift
    fun_prop
  have hi : ContinuousAt Ring.inverse (shift M (Real.sqrt q)) :=
    NormedRing.inverse_continuousAt (shiftUnit M (Real.sqrt_pos.mpr hq))
  have hh : ContinuousAt (fun p => Ring.inverse (shift M (Real.sqrt p))) q := hi.comp (f := fun p => shift M (Real.sqrt p)) ha
  unfold amp
  fun_prop

theorem amp_bound (h : Graded P D V G) (ht : Takagi P (D+V) u w m J)
    (s : Finset ι) (hs : s.card = dim P) (hq : 0 < q) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    q*‖amp P (D+V) x y q‖ ≤
      ‖V‖*min (mixing P u s) (1/2)*(1-min (mixing P u s) (1/2)) := by
  have hh := envelope h ht s hs (Real.sqrt_pos.mpr hq)
  rw [Real.sq_sqrt hq.le] at hh
  rw [amp_agrees _ _ _ _ hq]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hq.le) ?_
  rw [hx,one_mul]
  refine le_trans (mul_le_mul_of_nonneg_left ((block _ _ _).le_opNorm _) hq.le) ?_
  rwa [hy,mul_one]

theorem tree_rate (h : Graded P D V G) (ht : Takagi P (D+V) u w m J)
    (group : Finset ι) (hsize : group.card = dim P)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {s mW : ℝ} (hs : 0 < s) (hw : 0 < mW) (hk : 4*mW^2 ≤ s) (f : ℝ) :
    let b := Real.sqrt (1-4*mW^2/s)
    let d := min (mixing P u group) (1/2)
    let a := amp P (D+V) x y
    (∫ c in (-1:ℝ)..1, differential f s b c (a (T s b c)) (a (U s b c))) ≤
      f^2*(‖V‖*d*(1-d))^2/(16*Real.pi)*Kinematic.K b := by
  let b := Real.sqrt (1-4*mW^2/s)
  have hb : b ∈ Ico 0 1 := (transfers hs hw hk rfl 0).1
  apply rate hs hb
  · intro c hc
    exact amp_bound h ht _ hsize (transfer_positive hs hb hc).1 hx hy
  · intro c hc
    exact amp_bound h ht _ hsize (transfer_positive hs hb hc).2 hx hy
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    intro c hc
    apply ContinuousAt.continuousWithinAt
    obtain ⟨hl,hr⟩ := transfer_positive hs hb hc
    have hlc : ContinuousAt (fun z => amp P (D+V) x y (T s b z)) c :=
      (amp_continuous P (D+V) x y hl).comp (by unfold T zminus; fun_prop)
    have hrc : ContinuousAt (fun z => amp P (D+V) x y (U s b z)) c :=
      (amp_continuous P (D+V) x y hr).comp (by unfold U zplus; fun_prop)
    have hp : ContinuousAt (T s b) c := by unfold T zminus; fun_prop
    have hq : ContinuousAt (U s b) c := by unfold U zplus; fun_prop
    unfold differential weight mix
    fun_prop

end GHUX.Envelope
