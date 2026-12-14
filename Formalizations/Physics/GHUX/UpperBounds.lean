/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.CondicionMasses
public import Formalizations.Physics.GHUX.SpectralExact

/-!
# T7. Scalar bounds on the box open by s > 0

Separates the uniform bound from the estimate of increments. A null insertion, m = 0 and
coinciding masses are allowed. The constants depend neither on ε nor on the two parameters.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion.Upper
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

abbrev Obs := Parameters → ℝ
abbrev Inc := Parameters → Parameters → ℝ

structure Good (p : Parameters) : Prop where
  box : Box p
  pos : 0 < p.s

structure Pair (e : ℝ) (p q : Parameters) : Prop where
  ep : 0 < e
  eu : e ≤ 1
  bp : Box p
  bq : Box q
  sp : e ≤ p.s
  sq : e ≤ q.s

variable {e : ℝ} {p q : Parameters} {x y : Obs} {u v : Inc} {k j : ℕ}

namespace Pair

theorem left (h : Pair e p q) : Good p := ⟨h.bp,h.ep.trans_le h.sp⟩
theorem right (h : Pair e p q) : Good q := ⟨h.bq,h.ep.trans_le h.sq⟩

end Pair

def Bd (x : Obs) := ∃ C : ℝ, 0 < C ∧ ∀ p : Parameters, Good p → |x p| ≤ C

def cost (k : ℕ) (e : ℝ) (p q : Parameters) :=
  (e⁻¹)^k * ‖massVec p - massVec q‖

namespace Pair

theorem cost_nonneg (h : Pair e p q) (k : ℕ) : 0 ≤ cost k e p q := by
  have := h.ep
  unfold cost
  positivity

end Pair

def Small (k : ℕ) (u : Inc) := ∃ C : ℝ, 0 < C ∧ ∀ (e : ℝ) (p q : Parameters),
  Pair e p q → |u p q| ≤ C * cost k e p q

structure Rate (k : ℕ) (x : Obs) : Prop where
  bd : Bd x
  diff : Small k (fun p q => x p - x q)

namespace Bd

theorem const (a : ℝ) : Bd (fun _ => a) :=
  ⟨|a|+1,by positivity,fun _ _ => by linarith⟩

theorem add (hx : Bd x) (hy : Bd y) : Bd (fun p => x p + y p) := by
  obtain ⟨A,hA,hX⟩ := hx
  obtain ⟨B,hB,hY⟩ := hy
  exact ⟨A+B,by positivity,fun p hp => (abs_add_le _ _).trans (add_le_add (hX p hp) (hY p hp))⟩

theorem sub (hx : Bd x) (hy : Bd y) : Bd (fun p => x p - y p) := by
  obtain ⟨A,hA,hX⟩ := hx
  obtain ⟨B,hB,hY⟩ := hy
  exact ⟨A+B,by positivity,fun p hp => (abs_sub _ _).trans (add_le_add (hX p hp) (hY p hp))⟩

theorem mul (hx : Bd x) (hy : Bd y) : Bd (fun p => x p * y p) := by
  obtain ⟨A,hA,hX⟩ := hx
  obtain ⟨B,hB,hY⟩ := hy
  refine ⟨A*B,by positivity,fun p hp => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hX p hp) (hY p hp) (abs_nonneg _) hA.le

theorem pow (hx : Bd x) (n : ℕ) : Bd (fun p => x p ^ n) := by
  obtain ⟨A,hA,hX⟩ := hx
  refine ⟨A^n,by positivity,fun p hp => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hX p hp) _

end Bd

end
end GHUX.Condicion.Upper
