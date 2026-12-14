/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralPolar

/-!
# Homogeneous coordinate in t and polynomial of six roots

A homogeneous Horner form is given. With positive coefficients it is strictly positive even on the
faces t = 2/5 and t = 6/5. The base function comes from the centered polynomial with both
insertions null.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Gap
open GHUX.Spectral
noncomputable section

def form (u v : ℝ) : List ℝ → ℝ
  | [] => 0
  | c::cs => u^cs.length*c + v*form u v cs

private theorem form_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u+v)
    (xs : List ℝ) (hne : xs ≠ []) (hh : ∀ c ∈ xs, 0 < c) : 0 < form u v xs := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons c xs ih =>
    have hc := hh c (by simp)
    rw [form]
    by_cases h : xs = []
    · simp [h,form,hc]
    have h' := ih h fun x hx => hh x (List.mem_cons_of_mem _ hx)
    rcases eq_or_lt_of_le hv with hv₀|hv₁
    · rw [← hv₀,zero_mul,add_zero]
      exact mul_pos (pow_pos (by linarith) _) hc
    exact add_pos_of_nonneg_of_pos (mul_nonneg (pow_nonneg hu _) hc.le) (mul_pos hv₁ h')

theorem strict {p : Parameters} (hp : Box p)
    (xs : List ℝ) (hne : xs ≠ []) (hh : ∀ c ∈ xs, 0 < c) :
    0 < form (6-5*p.t) (5*p.t-2) xs := by
  apply form_pos _ _ (by linarith) xs hne hh
  · linarith only [hp.t.2]
  · linarith only [hp.t.1]

/-- The variable y represents x − (4+t²). -/
def base (p : Parameters) (y : ℝ) :=
  y^6 + p.D*y^5 + p.F*y^4 + (-20*p.D*p.h-p.I*p.h)*y^3 +
    (-12*p.F*p.h-160*p.h^2)*y^2 +
    (80*p.D*p.h^2+8*p.I*p.h^2-64*p.t^5)*y +
    16*p.F*p.h^2 + 320*p.h^3 - 8*p.t^5*(8*p.D+8*p.P+p.q*p.r)

def gram (p : Parameters) (x : ℝ) := base p (x-p.A)

theorem gram_at (p : Parameters) (y : ℝ) : gram p (p.A+y) = base p y := by
  rw [gram,add_sub_cancel_left]

end
end GHUX.Spectral.Gap
