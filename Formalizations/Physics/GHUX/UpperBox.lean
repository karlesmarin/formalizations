/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.UpperBounds

/-!
# T7. Boundedness on the box and scale margins

Uniform bounds of the physical and dimensionless polynomials. It is checked that K is at least one
and the separation of the two roots of the first quadratic is quantified.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion.Upper
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

theorem bd_nonneg {x : Obs} {l u : ℝ} (hl : 0 ≤ l) (hu : 0 < u)
    (h : ∀ p : Parameters, Box p → x p ∈ Set.Icc l u) : Bd x := by
  refine ⟨u,hu,fun p hp => ?_⟩
  have hx := h p hp.box
  rw [abs_of_nonneg (hl.trans hx.1)]
  exact hx.2

theorem bd_f : Bd Parameters.f :=
  bd_nonneg (l := 500) (u := 5000) (by norm_num) (by norm_num) (fun _ hp => hp.f)
theorem bd_t : Bd Parameters.t :=
  bd_nonneg (l := 2/5) (u := 6/5) (by norm_num) (by norm_num) (fun _ hp => hp.t)
theorem bd_q : Bd Parameters.q :=
  bd_nonneg (l := 1/10) (u := 2/5) (by norm_num) (by norm_num) (fun _ hp => hp.q)
theorem bd_r : Bd Parameters.r :=
  bd_nonneg (l := 1/5) (u := 1/2) (by norm_num) (by norm_num) (fun _ hp => hp.r)
theorem bd_m : Bd Parameters.m :=
  bd_nonneg (l := 0) (u := 1/25) (by norm_num) (by norm_num) (fun _ hp => hp.m)
theorem bd_a : Bd Parameters.a :=
  bd_nonneg (l := 0) (u := 1/5000) (by norm_num) (by norm_num) (fun _ hp => hp.a)
theorem bd_b : Bd Parameters.b :=
  bd_nonneg (l := 0) (u := 1/100000) (by norm_num) (by norm_num) (fun _ hp => hp.b)

theorem bd_h : Bd Parameters.h := bd_t.pow 2
theorem bd_A : Bd Parameters.A := (Bd.const 4).add bd_h
theorem bd_s : Bd Parameters.s := bd_a.add bd_b
theorem bd_v : Bd Parameters.v := bd_a.mul bd_b
theorem bd_Q : Bd Parameters.Q := bd_q.pow 2
theorem bd_R : Bd Parameters.R := bd_r.pow 2
theorem bd_N : Bd Parameters.N := bd_m.pow 2
theorem bd_P : Bd Parameters.P := bd_Q.add bd_R
theorem bd_D : Bd Parameters.D := (bd_A.sub (Bd.const (1/16))).sub (bd_N.add bd_P)
theorem bd_F : Bd Parameters.F :=
  ((((bd_N.mul bd_R).add (bd_Q.mul bd_R)).sub (bd_A.mul bd_P)).sub
    (bd_q.mul bd_r)).sub ((Bd.const 20).mul bd_h)
theorem bd_I : Bd Parameters.I :=
  (((Bd.const 8).mul bd_P).add (bd_q.mul bd_r)).sub (bd_Q.mul bd_R)
theorem bd_f2 : Bd (fun p => p.f^2) := bd_f.pow 2
theorem bd_Y : Bd Parameters.Y := bd_f2.mul bd_h
theorem bd_V : Bd Parameters.V := bd_f2.mul bd_v
theorem bd_shifted : Bd Parameters.shifted := bd_f2.mul bd_A
theorem bd_U : Bd Parameters.U := bd_shifted.sub bd_V
theorem bd_K : Bd Parameters.K := bd_Y.mul (((Bd.const 8).mul bd_f2).sub bd_V)

variable {p : Parameters}

namespace Good

theorem f2 (hp : Good p) : 1 ≤ p.f^2 :=
  le_trans (by norm_num : (1:ℝ) ≤ 500^2) (pow_le_pow_left₀ (by norm_num) hp.box.f.1 _)

theorem h (hp : Good p) : 4/25 ≤ p.h :=
  le_trans (by norm_num : (4:ℝ)/25 ≤ (2/5)^2) (pow_le_pow_left₀ (by norm_num) hp.box.t.1 _)

theorem Q (hp : Good p) : 1/100 ≤ p.Q :=
  le_trans (by norm_num : (1:ℝ)/100 ≤ (1/10)^2) (pow_le_pow_left₀ (by norm_num) hp.box.q.1 _)

theorem R (hp : Good p) : p.R ≤ 1/4 :=
  le_trans (pow_le_pow_left₀ hp.box.rpos.le hp.box.r.2 2) (by norm_num)

theorem N (hp : Good p) : p.N ≤ 1/625 :=
  le_trans (pow_le_pow_left₀ hp.box.m.1 hp.box.m.2 2) (by norm_num)

theorem K (hp : Good p) : 1 ≤ p.K := by
  have hy : 4/25 ≤ p.Y := by
    exact (one_mul (4/25:ℝ)).symm.le.trans
      (mul_le_mul hp.f2 hp.h (by norm_num) (sq_nonneg _))
  have hk : 7 ≤ 8*p.f^2 - p.V := by
    rw [V, mul_comm (8:ℝ), ← mul_sub]
    exact (one_mul (7:ℝ)).symm.le.trans
      (mul_le_mul hp.f2 (by linarith [hp.box.vbound] : 7 ≤ 8-p.v) (by norm_num) (sq_nonneg _))
  exact le_trans (by norm_num : (1:ℝ) ≤ 4/25*7)
    (mul_le_mul hy hk (by norm_num) (by linarith))

theorem sep (hp : Good p) : 2 ≤ 2*p.shifted - p.V - 4*p.Y := by
  rw [shifted,V,Y,A]
  have h : 2 ≤ 2*(4+p.h)-p.v-4*p.h := by linarith [hp.box.vbound,hp.box.hbound]
  calc
    (2:ℝ) = 1*2 := by norm_num
    _ ≤ p.f^2 * (2*(4+p.h)-p.v-4*p.h) := mul_le_mul hp.f2 h (by norm_num) (sq_nonneg _)
    _ = _ := by ring

end Good

end
end GHUX.Condicion.Upper
