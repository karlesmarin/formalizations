/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralPrefix

/-!
# The four initial quotients of the inversion

The identities of orders 1, 3, 5 and 7 are proved without divisions on the real box and without
sign hypotheses. The identification of scale and center does require the box and that the sum of
the insertions be positive.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Box

variable {p : Parameters} (hp : Box p)

include hp in
theorem fpos : 0 < p.f := lt_of_lt_of_le (by norm_num) hp.f.1

include hp in
theorem tpos : 0 < p.t := lt_of_lt_of_le (by norm_num) hp.t.1

include hp in
theorem qpos : 0 < p.q := lt_of_lt_of_le (by norm_num) hp.q.1

include hp in
theorem rpos : 0 < p.r := lt_of_lt_of_le (by norm_num) hp.r.1

include hp in
theorem hpos : 0 < p.h := pow_pos hp.tpos _

include hp in
theorem hbound : p.h ≤ 36/25 := by
  exact (pow_le_pow_left₀ hp.tpos.le hp.t.2 2).trans (by norm_num)

include hp in
theorem vbound : p.v ≤ 1/500000000 := by
  exact (mul_le_mul hp.a.2 hp.b.2 hp.b.1 (by norm_num)).trans (by norm_num)

end Box

namespace Parameters
noncomputable section

variable (p : Parameters)

def S := p.f*p.s
def V := p.f^2*p.v
def Y := p.f^2*p.h
def shifted := p.f^2*p.A
def U := p.shifted-p.V
def K := p.Y*(8*p.f^2-p.V)

theorem read1 : p.data 1 = -p.S := by
  simp [data,raw,center,S]

theorem read3 : p.data 3 = p.data 1 * (p.data 2+p.U) := by
  simp only [data,raw,center,U,shifted,V]
  ring

theorem read5 : p.data 5 = p.data 1*p.data 4 + p.U*p.data 3 + p.K*p.data 1 := by
  simp only [data,raw,center,U,shifted,V,K,Y,A]
  ring

theorem read7 : p.data 7 = p.data 1*p.data 6 + p.U*p.data 5 + p.K*p.data 3 +
    p.K*p.shifted*p.data 1 := by
  simp only [data,raw,center,U,shifted,V,K,Y,A]
  ring

variable {p q : Parameters}

theorem K_pos (hp : Box p) : 0 < p.K := by
  have hf := pow_pos hp.fpos 2
  exact mul_pos (mul_pos hf hp.hpos) (sub_pos.mpr <| by
    rw [V,mul_comm (8:ℝ)]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hp.vbound (by norm_num)) hf)

theorem separation (hp : Box p) : 4*p.Y < 2*p.shifted-p.V := by
  rw [Y,shifted,V,A]
  have h : 0 < (8-2*p.h-p.v) := by linarith [hp.hbound,hp.vbound]
  linarith only [mul_pos (pow_pos hp.fpos 2) h]

structure SameScale (p q : Parameters) : Prop where
  f : p.f = q.f
  t : p.t = q.t
  s : p.s = q.s
  v : p.v = q.v

theorem scale_eq (hp : Box p) (hq : Box q) (hs : 0 < p.s)
    (hd : Prefix p q 7) : SameScale p q := by
  have hc : p.data 1 ≠ 0 := by
    rw [read1,S]
    exact neg_ne_zero.mpr (mul_pos hp.fpos hs).ne'
  have hu : p.U = q.U := by
    have e := hd 3 (by decide)
    rw [read3,read3,← hd 1 (by decide),← hd 2 (by decide)] at e
    exact add_left_cancel (mul_left_cancel₀ hc e)
  have hk : p.K = q.K := by
    have e := hd 5 (by decide)
    rw [read5,read5,← hd 1 (by decide),← hd 4 (by decide),← hd 3 (by decide),← hu] at e
    exact mul_right_cancel₀ hc (add_left_cancel e)
  have ha : p.shifted = q.shifted := by
    have e := hd 7 le_rfl
    rw [read7,read7,← hd 1 (by decide),← hd 6 (by decide),← hd 3 (by decide),
      ← hd 5 (by decide),← hu,← hk] at e
    exact mul_left_cancel₀ (K_pos hp).ne' (mul_right_cancel₀ hc (add_left_cancel e))
  have hv : p.V = q.V := by
    rw [U,U,← ha] at hu
    exact sub_right_inj.mp hu
  have add_eq (r : Parameters) : 2*(r.shifted-r.Y) = 8*r.f^2 := by
    rw [shifted,A,Y]; ring
  have hy : p.Y = q.Y := by
    have hh := separation hq
    rw [← ha,← hv] at hh
    have hpos : 0 < 2*p.shifted-p.V-2*(p.Y+q.Y) := by
      linarith only [separation hp,hh]
    have he : (2*p.shifted-p.V-2*(p.Y+q.Y))*(p.Y-q.Y) = 0 := by
      rw [K,K,← add_eq p,← add_eq q,← ha,← hv] at hk
      linear_combination hk
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hpos.ne')
  have hf₂ : p.f^2 = q.f^2 := by
    have e := add_eq q
    rw [← hy,← ha,add_eq] at e
    linarith only [e]
  have hf : p.f = q.f := by nlinarith only [hf₂,hp.fpos,hq.fpos]
  have h₀ := pow_ne_zero 2 hq.fpos.ne'
  rw [Y,Y,hf₂] at hy
  rw [V,V,hf₂] at hv
  have ht := mul_left_cancel₀ h₀ hy
  unfold h at ht
  have es := hd 1 (by decide)
  rw [read1,read1,S,S,hf] at es
  exact ⟨hf,by nlinarith only [ht,hp.tpos,hq.tpos],
    mul_left_cancel₀ hq.fpos.ne' (neg_inj.mp es),mul_left_cancel₀ h₀ hv⟩

end
end Parameters
end GHUX.Spectral
