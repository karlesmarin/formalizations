/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Secant and tangent directions of the phase torus

Formalizes `th:secantes` for the torus (u,v,u*v), with u and v of modulus one. The orientation of
the line chooses the order of the endpoints of the chord. The scalar half-length t is positive
for a chord and zero for a tangent vector. The Heron area fixes t and determines the two
midpoints if the three components of the direction are nonzero. Directions with zeros are treated
too. The result is geometric and assumes no detector data.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open scoped ComplexConjugate

namespace GHUX.Secant

noncomputable section

/-- The Heron product of the three moduli. -/
def H (a b c : ℂ) : ℝ :=
  (‖a‖+‖b‖+‖c‖)*(‖b‖+‖c‖-‖a‖)*(‖c‖+‖a‖-‖b‖)*(‖a‖+‖b‖-‖c‖)

/-- Cubic obstruction. -/
def P (a b c : ℂ) : ℝ := (a*b*conj c).re

/-- Oriented pairs of endpoints. The direction is nonzero and t > 0 when speaking of a chord. -/
def Endpoints (a b c : ℂ) (t : ℝ) (u v u' v' : ℂ) : Prop :=
  Complex.normSq u = 1 ∧ Complex.normSq v = 1 ∧
  Complex.normSq u' = 1 ∧ Complex.normSq v' = 1 ∧
  u-u' = 2*(t : ℂ)*a ∧ v-v' = 2*(t : ℂ)*b ∧ u*v-u'*v' = 2*(t : ℂ)*c

/-- Tangent vectors in the parametrization by the phases. -/
def Tangent (a b c : ℂ) : Prop :=
  ∃ (u v : ℂ) (r s : ℝ), Complex.normSq u = 1 ∧ Complex.normSq v = 1 ∧
    a = Complex.I * r * u ∧ b = Complex.I * s * v ∧
    c = Complex.I * (↑(r+s : ℝ)) * u * v

/-- The conditions of the circle at its midpoint. -/
def Mid (a u : ℂ) (t : ℝ) : Prop :=
  (u*conj a).re = 0 ∧ Complex.normSq u + t^2 * Complex.normSq a = 1

/-- Compatibility of the two midpoints with the third coordinate. -/
def Fiber (a b c : ℂ) (t : ℝ) (u v : ℂ) : Prop :=
  Mid a u t ∧ Mid b v t ∧ a*v+b*u = c

variable {a b c u v u' v' : ℂ} {t : ℝ}

theorem heron_polynomial (a b c : ℂ) :
    H a b c = 4 * Complex.normSq b * Complex.normSq c -
      (Complex.normSq c + Complex.normSq b - Complex.normSq a)^2 := by
  unfold H
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  ring

private theorem mid_iff (ht : 0 < t) :
    Mid a u t ↔ Complex.normSq (u+(t:ℂ)*a) = 1 ∧ Complex.normSq (u-(t:ℂ)*a) = 1 := by
  unfold Mid
  have hr : (u * conj ((t:ℂ) * a)).re = t * (u * conj a).re := by
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_re]
    simp
  rw [Complex.normSq_add, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,hr]
  constructor
  · rintro ⟨hu,hn⟩
    rw [hu]
    constructor <;> linarith only [hn]
  · rintro ⟨h₁,h₂⟩
    refine ⟨?_,by linarith only [h₁,h₂]⟩
    apply mul_left_cancel₀ ht.ne'
    linarith only [h₁,h₂]

private theorem from_mid (ht : 0 < t) (h : Fiber a b c t u v) :
    Endpoints a b c t (u+(t:ℂ)*a) (v+(t:ℂ)*b) (u-(t:ℂ)*a) (v-(t:ℂ)*b) := by
  obtain ⟨hu,hv,he⟩ := h
  obtain ⟨h₁,h₂⟩ := (mid_iff ht).mp hu
  obtain ⟨h₃,h₄⟩ := (mid_iff ht).mp hv
  refine ⟨h₁,h₃,h₂,h₄,by ring,by ring,?_⟩
  rw [← he]; ring

private theorem to_mid (ht : 0 < t) (h : Endpoints a b c t u v u' v') :
    ∃ x y, Fiber a b c t x y ∧
      u = x+(t:ℂ)*a ∧ v = y+(t:ℂ)*b ∧ u' = x-(t:ℂ)*a ∧ v' = y-(t:ℂ)*b := by
  obtain ⟨hu,hv,hu',hv',ha,hb,hc⟩ := h
  let x := u-(t:ℂ)*a
  let y := v-(t:ℂ)*b
  have h₁ : u = x+(t:ℂ)*a := by unfold x; ring
  have h₂ : v = y+(t:ℂ)*b := by unfold y; ring
  have h₃ : u' = x-(t:ℂ)*a := by unfold x; linear_combination -ha
  have h₄ : v' = y-(t:ℂ)*b := by unfold y; linear_combination -hb
  refine ⟨x,y,⟨(mid_iff ht).mpr ⟨h₁ ▸ hu,h₃ ▸ hu'⟩,
    (mid_iff ht).mpr ⟨h₂ ▸ hv,h₄ ▸ hv'⟩,?_⟩,h₁,h₂,h₃,h₄⟩
  rw [h₁,h₂,h₃,h₄] at hc
  apply mul_left_cancel₀ (show 2*(t:ℂ) ≠ 0 from
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'))
  linear_combination hc

private theorem pure_imag {x y : ℂ} (hy : y ≠ 0) :
    (x*conj y).re = 0 ↔ ∃ z : ℝ, x = Complex.I * z * y := by
  constructor
  · intro h
    have hz : (x/y).re = 0 := by
      rw [Complex.div_re, ← add_div]
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at h
      rw [h,zero_div]
    refine ⟨(x/y).im,?_⟩
    have hh : x/y = Complex.I * ((x/y).im:ℂ) := by
      apply Complex.ext <;> simp [hz]
    exact (div_eq_iff hy).mp hh
  · rintro ⟨z,rfl⟩
    rw [mul_assoc,Complex.mul_conj]
    simp

private theorem symmetric (x y : ℂ) : (x*conj y).re = (y*conj x).re := by
  rw [Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_re,
    Complex.conj_im,Complex.conj_im]; ring

private theorem mid_zero :
    Mid a u 0 ↔ Complex.normSq u = 1 ∧ ∃ r : ℝ, a = Complex.I * r * u := by
  simp only [Mid,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,symmetric u a]
  constructor
  · rintro ⟨ha,hu⟩
    have hne : u ≠ 0 := fun h => by simp [h] at hu
    exact ⟨hu,(pure_imag hne).mp ha⟩
  · rintro ⟨hu,ha⟩
    have hne : u ≠ 0 := fun h => by simp [h] at hu
    exact ⟨(pure_imag hne).mpr ha,hu⟩

private theorem tangent_iff_fiber :
    Tangent a b c ↔ ∃ u v, Fiber a b c 0 u v := by
  constructor
  · rintro ⟨x,y,r,s,hx,hy,ha,hb,hc⟩
    refine ⟨x,y,(mid_zero.mpr ⟨hx,r,ha⟩),(mid_zero.mpr ⟨hy,s,hb⟩),?_⟩
    rw [ha,hb,hc,Complex.ofReal_add]; ring
  · rintro ⟨x,y,hx,hy,he⟩
    obtain ⟨h₁,r,ha⟩ := mid_zero.mp hx
    obtain ⟨h₂,s,hb⟩ := mid_zero.mp hy
    refine ⟨x,y,r,s,h₁,h₂,ha,hb,?_⟩
    rw [← he,ha,hb,Complex.ofReal_add]; ring

private theorem sq_rot (r : ℝ) (x : ℂ) :
    Complex.normSq (Complex.I * r * x) = Complex.normSq x * r^2 := by
  rw [Complex.normSq_mul,Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal]
  ring

private theorem mid_nonzero (ha : a ≠ 0) :
    Mid a u t ↔ ∃ r : ℝ, u = Complex.I * r * a ∧ Complex.normSq a * (t^2 + r^2) = 1 := by
  rw [Mid,pure_imag ha]
  constructor
  · rintro ⟨⟨r,rfl⟩,hr⟩
    rw [sq_rot] at hr
    exact ⟨r,rfl,by linarith only [hr]⟩
  · rintro ⟨r,rfl,hr⟩
    refine ⟨⟨r,rfl⟩,?_⟩
    rw [sq_rot]
    linarith only [hr]

private theorem fiber_nonzero (ha : a ≠ 0) (hb : b ≠ 0) :
    Fiber a b c t u v ↔ ∃ r s : ℝ,
      u = Complex.I * r * a ∧ v = Complex.I * s * b ∧
      Complex.normSq a * (t^2+r^2) = 1 ∧ Complex.normSq b * (t^2+s^2) = 1 ∧
      c = Complex.I * (↑(r+s : ℝ)) * (a*b) := by
  rw [Fiber,mid_nonzero ha,mid_nonzero hb]
  constructor
  · rintro ⟨⟨r,rfl,hr⟩,⟨s,rfl,hs⟩,he⟩
    refine ⟨r,s,rfl,rfl,hr,hs,?_⟩
    rw [← he,Complex.ofReal_add]; ring
  · rintro ⟨r,s,rfl,rfl,hr,hs,rfl⟩
    refine ⟨⟨r,rfl,hr⟩,⟨s,rfl,hs⟩,?_⟩
    rw [Complex.ofReal_add]; ring

/-- The Heron product measures the length of the chord, also if it is tangent or if the third
coefficient of the direction is zero. -/
private theorem metric {A B C d r s : ℝ} (hd : C = A*B*d^2) (hrs : d = r+s)
    (hr : A*(t^2+r^2)=1) (hs : B*(t^2+s^2)=1) :
    C+B-A = 2*A*B*d*r ∧ 4*B*C - (C+B-A)^2 = 4*A*B*C*t^2 := by
  have h : C+B-A = 2*A*B*d*r := by
    rw [hd,hrs]
    linear_combination -B*hr + A*hs
  refine ⟨h,?_⟩
  rw [h,hd]
  linear_combination -4*A*B^2*d^2 * hr

private theorem metric_exists {A B C d : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hd : C = A*B*d^2)
    (hH : 4*B*C - (C+B-A)^2 = 4*A*B*C*t^2) :
    ∃ r s : ℝ, d = r+s ∧ A*(t^2+r^2)=1 ∧ B*(t^2+s^2)=1 := by
  have hd0 : d ≠ 0 := by intro h; rw [h] at hd; simp at hd; exact hC.ne' hd
  let r := (C+B-A)/(2*A*B*d)
  have he : C+B-A = 2*A*B*d*r := by
    unfold r
    rw [mul_div_cancel₀ _ (by positivity)]
  have he' : (C+B-A)^2 = 4*A*B*C*r^2 := by rw [he,hd]; ring
  have hr : A*(t^2+r^2)=1 := by
    apply mul_left_cancel₀ (show 4*B*C ≠ 0 by positivity)
    linear_combination -hH - he'
  have hs : B*(t^2+(d-r)^2)=1 := by
    apply mul_left_cancel₀ hA.ne'
    linear_combination B*hr + he - hd
  exact ⟨r,d-r,by ring,hr,hs⟩

private theorem determine_d {d d' : ℝ} (hab : a*b ≠ 0)
    (hd : c = Complex.I * d * (a*b)) (hd' : c = Complex.I * d' * (a*b)) :
    d = d' :=
  Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero
    (mul_right_cancel₀ hab (hd.symm.trans hd')))

/-- Direct direction of the metric criterion when a and b are nonzero. -/
theorem metric_from_fiber (ha : a ≠ 0) (hb : b ≠ 0) (h : Fiber a b c t u v) :
    P a b c = 0 ∧ H a b c = 4*Complex.normSq a*Complex.normSq b*Complex.normSq c*t^2 := by
  obtain ⟨r,s,_,_,hr,hs,he⟩ := (fiber_nonzero ha hb).mp h
  have hd : Complex.normSq c = Complex.normSq a * Complex.normSq b * (r+s)^2 := by
    rw [he,sq_rot,Complex.normSq_mul]
  rw [P,symmetric,heron_polynomial]
  exact ⟨(pure_imag (mul_ne_zero ha hb)).mpr ⟨r+s,he⟩,(metric hd rfl hr hs).2⟩

private theorem reverse_metric (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : P a b c = 0)
    (hH : H a b c = 4*Complex.normSq a*Complex.normSq b*Complex.normSq c*t^2) :
    ∃ u v, Fiber a b c t u v := by
  rw [P,symmetric,pure_imag (mul_ne_zero ha hb)] at hp
  obtain ⟨d,hd⟩ := hp
  have he : Complex.normSq c = Complex.normSq a * Complex.normSq b * d^2 := by
    rw [hd,sq_rot,Complex.normSq_mul]
  rw [heron_polynomial] at hH
  obtain ⟨r,s,h,hr,hs⟩ := metric_exists (Complex.normSq_pos.mpr ha)
    (Complex.normSq_pos.mpr hb) (Complex.normSq_pos.mpr hc) he hH
  rw [h] at hd
  exact ⟨_,_,(fiber_nonzero ha hb).mpr ⟨r,s,rfl,rfl,hr,hs,hd⟩⟩

private theorem fiber_swap (h : Fiber a b c t u v) : Fiber b a c t v u :=
  ⟨h.2.1,h.1,(add_comm _ _).trans h.2.2⟩

private theorem swap_H (a b c : ℂ) : H b a c = H a b c := by unfold H; ring

private theorem fiber_at_zero (h : Fiber 0 b c t u v) :
    P 0 b c = 0 ∧ H 0 b c = 0 := by
  obtain ⟨⟨_,hu⟩,_,he⟩ := h
  simp at hu he
  rw [P,heron_polynomial,← he,Complex.normSq_mul,hu]
  simp
  ring

/-- The cubic case and the Heron formula are common to the three degenerate forms and to the
chords with three nonzero components. -/
theorem metric_all (h : Fiber a b c t u v) :
    P a b c = 0 ∧ H a b c = 4*Complex.normSq a*Complex.normSq b*Complex.normSq c*t^2 := by
  by_cases ha : a = 0
  · subst a
    simpa using fiber_at_zero h
  by_cases hb : b = 0
  · subst b
    have hh := (fiber_at_zero (fiber_swap h)).2
    rw [swap_H] at hh
    simp [P,hh]
  exact metric_from_fiber ha hb h

private theorem circle_solutions (ha : a ≠ 0) :
    (∃ r : ℝ, Complex.normSq a * ((0:ℝ)^2+r^2) = 1) ∧
    ∃ t : ℝ, 0 < t ∧ Complex.normSq a*(t^2+(0:ℝ)^2) = 1 := by
  have hn := Complex.normSq_pos.mpr ha
  have hs : Complex.normSq a * (Real.sqrt ((Complex.normSq a)⁻¹))^2 = 1 := by
    rw [Real.sq_sqrt (by positivity),mul_inv_cancel₀ hn.ne']
  exact ⟨⟨Real.sqrt ((Complex.normSq a)⁻¹),by simpa only [zero_pow (by decide : 2 ≠ 0),zero_add] using hs⟩,
    ⟨Real.sqrt ((Complex.normSq a)⁻¹),by positivity,by simpa using hs⟩⟩

private theorem null_a (hb : b ≠ 0) (hh : H 0 b c = 0) :
    (∃ u v, Fiber 0 b c 0 u v) ∧ (∃ t : ℝ, 0 < t ∧ ∃ u v, Fiber 0 b c t u v) := by
  rw [heron_polynomial,map_zero] at hh
  have hnorm : Complex.normSq c = Complex.normSq b := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith only [hh]
  have aux (t s : ℝ) (he : Complex.normSq b*(t^2+s^2)=1) :
      ∃ u v, Fiber 0 b c t u v := by
    refine ⟨c/b,Complex.I * s * b,?_,(mid_nonzero hb).mpr ⟨s,rfl,he⟩,?_⟩
    · simp [Mid,hnorm,(Complex.normSq_pos.mpr hb).ne']
    · rw [zero_mul,zero_add,mul_div_cancel₀ _ hb]
  obtain ⟨⟨s,hs⟩,t,ht,ht'⟩ := circle_solutions hb
  exact ⟨aux 0 s hs,t,ht,aux t 0 ht'⟩

private theorem null_c (ha : a ≠ 0) (hb : b ≠ 0) (hh : H a b 0 = 0) :
    (∃ u v, Fiber a b 0 0 u v) ∧ (∃ t : ℝ, 0 < t ∧ ∃ u v, Fiber a b 0 t u v) := by
  rw [heron_polynomial,map_zero] at hh
  have hnorm : Complex.normSq b = Complex.normSq a := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith only [hh]
  have aux (t s : ℝ) (he : Complex.normSq a*(t^2+s^2)=1) :
      ∃ u v, Fiber a b 0 t u v := by
    exact ⟨_,_,(fiber_nonzero ha hb).mpr
      ⟨s,-s,rfl,rfl,he,by rwa [hnorm,neg_sq],by simp⟩⟩
  obtain ⟨⟨s,hs⟩,t,ht,ht'⟩ := circle_solutions ha
  exact ⟨aux 0 s hs,t,ht,aux t 0 ht'⟩

private theorem degenerate (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hz : a*b*c = 0)
    (hh : H a b c = 0) :
    (∃ u v, Fiber a b c 0 u v) ∧ (∃ t : ℝ, 0 < t ∧ ∃ u v, Fiber a b c t u v) := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hc : c ≠ 0 := by simpa using hn
      rw [heron_polynomial, map_zero, mul_zero, zero_mul, zero_sub, add_zero, sub_zero] at hh
      exact False.elim ((sq_pos_of_pos (Complex.normSq_pos.mpr hc)).ne'
        (neg_eq_zero.mp hh))
    exact null_a hb hh
  by_cases hb : b = 0
  · subst b
    rw [← swap_H] at hh
    obtain ⟨⟨x,y,h⟩,t,ht,x',y',h'⟩ := null_a ha hh
    exact ⟨⟨y,x,fiber_swap h⟩,t,ht,y',x',fiber_swap h'⟩
  have hc := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero ha hb)
  subst c
  exact null_c ha hb hh

private theorem nondegenerate (ha : a*b*c ≠ 0) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  simpa only [ne_eq,mul_eq_zero,not_or,and_assoc] using ha

private theorem recover_mid {t' : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : Fiber a b c t u v) (h' : Fiber a b c t' u' v') : u = u' ∧ v = v' := by
  obtain ⟨r,s,rfl,rfl,hr,hs,he⟩ := (fiber_nonzero ha hb).mp h
  obtain ⟨r',s',rfl,rfl,hr',hs',he'⟩ := (fiber_nonzero ha hb).mp h'
  have eq := determine_d (mul_ne_zero ha hb) he he'
  have hn : r+s ≠ 0 := by intro hf; rw [hf] at he; simp at he; exact hc he
  have hd : Complex.normSq c = Complex.normSq a * Complex.normSq b * (r+s)^2 := by
    rw [he,sq_rot,Complex.normSq_mul]
  have h₁ := (metric hd rfl hr hs).1
  have h₂ := (metric hd eq hr' hs').1
  have hx : r = r' := mul_left_cancel₀ (by
    have hA := Complex.normSq_pos.mpr ha
    have hB := Complex.normSq_pos.mpr hb
    positivity) (h₁.symm.trans h₂)
  have hy : s = s' := by linarith only [eq,hx]
  rw [hx,hy]
  exact ⟨rfl,rfl⟩

private theorem strict_nonzero (hh : 0 < H a b c) : a*b*c ≠ 0 := by
  intro h
  rw [heron_polynomial] at hh
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with ha|hb
    · subst a
      rw [map_zero] at hh
      nlinarith only [hh,sq_nonneg (Complex.normSq b - Complex.normSq c)]
    · subst b
      rw [map_zero] at hh
      nlinarith only [hh,sq_nonneg (Complex.normSq c - Complex.normSq a)]
  · subst c
    rw [map_zero] at hh
    nlinarith only [hh,sq_nonneg (Complex.normSq b - Complex.normSq a)]

/-- T23, tangent case. The direction is given in the coordinates of the torus. -/
theorem tangent_iff (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Tangent a b c ↔ P a b c = 0 ∧ H a b c = 0 := by
  rw [tangent_iff_fiber]
  constructor
  · rintro ⟨x,y,h⟩
    simpa using metric_all h
  · rintro ⟨hp,hh⟩
    by_cases hz : a*b*c = 0
    · exact (degenerate hn hz hh).1
    obtain ⟨ha,hb,hc⟩ := nondegenerate hz
    exact reverse_metric ha hb hc hp (by simp [hh])

/-- T23, secant case. The last condition is equivalent to the product of the three moduli being
zero, since the modulus is multiplicative. -/
theorem secant_iff (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (∃ (t : ℝ), 0 < t ∧ ∃ x y x' y', Endpoints a b c t x y x' y') ↔
      (P a b c = 0 ∧ 0 < H a b c) ∨ (P a b c = 0 ∧ H a b c = 0 ∧ a*b*c = 0) := by
  constructor
  · rintro ⟨s,hs,x,y,x',y',he⟩
    obtain ⟨z,w,hf,_⟩ := to_mid hs he
    obtain ⟨hp,hh⟩ := metric_all hf
    by_cases hz : a*b*c = 0
    · right
      refine ⟨hp,?_,hz⟩
      rw [show 4*Complex.normSq a*Complex.normSq b*Complex.normSq c =
          4*Complex.normSq (a*b*c) by rw [map_mul,map_mul]; ring,hz,map_zero] at hh
      simpa using hh
    obtain ⟨ha,hb,hc⟩ := nondegenerate hz
    have h₁ := Complex.normSq_pos.mpr ha
    have h₂ := Complex.normSq_pos.mpr hb
    have h₃ := Complex.normSq_pos.mpr hc
    exact Or.inl ⟨hp,by rw [hh]; positivity⟩
  · intro h
    suffices E : ∃ t : ℝ, 0 < t ∧ ∃ x y, Fiber a b c t x y by
      obtain ⟨s,hs,x,y,he⟩ := E
      exact ⟨s,hs,_,_,_,_,from_mid hs he⟩
    rcases h with ⟨hp,hh⟩|⟨_,hh,hz⟩
    · obtain ⟨ha,hb,hc⟩ := nondegenerate (strict_nonzero hh)
      let D := 4 * Complex.normSq a * Complex.normSq b * Complex.normSq c
      have hD : 0 < D := by
        have h₁ := Complex.normSq_pos.mpr ha
        have h₂ := Complex.normSq_pos.mpr hb
        have h₃ := Complex.normSq_pos.mpr hc
        unfold D; positivity
      exact ⟨Real.sqrt (H a b c / D),by positivity,reverse_metric ha hb hc hp (by
        rw [Real.sq_sqrt (by positivity)]
        exact (mul_div_cancel₀ _ hD.ne').symm)⟩
    exact (degenerate hn hz hh).2

/-- T23, uniqueness of the ordered pair once the sense of the line is fixed. The change of
orientation only swaps the endpoints. -/
theorem unique_endpoints {x y x' y' : ℂ} {s : ℝ} (hh : 0 < H a b c)
    (ht : 0 < t) (hs : 0 < s) (h : Endpoints a b c t u v u' v')
    (h' : Endpoints a b c s x y x' y') :
    t = s ∧ u = x ∧ v = y ∧ u' = x' ∧ v' = y' := by
  obtain ⟨ha,hb,hc⟩ := nondegenerate (strict_nonzero hh)
  obtain ⟨z,w,hf,rfl,rfl,rfl,rfl⟩ := to_mid ht h
  obtain ⟨z',w',hf',rfl,rfl,rfl,rfl⟩ := to_mid hs h'
  obtain ⟨rfl,rfl⟩ := recover_mid ha hb hc hf hf'
  have h₁ := Complex.normSq_pos.mpr ha
  have h₂ := Complex.normSq_pos.mpr hb
  have h₃ := Complex.normSq_pos.mpr hc
  have hsq : t^2 = s^2 := mul_left_cancel₀ (by positivity)
    ((metric_all hf).2.symm.trans (metric_all hf').2)
  have he : t = s := by nlinarith only [ht,hs,hsq]
  subst s
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end
end GHUX.Secant
