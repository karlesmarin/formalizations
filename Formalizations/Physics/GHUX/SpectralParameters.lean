/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.RingBridge

/-!
# Coordinates of the real box and centered polynomial

The seven dimensionless parameters are specified, except for the scale f in GeV. The coordinates
for the inversion are defined on the whole real space. The exact box is required only for the
bounds and the identification.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
open GHUX.RingMatrix

@[ext] structure Parameters where
  f : ℝ
  t : ℝ
  q : ℝ
  r : ℝ
  m : ℝ
  a : ℝ
  b : ℝ

structure Box (p : Parameters) : Prop where
  f : p.f ∈ Set.Icc (500:ℝ) 5000
  t : p.t ∈ Set.Icc (2/5:ℝ) (6/5)
  q : p.q ∈ Set.Icc (1/10:ℝ) (2/5)
  r : p.r ∈ Set.Icc (1/5:ℝ) (1/2)
  m : p.m ∈ Set.Icc (0:ℝ) (1/25)
  a : p.a ∈ Set.Icc (0:ℝ) (1/5000)
  b : p.b ∈ Set.Icc (0:ℝ) (1/100000)

noncomputable section
namespace Parameters

variable (p : Parameters)

def unitMatrix := model p.m p.t p.q p.r p.a p.b
def physical := (p.f:ℂ) • p.unitMatrix
def h := p.t^2
def A := 4 + p.h
def s := p.a + p.b
def v := p.a * p.b
def Q := p.q^2
def R := p.r^2
def N := p.m^2
def P := p.Q + p.R
def D := p.A - 1/16 - (p.N + p.P)
def F := p.N*p.R + p.Q*p.R - p.A*p.P - p.q*p.r - 20*p.h
def I := 8*p.P + p.q*p.r - p.Q*p.R

/-- The index k numbers in decreasing order the terms
`z^(1-k%2) * (z²-A)^((13-k)/2)` for 0 ≤ k ≤ 13. -/
def center : ℕ → ℝ
  | 0 => 1
  | 1 => -p.s
  | 2 => p.D + p.v
  | 3 => -p.s*(p.D + p.A)
  | 4 => p.F+p.v*(p.D+p.h)
  | 5 => -p.s*(p.D*p.A+p.F+8*p.h)
  | 6 => -20*p.D*p.h-p.I*p.h+p.v*(p.D*p.h+p.F+8*p.h)
  | 7 => p.s*(12*p.D*p.h-p.F*p.A+p.I*p.h-8*p.A*p.h)
  | 8 => -12*p.F*p.h-160*p.h^2+p.v*(-12*p.D*p.h+p.F*p.h-p.I*p.h+12*p.h^2)
  | 9 => p.s*(12*p.D*p.h*p.A+4*p.F*p.h+p.I*p.h*p.A+64*p.h^2)-4*p.b*p.Q*p.h^2
  | 10 => 80*p.D*p.h^2+8*p.I*p.h^2-64*p.t^5 +
    p.v*(-8*p.D*p.h^2-4*p.F*p.h-p.I*p.h^2+4*p.Q*p.h^2-64*p.h^2)
  | 11 => p.s*(-16*p.D*p.h^2+4*p.F*p.h*p.A-16*p.Q*p.h^2+64*p.h^2*p.A) +
    p.b*(-4*p.I*p.h^2-4*p.Q*p.h^3+16*p.R*p.h^2)
  | 12 => 16*p.F*p.h^2 + 320*p.h^3 - 8*p.t^5*(8*p.D+8*p.P+p.q*p.r) +
    p.v*p.h^2*(16*p.D-16*p.P+4*p.I+4*p.A*p.Q)
  | 13 => p.s*p.h^2*(-16*p.N*p.R-16*p.A*(p.D+p.Q)) +
    p.b*p.h^2*(16*p.N*p.R+16*p.A*p.P-4*p.A*p.I)
  | _ => 0

def emit (A : ℝ) (c : ℕ → ℝ) (z : ℂ) : ℂ :=
  let y := z^2-A
  z*(c 0*y^6+c 2*y^5+c 4*y^4+c 6*y^3+c 8*y^2+c 10*y+c 12) +
    (c 1*y^6+c 3*y^5+c 5*y^4+c 7*y^3+c 9*y^2+c 11*y+c 13)

def raw (A : ℝ) (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => c 0
  | 1 => c 1
  | 2 => c 2 - 6*A*c 0
  | 3 => c 3 - 6*A*c 1
  | 4 => c 4 - 5*A*c 2 + 15*A^2*c 0
  | 5 => c 5 - 5*A*c 3 + 15*A^2*c 1
  | 6 => c 6 - 4*A*c 4 + 10*A^2*c 2 - 20*A^3*c 0
  | 7 => c 7 - 4*A*c 5 + 10*A^2*c 3 - 20*A^3*c 1
  | 8 => c 8 - 3*A*c 6 + 6*A^2*c 4 - 10*A^3*c 2 + 15*A^4*c 0
  | 9 => c 9 - 3*A*c 7 + 6*A^2*c 5 - 10*A^3*c 3 + 15*A^4*c 1
  | 10 => c 10 - 2*A*c 8 + 3*A^2*c 6 - 4*A^3*c 4 + 5*A^4*c 2 - 6*A^5*c 0
  | 11 => c 11 - 2*A*c 9 + 3*A^2*c 7 - 4*A^3*c 5 + 5*A^4*c 3 - 6*A^5*c 1
  | 12 => c 12 - A*c 10 + A^2*c 8 - A^3*c 6 + A^4*c 4 - A^5*c 2 + A^6*c 0
  | 13 => c 13 - A*c 11 + A^2*c 9 - A^3*c 7 + A^4*c 5 - A^5*c 3 + A^6*c 1
  | _ => 0

def data (k : ℕ) := p.f ^ k * raw p.A p.center k

end Parameters
end
end GHUX.Spectral
