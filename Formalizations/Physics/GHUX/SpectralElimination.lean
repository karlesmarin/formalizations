/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralSlots

/-!
# Exact elimination of the first five rows

The six remaining minors of the ring with two insertions are evaluated. The Laplace steps are
checked by reduction of the lists or by an absent column. The final factored form is an identity
for independent complex variables, without restrictions of the box.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Spectral
open Matrix GHUX.RingMatrix GHUX.Sparse
open scoped ComplexConjugate

variable (m t q r a b z : ℂ)

def pathA :=
  let h := t^2
  let y := z^2-(4+h)
  a*b*(h^2*y-4*h^2+2*h*y^2-4*h*y+y^3) +
    (h+y)*y^3-12*h*y^2-8*h^2*y+16*h^2+
    z*(-(a+b)*(h*y^2-4*h*y+y^3)+4*b*h^2)

def pathB :=
  let h := t^2
  let y := z^2-(4+h)
  t*(-(y*z)*(a*b*(h+y)-8*h+y^2)+(a+b)*y^2*z^2-4*b*h^2)

def pathC :=
  pathB t a b z + 4*a*b*t^3*z - 16*(a+b)*t^3 - 4*b*t^3*(z^2-(4+t^2))

def pathD :=
  let h := t^2
  let y := z^2-(4+h)
  h*(-z*((a+b)*(y^2+4*y)-4*b*h)+a*b*y*z^2-8*h*y-16*h+y^3+4*y^2)

def expansion :=
  z*((m^2+q^2)*r^2-m^2*z^2+4*m^2-q^2*z^2-q*r-r^2*z^2+z^4-65/16*z^2+1/4) *
    pathA t a b z +
  t*z^2*(-m^2-q^2+z^2-1/16)*pathB t a b z -
  32*t^5*z*(-2*m^2+q*r/4+2*z^2-1/8) +
  t*(m^2*r^2-(m^2+r^2)*z^2+z^4-z^2/16)*pathC t a b z +
  t^2*z*(-m^2+z^2-1/16)*pathD t a b z

private theorem step1 :
    listed (entry m t q r a b z) [10] [10] =
      (z-b)*(1) + 0 := by rfl

private theorem step2 :
    listed (entry m t q r a b z) [10] [4] =
      (-2)*(1) + 0 := by rfl

private theorem step3 :
    listed (entry m t q r a b z) [4,10] [4,10] =
      (z-a)*(listed (entry m t q r a b z) [10] [10]) +
      ((-(-2))*(listed (entry m t q r a b z) [10] [4]) + 0) := by rfl

private theorem step4 :
    listed (entry m t q r a b z) [10] [11] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step5 :
    listed (entry m t q r a b z) [4,10] [11,10] =
      (-(-t))*(listed (entry m t q r a b z) [10] [10]) +
      ((-(-2))*(listed (entry m t q r a b z) [10] [11]) + 0) := by rfl

private theorem step6 :
    listed (entry m t q r a b z) [11,4,10] [11,4,10] =
      (z)*(listed (entry m t q r a b z) [4,10] [4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [4,10] [11,10]) + 0) := by rfl

private theorem step7 :
    listed (entry m t q r a b z) [4,10] [5,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step8 :
    listed (entry m t q r a b z) [11,4,10] [5,4,10] =
      (-2)*(listed (entry m t q r a b z) [4,10] [4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [4,10] [5,10]) + 0) := by rfl

private theorem step9 :
    listed (entry m t q r a b z) [5,11,4,10] [5,11,4,10] =
      (z)*(listed (entry m t q r a b z) [11,4,10] [11,4,10]) +
      ((-(-2))*(listed (entry m t q r a b z) [11,4,10] [5,4,10]) + 0) := by rfl

private theorem step10 :
    listed (entry m t q r a b z) [11,4,10] [12,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step11 :
    listed (entry m t q r a b z) [5,11,4,10] [12,11,4,10] =
      (-(-t))*(listed (entry m t q r a b z) [11,4,10] [11,4,10]) +
      ((-(-2))*(listed (entry m t q r a b z) [11,4,10] [12,4,10]) + 0) := by rfl

private theorem step12 :
    listed (entry m t q r a b z) [12,5,11,4,10] [12,5,11,4,10] =
      (z)*(listed (entry m t q r a b z) [5,11,4,10] [5,11,4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [5,11,4,10] [12,11,4,10]) + 0) := by rfl

private theorem step13 :
    listed (entry m t q r a b z) [10] [3] =
      (-(-t))*(1) + 0 := by rfl

private theorem step14 :
    listed (entry m t q r a b z) [4,10] [3,4] =
      (-(z-a))*(listed (entry m t q r a b z) [10] [3]) + 0 := by rfl

private theorem step15 :
    listed (entry m t q r a b z) [4,10] [3,11] =
      (-(-(-t)))*(listed (entry m t q r a b z) [10] [3]) + 0 := by rfl

private theorem step16 :
    listed (entry m t q r a b z) [11,4,10] [3,11,4] =
      (-(z))*(listed (entry m t q r a b z) [4,10] [3,4]) +
      ((-(-t))*(listed (entry m t q r a b z) [4,10] [3,11]) + 0) := by rfl

private theorem step17 :
    listed (entry m t q r a b z) [4,10] [3,5] = 0 :=
  absent _ _ _ rfl ⟨1,by decide⟩ rfl

private theorem step18 :
    listed (entry m t q r a b z) [11,4,10] [3,5,4] =
      (-(-2))*(listed (entry m t q r a b z) [4,10] [3,4]) +
      ((-(-t))*(listed (entry m t q r a b z) [4,10] [3,5]) + 0) := by rfl

private theorem step19 :
    listed (entry m t q r a b z) [5,11,4,10] [3,5,11,4] =
      (-(z))*(listed (entry m t q r a b z) [11,4,10] [3,11,4]) +
      ((-2)*(listed (entry m t q r a b z) [11,4,10] [3,5,4]) + 0) := by rfl

private theorem step20 :
    listed (entry m t q r a b z) [11,4,10] [3,12,4] = 0 :=
  absent _ _ _ rfl ⟨1,by decide⟩ rfl

private theorem step21 :
    listed (entry m t q r a b z) [5,11,4,10] [3,12,11,4] =
      (-(-(-t)))*(listed (entry m t q r a b z) [11,4,10] [3,11,4]) +
      ((-2)*(listed (entry m t q r a b z) [11,4,10] [3,12,4]) + 0) := by rfl

private theorem step22 :
    listed (entry m t q r a b z) [12,5,11,4,10] [3,12,5,11,4] =
      (-(z))*(listed (entry m t q r a b z) [5,11,4,10] [3,5,11,4]) +
      ((-(-t))*(listed (entry m t q r a b z) [5,11,4,10] [3,12,11,4]) + 0) := by rfl

private theorem step23 :
    listed (entry m t q r a b z) [3,12,5,11,4,10] [3,12,5,11,4,10] =
      (z)*(listed (entry m t q r a b z) [12,5,11,4,10] [12,5,11,4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [12,5,11,4,10] [3,12,5,11,4]) + 0) := by rfl

private theorem step24 :
    listed (entry m t q r a b z) [12,5,11,4,10] [9,12,5,11,4] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step25 :
    listed (entry m t q r a b z) [3,12,5,11,4,10] [9,12,5,11,4,10] =
      (-2)*(listed (entry m t q r a b z) [12,5,11,4,10] [12,5,11,4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [12,5,11,4,10] [9,12,5,11,4]) + 0) := by rfl

private theorem step26 :
    listed (entry m t q r a b z) [9,3,12,5,11,4,10] [9,3,12,5,11,4,10] =
      (z)*(listed (entry m t q r a b z) [3,12,5,11,4,10] [3,12,5,11,4,10]) +
      ((-(-2))*(listed (entry m t q r a b z) [3,12,5,11,4,10] [9,12,5,11,4,10]) + 0) := by rfl

private theorem step27 :
    listed (entry m t q r a b z) [5,11,4,10] [6,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step28 :
    listed (entry m t q r a b z) [12,5,11,4,10] [6,5,11,4,10] =
      (-2)*(listed (entry m t q r a b z) [5,11,4,10] [5,11,4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [5,11,4,10] [6,11,4,10]) + 0) := by rfl

private theorem step29 :
    listed (entry m t q r a b z) [5,11,4,10] [6,3,11,4] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step30 :
    listed (entry m t q r a b z) [12,5,11,4,10] [6,3,5,11,4] =
      (-2)*(listed (entry m t q r a b z) [5,11,4,10] [3,5,11,4]) +
      ((-(-t))*(listed (entry m t q r a b z) [5,11,4,10] [6,3,11,4]) + 0) := by rfl

private theorem step31 :
    listed (entry m t q r a b z) [3,12,5,11,4,10] [6,3,5,11,4,10] =
      (-(z))*(listed (entry m t q r a b z) [12,5,11,4,10] [6,5,11,4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [12,5,11,4,10] [6,3,5,11,4]) + 0) := by rfl

private theorem step32 :
    listed (entry m t q r a b z) [12,5,11,4,10] [6,9,5,11,4] = 0 :=
  absent _ _ _ rfl ⟨1,by decide⟩ rfl

private theorem step33 :
    listed (entry m t q r a b z) [3,12,5,11,4,10] [6,9,5,11,4,10] =
      (-(-2))*(listed (entry m t q r a b z) [12,5,11,4,10] [6,5,11,4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [12,5,11,4,10] [6,9,5,11,4]) + 0) := by rfl

private theorem step34 :
    listed (entry m t q r a b z) [9,3,12,5,11,4,10] [6,9,3,5,11,4,10] =
      (-(z))*(listed (entry m t q r a b z) [3,12,5,11,4,10] [6,3,5,11,4,10]) +
      ((-2)*(listed (entry m t q r a b z) [3,12,5,11,4,10] [6,9,5,11,4,10]) + 0) := by rfl

private theorem step35 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [6,9,3,12,5,11,4,10] =
      (z)*(listed (entry m t q r a b z) [9,3,12,5,11,4,10] [9,3,12,5,11,4,10]) +
      ((-(-2))*(listed (entry m t q r a b z) [9,3,12,5,11,4,10] [6,9,3,5,11,4,10]) + 0) := by rfl

private theorem step36 :
    listed (entry m t q r a b z) [9,3,12,5,11,4,10] [8,9,3,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step37 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [8,9,3,12,5,11,4,10] =
      (-t)*(listed (entry m t q r a b z) [9,3,12,5,11,4,10] [9,3,12,5,11,4,10]) +
      ((-(-2))*(listed (entry m t q r a b z) [9,3,12,5,11,4,10] [8,9,3,5,11,4,10]) + 0) := by rfl

private theorem step38 :
    listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [8,6,9,3,12,5,11,4,10] =
      (z)*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [6,9,3,12,5,11,4,10]) +
      ((-(-t))*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [8,9,3,12,5,11,4,10]) + 0) := by rfl

private theorem step39 :
    listed (entry m t q r a b z) [4,10] [3,10] =
      (-(-2))*(listed (entry m t q r a b z) [10] [3]) + 0 := by rfl

private theorem step40 :
    listed (entry m t q r a b z) [11,4,10] [3,4,10] =
      (-(-(-t)))*(listed (entry m t q r a b z) [4,10] [3,10]) + 0 := by rfl

private theorem step41 :
    listed (entry m t q r a b z) [5,11,4,10] [3,11,4,10] =
      (-(-2))*(listed (entry m t q r a b z) [11,4,10] [3,4,10]) + 0 := by rfl

private theorem step42 :
    listed (entry m t q r a b z) [12,5,11,4,10] [3,5,11,4,10] =
      (-(-(-t)))*(listed (entry m t q r a b z) [5,11,4,10] [3,11,4,10]) + 0 := by rfl

private theorem step43 :
    listed (entry m t q r a b z) [12,5,11,4,10] [9,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step44 :
    listed (entry m t q r a b z) [12,5,11,4,10] [9,3,5,11,4] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step45 :
    listed (entry m t q r a b z) [3,12,5,11,4,10] [9,3,5,11,4,10] =
      (-2)*(listed (entry m t q r a b z) [12,5,11,4,10] [3,5,11,4,10]) +
      ((-(z))*(listed (entry m t q r a b z) [12,5,11,4,10] [9,5,11,4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [12,5,11,4,10] [9,3,5,11,4]) + 0)) := by rfl

private theorem step46 :
    listed (entry m t q r a b z) [3,12,5,11,4,10] [2,3,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step47 :
    listed (entry m t q r a b z) [3,12,5,11,4,10] [2,9,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step48 :
    listed (entry m t q r a b z) [9,3,12,5,11,4,10] [2,9,3,5,11,4,10] =
      (-(-t))*(listed (entry m t q r a b z) [3,12,5,11,4,10] [9,3,5,11,4,10]) +
      ((-(z))*(listed (entry m t q r a b z) [3,12,5,11,4,10] [2,3,5,11,4,10]) +
      ((-2)*(listed (entry m t q r a b z) [3,12,5,11,4,10] [2,9,5,11,4,10]) + 0)) := by rfl

private theorem step49 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [2,9,3,12,5,11,4,10] =
      (-(-2))*(listed (entry m t q r a b z) [9,3,12,5,11,4,10] [2,9,3,5,11,4,10]) + 0 := by rfl

private theorem step50 :
    listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [2,6,9,3,12,5,11,4,10] =
      (-2)*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [6,9,3,12,5,11,4,10]) +
      ((-(-t))*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [2,9,3,12,5,11,4,10]) + 0) := by rfl

private theorem step51 :
    listed (entry m t q r a b z) [4,10] [11,4] =
      (-(-t))*(listed (entry m t q r a b z) [10] [4]) +
      ((-(z-a))*(listed (entry m t q r a b z) [10] [11]) + 0) := by rfl

private theorem step52 :
    listed (entry m t q r a b z) [4,10] [5,4] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step53 :
    listed (entry m t q r a b z) [4,10] [5,11] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step54 :
    listed (entry m t q r a b z) [11,4,10] [5,11,4] =
      (-2)*(listed (entry m t q r a b z) [4,10] [11,4]) +
      ((-(z))*(listed (entry m t q r a b z) [4,10] [5,4]) +
      ((-(-t))*(listed (entry m t q r a b z) [4,10] [5,11]) + 0)) := by rfl

private theorem step55 :
    listed (entry m t q r a b z) [11,4,10] [12,11,4] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step56 :
    listed (entry m t q r a b z) [11,4,10] [12,5,4] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step57 :
    listed (entry m t q r a b z) [5,11,4,10] [12,5,11,4] =
      (-(-t))*(listed (entry m t q r a b z) [11,4,10] [5,11,4]) +
      ((-(z))*(listed (entry m t q r a b z) [11,4,10] [12,11,4]) +
      ((-2)*(listed (entry m t q r a b z) [11,4,10] [12,5,4]) + 0)) := by rfl

private theorem step58 :
    listed (entry m t q r a b z) [5,11,4,10] [6,5,11,4] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step59 :
    listed (entry m t q r a b z) [5,11,4,10] [6,12,11,4] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step60 :
    listed (entry m t q r a b z) [12,5,11,4,10] [6,12,5,11,4] =
      (-2)*(listed (entry m t q r a b z) [5,11,4,10] [12,5,11,4]) +
      ((-(z))*(listed (entry m t q r a b z) [5,11,4,10] [6,5,11,4]) +
      ((-(-t))*(listed (entry m t q r a b z) [5,11,4,10] [6,12,11,4]) + 0)) := by rfl

private theorem step61 :
    listed (entry m t q r a b z) [3,12,5,11,4,10] [6,12,5,11,4,10] =
      (-(-(-t)))*(listed (entry m t q r a b z) [12,5,11,4,10] [6,12,5,11,4]) + 0 := by rfl

private theorem step62 :
    listed (entry m t q r a b z) [9,3,12,5,11,4,10] [6,3,12,5,11,4,10] =
      (-(-2))*(listed (entry m t q r a b z) [3,12,5,11,4,10] [6,12,5,11,4,10]) + 0 := by rfl

private theorem step63 :
    listed (entry m t q r a b z) [9,3,12,5,11,4,10] [8,3,12,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step64 :
    listed (entry m t q r a b z) [9,3,12,5,11,4,10] [8,6,3,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step65 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [8,6,3,12,5,11,4,10] =
      (-t)*(listed (entry m t q r a b z) [9,3,12,5,11,4,10] [6,3,12,5,11,4,10]) +
      ((-(z))*(listed (entry m t q r a b z) [9,3,12,5,11,4,10] [8,3,12,5,11,4,10]) +
      ((-(-2))*(listed (entry m t q r a b z) [9,3,12,5,11,4,10] [8,6,3,5,11,4,10]) + 0)) := by rfl

private theorem step66 :
    listed (entry m t q r a b z) [3,12,5,11,4,10] [2,12,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step67 :
    listed (entry m t q r a b z) [9,3,12,5,11,4,10] [2,3,12,5,11,4,10] =
      (-(-t))*(listed (entry m t q r a b z) [3,12,5,11,4,10] [3,12,5,11,4,10]) +
      ((-(-2))*(listed (entry m t q r a b z) [3,12,5,11,4,10] [2,12,5,11,4,10]) + 0) := by rfl

private theorem step68 :
    listed (entry m t q r a b z) [3,12,5,11,4,10] [2,6,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step69 :
    listed (entry m t q r a b z) [9,3,12,5,11,4,10] [2,6,3,5,11,4,10] =
      (-(-t))*(listed (entry m t q r a b z) [3,12,5,11,4,10] [6,3,5,11,4,10]) +
      ((-2)*(listed (entry m t q r a b z) [3,12,5,11,4,10] [2,6,5,11,4,10]) + 0) := by rfl

private theorem step70 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [2,6,3,12,5,11,4,10] =
      (-(z))*(listed (entry m t q r a b z) [9,3,12,5,11,4,10] [2,3,12,5,11,4,10]) +
      ((-(-2))*(listed (entry m t q r a b z) [9,3,12,5,11,4,10] [2,6,3,5,11,4,10]) + 0) := by rfl

private theorem step71 :
    listed (entry m t q r a b z) [9,3,12,5,11,4,10] [2,8,3,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨1,by decide⟩ rfl

private theorem step72 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [2,8,3,12,5,11,4,10] =
      (-(-t))*(listed (entry m t q r a b z) [9,3,12,5,11,4,10] [2,3,12,5,11,4,10]) +
      ((-(-2))*(listed (entry m t q r a b z) [9,3,12,5,11,4,10] [2,8,3,5,11,4,10]) + 0) := by rfl

private theorem step73 :
    listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [2,8,6,3,12,5,11,4,10] =
      (-2)*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [8,6,3,12,5,11,4,10]) +
      ((-(z))*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [2,6,3,12,5,11,4,10]) +
      ((-t)*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [2,8,3,12,5,11,4,10]) + 0)) := by rfl

private theorem step74 :
    listed (entry m t q r a b z) [2,8,6,9,3,12,5,11,4,10] [2,8,6,9,3,12,5,11,4,10] =
      (z)*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [8,6,9,3,12,5,11,4,10]) +
      ((-(-2))*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [2,6,9,3,12,5,11,4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [2,8,6,3,12,5,11,4,10]) + 0)) := by rfl

private theorem step75 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [1,9,3,12,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step76 :
    listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [1,6,9,3,12,5,11,4,10] =
      (-r)*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [6,9,3,12,5,11,4,10]) +
      ((-(-t))*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [1,9,3,12,5,11,4,10]) + 0) := by rfl

private theorem step77 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [1,6,3,12,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step78 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [1,2,3,12,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step79 :
    listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [1,2,6,3,12,5,11,4,10] =
      (-r)*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [2,6,3,12,5,11,4,10]) +
      ((-(-2))*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [1,6,3,12,5,11,4,10]) +
      ((-t)*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [1,2,3,12,5,11,4,10]) + 0)) := by rfl

private theorem step80 :
    listed (entry m t q r a b z) [2,8,6,9,3,12,5,11,4,10] [1,2,6,9,3,12,5,11,4,10] =
      (-(z))*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [1,6,9,3,12,5,11,4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [1,2,6,3,12,5,11,4,10]) + 0) := by rfl

private theorem step81 :
    listed (entry m t q r a b z) [1,2,8,6,9,3,12,5,11,4,10] [1,2,8,6,9,3,12,5,11,4,10] =
      (z)*(listed (entry m t q r a b z) [2,8,6,9,3,12,5,11,4,10] [2,8,6,9,3,12,5,11,4,10]) +
      ((-r)*(listed (entry m t q r a b z) [2,8,6,9,3,12,5,11,4,10] [1,2,6,9,3,12,5,11,4,10]) + 0) := by rfl

private theorem step82 :
    listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [7,6,9,3,12,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step83 :
    listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [7,2,6,3,12,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step84 :
    listed (entry m t q r a b z) [2,8,6,9,3,12,5,11,4,10] [7,2,6,9,3,12,5,11,4,10] =
      (-q)*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [2,6,9,3,12,5,11,4,10]) +
      ((-(z))*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [7,6,9,3,12,5,11,4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [7,2,6,3,12,5,11,4,10]) + 0)) := by rfl

private theorem step85 :
    listed (entry m t q r a b z) [1,2,8,6,9,3,12,5,11,4,10] [7,2,8,6,9,3,12,5,11,4,10] =
      (-(1/4))*(listed (entry m t q r a b z) [2,8,6,9,3,12,5,11,4,10] [2,8,6,9,3,12,5,11,4,10]) +
      ((-r)*(listed (entry m t q r a b z) [2,8,6,9,3,12,5,11,4,10] [7,2,6,9,3,12,5,11,4,10]) + 0) := by rfl

private theorem step86 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [1,8,3,12,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step87 :
    listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [1,8,6,3,12,5,11,4,10] =
      (-r)*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [8,6,3,12,5,11,4,10]) +
      ((-(z))*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [1,6,3,12,5,11,4,10]) +
      ((-t)*(listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [1,8,3,12,5,11,4,10]) + 0)) := by rfl

private theorem step88 :
    listed (entry m t q r a b z) [2,8,6,9,3,12,5,11,4,10] [1,8,6,9,3,12,5,11,4,10] =
      (-(-2))*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [1,6,9,3,12,5,11,4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [1,8,6,3,12,5,11,4,10]) + 0) := by rfl

private theorem step89 :
    listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [7,8,6,3,12,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step90 :
    listed (entry m t q r a b z) [2,8,6,9,3,12,5,11,4,10] [7,8,6,9,3,12,5,11,4,10] =
      (-q)*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [8,6,9,3,12,5,11,4,10]) +
      ((-(-2))*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [7,6,9,3,12,5,11,4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [7,8,6,3,12,5,11,4,10]) + 0)) := by rfl

private theorem step91 :
    listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [7,1,6,3,12,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step92 :
    listed (entry m t q r a b z) [2,8,6,9,3,12,5,11,4,10] [7,1,6,9,3,12,5,11,4,10] =
      (-q)*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [1,6,9,3,12,5,11,4,10]) +
      ((-(-(-t)))*(listed (entry m t q r a b z) [8,6,9,3,12,5,11,4,10] [7,1,6,3,12,5,11,4,10]) + 0) := by rfl

private theorem step93 :
    listed (entry m t q r a b z) [1,2,8,6,9,3,12,5,11,4,10] [7,1,8,6,9,3,12,5,11,4,10] =
      (-(1/4))*(listed (entry m t q r a b z) [2,8,6,9,3,12,5,11,4,10] [1,8,6,9,3,12,5,11,4,10]) +
      ((-(z))*(listed (entry m t q r a b z) [2,8,6,9,3,12,5,11,4,10] [7,8,6,9,3,12,5,11,4,10]) +
      ((-r)*(listed (entry m t q r a b z) [2,8,6,9,3,12,5,11,4,10] [7,1,6,9,3,12,5,11,4,10]) + 0)) := by rfl

private theorem step94 :
    listed (entry m t q r a b z) [7,1,2,8,6,9,3,12,5,11,4,10] [7,1,2,8,6,9,3,12,5,11,4,10] =
      (z)*(listed (entry m t q r a b z) [1,2,8,6,9,3,12,5,11,4,10] [1,2,8,6,9,3,12,5,11,4,10]) +
      ((-(-(1/4)))*(listed (entry m t q r a b z) [1,2,8,6,9,3,12,5,11,4,10] [7,2,8,6,9,3,12,5,11,4,10]) +
      ((-q)*(listed (entry m t q r a b z) [1,2,8,6,9,3,12,5,11,4,10] [7,1,8,6,9,3,12,5,11,4,10]) + 0)) := by rfl

private theorem step95 :
    listed (entry m t q r a b z) [1,2,8,6,9,3,12,5,11,4,10] [0,2,8,6,9,3,12,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step96 :
    listed (entry m t q r a b z) [1,2,8,6,9,3,12,5,11,4,10] [0,1,8,6,9,3,12,5,11,4,10] = 0 :=
  absent _ _ _ rfl ⟨0,by decide⟩ rfl

private theorem step97 :
    listed (entry m t q r a b z) [7,1,2,8,6,9,3,12,5,11,4,10] [0,1,2,8,6,9,3,12,5,11,4,10] =
      (-m)*(listed (entry m t q r a b z) [1,2,8,6,9,3,12,5,11,4,10] [1,2,8,6,9,3,12,5,11,4,10]) +
      ((-(-(1/4)))*(listed (entry m t q r a b z) [1,2,8,6,9,3,12,5,11,4,10] [0,2,8,6,9,3,12,5,11,4,10]) +
      ((-q)*(listed (entry m t q r a b z) [1,2,8,6,9,3,12,5,11,4,10] [0,1,8,6,9,3,12,5,11,4,10]) + 0)) := by rfl

private theorem step98 :
    listed (entry m t q r a b z) [0,7,1,2,8,6,9,3,12,5,11,4,10] [0,7,1,2,8,6,9,3,12,5,11,4,10] =
      (z)*(listed (entry m t q r a b z) [7,1,2,8,6,9,3,12,5,11,4,10] [7,1,2,8,6,9,3,12,5,11,4,10]) +
      ((-(-m))*(listed (entry m t q r a b z) [7,1,2,8,6,9,3,12,5,11,4,10] [0,1,2,8,6,9,3,12,5,11,4,10]) + 0) := by rfl

set_option maxHeartbeats 1500000 in
private theorem block35 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [6,9,3,12,5,11,4,10] = pathA t a b z := by
  simp only [step35,step26,step23,step12,step9,step6,step3,step1,step2,step5,
    step4,step8,step7,step11,step10,step22,step19,step16,step14,
    step13,step15,step18,step17,step21,step20,step25,step24,step34,
    step31,step28,step27,step30,step29,step33,step32]
  unfold pathA
  ring

set_option maxHeartbeats 1500000 in
private theorem block37 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [8,9,3,12,5,11,4,10] = pathB t a b z := by
  simp only [step37,step26,step23,step12,step9,step6,step3,step1,step2,step5,
    step4,step8,step7,step11,step10,step22,step19,step16,step14,
    step13,step15,step18,step17,step21,step20,step25,step24,step36]
  unfold pathB
  ring

set_option maxHeartbeats 1500000 in
private theorem block49 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [2,9,3,12,5,11,4,10] = -16*t^4 := by
  simp only [step49,step48,step45,step42,step41,step40,step39,step13,step43,
    step44,step46,step47]
  ring

set_option maxHeartbeats 1500000 in
private theorem block65 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [8,6,3,12,5,11,4,10] = -16*t^4 := by
  simp only [step65,step62,step61,step60,step57,step54,step51,step2,step4,
    step52,step53,step55,step56,step58,step59,step63,step64]
  ring

set_option maxHeartbeats 1500000 in
private theorem block70 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [2,6,3,12,5,11,4,10] = pathC t a b z := by
  simp only [step70,step67,step23,step12,step9,step6,step3,step1,step2,step5,
    step4,step8,step7,step11,step10,step22,step19,step16,step14,
    step13,step15,step18,step17,step21,step20,step66,step69,step31,
    step28,step27,step30,step29,step68]
  unfold pathC pathB
  ring

set_option maxHeartbeats 1500000 in
private theorem block72 :
    listed (entry m t q r a b z) [6,9,3,12,5,11,4,10] [2,8,3,12,5,11,4,10] = pathD t a b z := by
  simp only [step72,step67,step23,step12,step9,step6,step3,step1,step2,step5,
    step4,step8,step7,step11,step10,step22,step19,step16,step14,
    step13,step15,step18,step17,step21,step20,step66,step71]
  unfold pathD
  ring

set_option maxHeartbeats 1500000 in
theorem eliminate :
    listed (entry m t q r a b z) [0,7,1,2,8,6,9,3,12,5,11,4,10] [0,7,1,2,8,6,9,3,12,5,11,4,10] = expansion m t q r a b z := by
  simp only [step98,step94,step81,step74,step38,step50,step73,step80,step76,
    step75,step79,step77,step78,step85,step84,step82,step83,step93,
    step88,step87,step86,step90,step89,step92,step91,step97,step95,
    step96,block35,block37,block49,block65,block70,block72]
  unfold expansion
  ring

end GHUX.Spectral
