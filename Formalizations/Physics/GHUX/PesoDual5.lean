/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDual4
public import Formalizations.Physics.GHUX.SpectralScale

/-!
# `th:peso` (2), kernel of the differential at `S > 0` (GHU X, T8)

With dual numbers `ℝ[ε]`: if two points (one real, the other infinitesimally displaced) have
the same data, the reading of scale and centre of `GHUX.SpectralScale`/`GHUX.SpectralCore`
(`scale_eq`, `read_core`, `identifiable`) identifies them, cancelling only elements whose real
part is nonzero (invertible).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral

noncomputable section

abbrev Dn := DualNumber ℝ

/-- Real part of a dual number. -/
def ϖ : Dn →+* ℝ := (TrivSqZeroExt.fstHom ℝ ℝ ℝ).toRingHom

theorem ϖ_apply (z : Dn) : ϖ z = z.fst := rfl

theorem ϖ_inl (c : ℝ) : ϖ (TrivSqZeroExt.inl c) = c := by simp [ϖ_apply]

theorem ϖ_k16 : ϖ (k16 Dn) = 1 / 16 := by
  simp [k16, ϖ_apply, TrivSqZeroExt.algebraMap_eq_inl]

theorem unit_of {u : Dn} (h : ϖ u ≠ 0) : IsUnit u :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)

theorem cancel {u a b : Dn} (hu : ϖ u ≠ 0) (h : u * a = u * b) : a = b :=
  ((unit_of hu).mul_right_inj).1 h

section Generic
variable {R : Type*} [CommRing R]

def Uf (f t a b : R) : R := f ^ 2 * (4 + t ^ 2) - f ^ 2 * (a * b)
def Kf (f t a b : R) : R := f ^ 2 * t ^ 2 * (8 * f ^ 2 - f ^ 2 * (a * b))
def Shf (f t : R) : R := f ^ 2 * (4 + t ^ 2)
def Vf (f a b : R) : R := f ^ 2 * (a * b)
def Yf (f t : R) : R := f ^ 2 * t ^ 2

theorem Kf_eq (f t a b : R) : Kf f t a b = Yf f t * (2 * (Shf f t - Yf f t) - Vf f a b) := by
  simp only [Kf, Yf, Shf, Vf]; ring

theorem Uf_eq (f t a b : R) : Uf f t a b = Shf f t - Vf f a b := rfl

variable [Algebra ℝ R]

theorem read3U (f t q r N a b : R) :
    dd f t q r N a b 3 = dd f t q r N a b 1 * (dd f t q r N a b 2 + Uf f t a b) :=
  read3R f t q r N a b

theorem read5U (f t q r N a b : R) :
    dd f t q r N a b 5 = dd f t q r N a b 1 * dd f t q r N a b 4
      + Uf f t a b * dd f t q r N a b 3 + Kf f t a b * dd f t q r N a b 1 :=
  read5R f t q r N a b

theorem read7U (f t q r N a b : R) :
    dd f t q r N a b 7 = dd f t q r N a b 1 * dd f t q r N a b 6
      + Uf f t a b * dd f t q r N a b 5 + Kf f t a b * dd f t q r N a b 3
      + Kf f t a b * Shf f t * dd f t q r N a b 1 :=
  read7R f t q r N a b

end Generic

end

end GHUX.Spectral.Peso
