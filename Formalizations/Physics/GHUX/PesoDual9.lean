/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDual8
public import Formalizations.Physics.GHUX.PesoRank

/-!
# `th:peso` (2), kernel of the differential: face `α + β = 0` (GHU X, T8)

At `α = β = 0` the even data do not depend on `α, β` to first order (they enter only through
`v = αβ`, which is `0` in the dual numbers): their derivative is that of `phi` (`fderiv_phi_inj`,
rank five). Then `d₁` gives `α' + β' = 0` and `d₉` (which at `s = 0` is `-4 β Q h²` times `f⁹`)
gives `β' = 0`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral
open GHUX.Spectral.Parameters (phi coord ConsBox)

noncomputable section

local notation "ι" => (TrivSqZeroExt.inl : ℝ → Dn)

section Generic
variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Generic version of `phi` (components `Z_a, d₂, d₄, d₆, d₈` with `α = β = 0`). -/
def phiR (x : Fin 5 → R) : Fin 5 → R :=
  ![ZR (x 0) (x 2),
    x 0 ^ 2 * (DR (x 1) (x 2) (x 3) (x 4) - 6 * AR (x 1)),
    x 0 ^ 4 * (FR (x 1) (x 2) (x 3) (x 4) - 5 * AR (x 1) * DR (x 1) (x 2) (x 3) (x 4)
      + 15 * AR (x 1) ^ 2),
    x 0 ^ 6 * ((-20 * DR (x 1) (x 2) (x 3) (x 4) * x 1 ^ 2 - IR (x 2) (x 3) * x 1 ^ 2)
      - 4 * AR (x 1) * FR (x 1) (x 2) (x 3) (x 4)
      + 10 * AR (x 1) ^ 2 * DR (x 1) (x 2) (x 3) (x 4) - 20 * AR (x 1) ^ 3),
    x 0 ^ 8 * ((-12 * FR (x 1) (x 2) (x 3) (x 4) * x 1 ^ 2 - 160 * (x 1 ^ 2) ^ 2)
      - 3 * AR (x 1) * (-20 * DR (x 1) (x 2) (x 3) (x 4) * x 1 ^ 2 - IR (x 2) (x 3) * x 1 ^ 2)
      + 6 * AR (x 1) ^ 2 * FR (x 1) (x 2) (x 3) (x 4)
      - 10 * AR (x 1) ^ 3 * DR (x 1) (x 2) (x 3) (x 4) + 15 * AR (x 1) ^ 4)]

theorem map_phiR {R' : Type*} [CommRing R'] [Algebra ℝ R'] (φ : R →ₐ[ℝ] R') (x : Fin 5 → R)
    (j : Fin 5) : φ (phiR x j) = phiR (fun i => φ (x i)) j := by
  fin_cases j <;>
    simp [phiR, ZR, map_k16, map_AR, map_DR, map_FR, map_IR, map_ofNat]

theorem dd_even2 (x : Fin 5 → R) (a b : R) (hab : a * b = 0) :
    dd (x 0) (x 1) (x 2) (x 3) (x 4) a b 2 = phiR x 1 := by
  simp only [dd, dataR, rawR, cR, phiR, hab]
  simp

theorem dd_even4 (x : Fin 5 → R) (a b : R) (hab : a * b = 0) :
    dd (x 0) (x 1) (x 2) (x 3) (x 4) a b 4 = phiR x 2 := by
  simp only [dd, dataR, rawR, cR, phiR, hab]
  simp

theorem dd_even6 (x : Fin 5 → R) (a b : R) (hab : a * b = 0) :
    dd (x 0) (x 1) (x 2) (x 3) (x 4) a b 6 = phiR x 3 := by
  simp only [dd, dataR, rawR, cR, phiR, hab]
  simp

theorem dd_even8 (x : Fin 5 → R) (a b : R) (hab : a * b = 0) :
    dd (x 0) (x 1) (x 2) (x 3) (x 4) a b 8 = phiR x 4 := by
  simp only [dd, dataR, rawR, cR, phiR, hab]
  simp

theorem dd_nine (f t q r N a b : R) (hs : a + b = 0) :
    dd f t q r N a b 9 = -4 * f ^ 9 * b * q ^ 2 * (t ^ 2) ^ 2 := by
  simp only [dd, dataR, rawR, cR, hs]
  ring

end Generic

theorem phiR_real : phiR (R := ℝ) = phi := by
  funext x j
  have hk : k16 ℝ = 1 / 16 := by simp [k16]
  fin_cases j
  · simp only [phiR, phi, ZR, hk]
    norm_num
  all_goals
    simp only [phiR, phi, DR, FR, IR, AR, hk]
    simp

theorem phiR_nat :
    ∀ (R R' : Type) [CommRing R] [Algebra ℝ R] [CommRing R'] [Algebra ℝ R']
      (φ : R →ₐ[ℝ] R') (x : Fin 5 → R) (j : Fin 5),
      φ (phiR x j) = phiR (fun i => φ (x i)) j :=
  fun _ _ _ _ _ _ φ x j => map_phiR φ x j

end

end GHUX.Spectral.Peso
