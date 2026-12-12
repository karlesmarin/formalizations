module
public import Formalizations.Dynamics.Ducci.DucciIIIEightKummer
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Tactic.LinearCombination

/-!
# Normality over the rationals for the length-eight radical fields


## Results and constructions

* `DucciIIIEightNormal.normal_radicals`
* `DucciIIIEightNormal.normal`
-/

@[expose] public section
noncomputable section
namespace DucciIIIEightNormal
open Polynomial IsCyclotomicExtension DucciIIIEightKummer

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem normal_radicals {N m n : ℕ} [NeZero N] [IsCyclotomicExtension {N} ℚ F]
    (hm : m*2 ∣ N) (hn : n ∣ m) {v u : F} (hv : v^2 = 2) (hu : u^2 = 2+v)
    {x y : E} (hx : x^m = algebraMap F E v) (hy : y^n = algebraMap F E u)
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤) : Normal ℚ E := by
  have hn' := (Nat.mul_dvd_mul_right hn 2).trans hm
  have hm0 := ne_zero_of_dvd_ne_zero (NeZero.ne N) hm
  have hn0 := ne_zero_of_dvd_ne_zero (NeZero.ne N) hn'
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at hu
    have h' : v = -2 := by linear_combination -hu
    rw [h'] at hv
    norm_num at hv
  have hq : (v/u)^2 = 2-v := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hu0), hu, hv]
    linear_combination hv
  obtain ⟨k,hk⟩ := hn
  have hx' : x^(m*2) = algebraMap F E 2 := by rw [pow_mul, hx, ← map_pow, hv]
  have hy' : y^(n*2) = algebraMap F E (2+v) := by rw [pow_mul, hy, ← map_pow, hu]
  have ht : (x^k/y)^(n*2) = algebraMap F E (2-v) := by
    rw [pow_mul, div_pow, ← pow_mul, Nat.mul_comm k n, ← hk, hx, hy, ← map_div₀, ← map_pow, hq]
  let g : ℚ[X] := (X^(m*2) - C 2) * ((X^(n*2) - C 2)^2 - C 2)
  have heq : g.map (algebraMap ℚ F) = (X^(m*2) - C 2) *
      ((X^(n*2) - C (2+v)) * (X^(n*2) - C (2-v))) := by
    simp only [g, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
      map_ofNat (algebraMap ℚ F) 2]
    congr 1
    rw [C_add, C_sub]
    have hh : (C v)^2 = C (2 : F) := by rw [← C_pow, hv]
    linear_combination hh
  have h0 : g.map (algebraMap ℚ F) ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (monic_X_pow_sub_C _ hm0).ne_zero
      (mul_ne_zero (monic_X_pow_sub_C _ hn0).ne_zero (monic_X_pow_sub_C _ hn0).ne_zero)
  have hs : IsSplittingField F E (g.map (algebraMap ℚ F)) := by
    apply isSplittingField_iff_intermediateField.mpr
    constructor
    · have hζ := (zeta_spec N ℚ F).map_of_injective (algebraMap F E).injective
      obtain ⟨i,hi⟩ := hm
      obtain ⟨j,hj⟩ := hn'
      have h₁ := hζ.pow (NeZero.pos N) (hi.trans (Nat.mul_comm _ _))
      have h₂ := hζ.pow (NeZero.pos N) (hj.trans (Nat.mul_comm _ _))
      simp only [heq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
      exact (X_pow_sub_C_splits_of_isPrimitiveRoot h₁ hx').mul
        ((X_pow_sub_C_splits_of_isPrimitiveRoot h₂ hy').mul
          (X_pow_sub_C_splits_of_isPrimitiveRoot h₂ ht))
    · rw [eq_top_iff, ← hg]
      apply IntermediateField.adjoin.mono
      intro z h
      rw [mem_rootSet_of_ne h0, heq]
      rcases Set.mem_insert_iff.mp h with rfl | h
      · simp [hx']
      · obtain rfl := Set.mem_singleton_iff.mp h
        simp [hy']
  have hg0 : g ≠ 0 := by intro h; simp [h] at h0
  have := splitting_field_cyclotomic N ℚ F
  have := IsSplittingField.mul (K := F) E (cyclotomic N ℚ) g (cyclotomic_ne_zero _ _) hg0
  exact Normal.of_isSplittingField (cyclotomic N ℚ * g)

variable {d a b : ℕ} [hF : IsCyclotomicExtension {2^d} ℚ F]

include hF in
theorem normal (hb : b ≤ a) (ha : a < d)
    {z : F} (hz : IsPrimitiveRoot z 16) {x y : E}
    (hx : x^(2^a) = algebraMap F E (z^2 + (z^2)⁻¹))
    (hy : y^(2^b) = algebraMap F E (z+z⁻¹))
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤) : Normal ℚ E :=
  normal_radicals (N := 2^d) (by rw [← pow_succ]; exact pow_dvd_pow 2 ha)
    (pow_dvd_pow 2 hb) (traces hz).1 (traces hz).2 hx hy hg

end DucciIIIEightNormal
