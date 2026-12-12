module
public import Formalizations.Dynamics.Ducci.DucciIIIMixedKummer
public import Formalizations.Dynamics.Ducci.DucciIIIEightNormal
public import Formalizations.Dynamics.Ducci.DucciIIIChebotarev
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.LinearCombination

/-!
# Construction, normality and degrees of dyadic fields with unequal radical indices


## Results and constructions

* `DucciIIIEightTower.with_fields`
* `DucciIIIEightTower.extension`
-/

@[expose] public section
noncomputable section
namespace DucciIIIEightTower
open IsCyclotomicExtension DucciIIIEightKummer IntermediateField

def v {F : Type*} [Field F] (z : F) := z^2 + (z^2)⁻¹
def u {F : Type*} [Field F] (z : F) := z+z⁻¹

theorem with_fields (a b d : ℕ) (hd : 4 ≤ d) {P : Prop}
    (h : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
      [Algebra F E] [IsCyclotomicExtension {2^d} ℚ F] (z : F) (x y : E),
      IsPrimitiveRoot z 16 → x^(2^a) = algebraMap F E (v z) →
      y^(2^b) = algebraMap F E (u z) → adjoin F ({x,y} : Set E) = ⊤ → P) : P := by
  let F := CyclotomicField (2^d) ℚ
  let L := AlgebraicClosure F
  have : IsCyclotomicExtension {2^d} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  let z := zeta (2^d) ℚ F ^ (2^(d-4) : ℕ)
  have hz : IsPrimitiveRoot z 16 := sixteen hd
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap F L (v z)) (Nat.two_pow_pos a)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap F L (u z)) (Nat.two_pow_pos b)
  let E := adjoin F ({x,y} : Set L)
  have : FiniteDimensional F E := finiteDimensional_adjoin_pair
    (Algebra.IsIntegral.isIntegral x) (Algebra.IsIntegral.isIntegral y)
  have : NumberField E := NumberField.of_module_finite F E
  let r : E := ⟨x, subset_adjoin F _ (by simp)⟩
  let s : E := ⟨y, subset_adjoin F _ (by simp)⟩
  refine h F E z r s hz ?_ ?_ ?_
  · apply E.val.injective
    rw [map_pow]
    exact hx
  · apply E.val.injective
    rw [map_pow]
    exact hy
  · apply lift_injective E
    rw [lift_adjoin, lift_top, Set.image_pair]

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {a b d : ℕ} [hF : IsCyclotomicExtension {2^d} ℚ F]

include hF in
theorem extension (hd : 4 ≤ d) (hb : b ≤ a) (ha : a < d)
    {z : F} (hz : IsPrimitiveRoot z 16) {x y : E}
    (hx : x^(2^a) = algebraMap F E (v z))
    (hy : y^(2^b) = algebraMap F E (u z))
    (hg : adjoin F ({x,y} : Set E) = ⊤) :
    IsGalois ℚ E ∧ Module.finrank ℚ E = 2^(d-1) * (2^a*2^b) := by
  have := DucciIIIEightNormal.normal hb ha hz hx hy hg
  have hv : (v z)^2 = 2 := (traces hz).1
  have hu : (u z)^2 = 2 + v z := (traces hz).2
  have h0 : v z ≠ 0 := by intro h; rw [h] at hv; norm_num at hv
  have h1 : u z ≠ 0 := by
    intro h
    rw [h] at hu
    have hh : v z = -2 := by linear_combination -hu
    rw [hh] at hv
    norm_num at hv
  obtain ⟨l,hl⟩ := pow_dvd_pow 2 ha.le
  have hζ := (zeta_spec (2^d) ℚ F).pow (Nat.two_pow_pos d) (hl.trans (Nat.mul_comm _ _))
  have he := DucciIIIKummer.degree_two hb hζ hx hy h0 h1 (power hd ha.le hz hv) hg
  refine ⟨IsGalois.mk, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ F E, he.2,
    IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat (Nat.two_pow_pos d)),
    Nat.totient_prime_pow Nat.prime_two (by omega : 0 < d), Nat.mul_one]

end DucciIIIEightTower
