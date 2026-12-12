module
public import Formalizations.Dynamics.Ducci.DucciSixMixed
public import Formalizations.Dynamics.Ducci.DucciIIIMixedKummer
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
noncomputable section
namespace DucciSixMixed

open IsCyclotomicExtension IntermediateField
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

open Polynomial in
theorem normal_distinct {n m l : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ F]
    (hm : m ∣ n) (hl : l ∣ n) {x y : E} (hx : x^m = 2) (hy : y^l = 3)
    (hg : adjoin F ({x,y} : Set E) = ⊤) : Normal ℚ E := by
  have hm0 := ne_zero_of_dvd_ne_zero (NeZero.ne n) hm
  have hl0 := ne_zero_of_dvd_ne_zero (NeZero.ne n) hl
  let g : ℚ[X] := (X^m - C 2) * (X^l - C 3)
  have heq : g.map (algebraMap ℚ F) = (X^m - C 2) * (X^l - C 3) := by
    simp only [g, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
      map_ofNat (algebraMap ℚ F) 2, map_ofNat (algebraMap ℚ F) 3]
  have h0 : g.map (algebraMap ℚ F) ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (monic_X_pow_sub_C _ hm0).ne_zero (monic_X_pow_sub_C _ hl0).ne_zero
  have hs : IsSplittingField F E (g.map (algebraMap ℚ F)) := by
    apply isSplittingField_iff_intermediateField.mpr
    constructor
    · obtain ⟨_,hζ⟩ := roots (F := F) hm
      have hz := hζ.map_of_injective (algebraMap F E).injective
      obtain ⟨_,hη⟩ := roots (F := F) hl
      have hw := hη.map_of_injective (algebraMap F E).injective
      simp only [heq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
        map_ofNat (algebraMap F E) 2, map_ofNat (algebraMap F E) 3]
      exact (X_pow_sub_C_splits_of_isPrimitiveRoot hz hx).mul
        (X_pow_sub_C_splits_of_isPrimitiveRoot hw hy)
    · rw [eq_top_iff, ← hg]
      apply IntermediateField.adjoin.mono
      intro z h
      rw [mem_rootSet_of_ne h0, heq]
      rcases Set.mem_insert_iff.mp h with rfl | h
      · simp [hx, map_ofNat]
      · obtain rfl := Set.mem_singleton_iff.mp h
        simp [hy, map_ofNat]
  have hg0 : g ≠ 0 := by intro h; simp [h] at h0
  have := splitting_field_cyclotomic n ℚ F
  have := IsSplittingField.mul (K := F) E (cyclotomic n ℚ) g (cyclotomic_ne_zero _ _) hg0
  exact Normal.of_isSplittingField (cyclotomic n ℚ * g)

theorem normal_radicals {n m : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ F]
    (hm : m ∣ n) {x y : E} (hx : x^m = 2) (hy : y^m = 3)
    (hg : adjoin F ({x,y} : Set E) = ⊤) : Normal ℚ E :=
  normal_distinct hm hm hx hy hg

theorem with_pair (F : Type) [Field F] [NumberField F] (u v : F) (m l : ℕ)
    (hm : 0 < m) (hl : 0 < l) {P : Prop}
    (h : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (x y : E),
      x^m = algebraMap F E u → y^l = algebraMap F E v → adjoin F ({x,y} : Set E) = ⊤ → P) : P := by
  let L := AlgebraicClosure F
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap F L u) hm
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap F L v) hl
  let E := adjoin F ({x,y} : Set L)
  have : FiniteDimensional F E := finiteDimensional_adjoin_pair
    (Algebra.IsIntegral.isIntegral x) (Algebra.IsIntegral.isIntegral y)
  have : NumberField E := NumberField.of_module_finite F E
  let r : E := ⟨x, subset_adjoin F _ (by simp)⟩
  let s : E := ⟨y, subset_adjoin F _ (by simp)⟩
  refine h E r s ?_ ?_ ?_
  · apply E.val.injective
    rw [map_pow]
    exact hx
  · apply E.val.injective
    rw [map_pow]
    exact hy
  · apply lift_injective E
    rw [lift_adjoin, lift_top, Set.image_pair]

theorem with_distinct (a b c d e : ℕ) (hd : 3 ≤ d) (he : 1 ≤ e) {P : Prop}
    (h : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
      [Algebra F E] [IsCyclotomicExtension {2^d * 3^e} ℚ F] (u v : F) (x y : E),
      u^2 = 2 → v^2 = 3 → x^(2^a * 3^c) = algebraMap F E u →
      y^(2^b * 3^c) = algebraMap F E v → adjoin F ({x,y} : Set E) = ⊤ → P) : P := by
  let F := CyclotomicField (2^d * 3^e) ℚ
  have : IsCyclotomicExtension {2^d * 3^e} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  have h8 : 8 ∣ 2^d * 3^e := dvd_mul_of_dvd_left (pow_dvd_pow 2 hd) _
  have h12 : 12 ∣ 2^d * 3^e :=
    Nat.mul_dvd_mul (pow_dvd_pow 2 (show 2 ≤ d by omega)) (pow_dvd_pow 3 he)
  obtain ⟨w, hw⟩ := roots (F := F) h8
  obtain ⟨z, hz⟩ := roots (F := F) h12
  let u := w+w⁻¹
  let v := traceRoot z
  have hw4 : w^4 = -1 := (hw.pow (a := 4) (b := 2) (by decide) rfl).eq_neg_one_of_two_right
  have hu : u^2 = 2 := DucciIIIEight.trace_sq hw4
  have hv : v^2 = 3 := trace12 hz
  apply with_pair F u v (2^a * 3^c) (2^b * 3^c) (by positivity) (by positivity)
  intro E _ _ _ x y hx hy hg
  exact h F E u v x y hu hv hx hy hg

theorem with_fields (a b d e : ℕ) (hd : 3 ≤ d) (he : 1 ≤ e) {P : Prop}
    (h : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
      [Algebra F E] [IsCyclotomicExtension {2^d * 3^e} ℚ F] (u v : F) (x y : E),
      u^2 = 2 → v^2 = 3 → x^(2^a * 3^b) = algebraMap F E u →
      y^(2^a * 3^b) = algebraMap F E v → adjoin F ({x,y} : Set E) = ⊤ → P) : P := by
  exact with_distinct a a b d e hd he h

variable {a b c d e : ℕ} [hF : IsCyclotomicExtension {2^d * 3^e} ℚ F]

include hF in
theorem distinct (hd : 3 ≤ d) (he : 1 ≤ e) (ha : a ≤ b) (hb : b < d) (hc : c ≤ e)
    {u v : F} (hu : u^2 = 2) (hv : v^2 = 3) {x y : E}
    (hx : x^(2^a * 3^c) = algebraMap F E u) (hy : y^(2^b * 3^c) = algebraMap F E v)
    (hg : adjoin F ({x,y} : Set E) = ⊤) :
    IsGalois ℚ E ∧ IsGalois F E ∧ Module.finrank F E = (2^a * 3^c) * (2^b * 3^c) ∧
      Module.finrank ℚ E = Nat.totient (2^d * 3^e) * ((2^a * 3^c) * (2^b * 3^c)) := by
  have hm : 2^b * 3^c * 2 ∣ 2^d * 3^e := by
    rw [mul_right_comm, ← pow_succ]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 hb) (pow_dvd_pow 3 hc)
  have hl : 2^a * 3^c ∣ 2^b * 3^c := Nat.mul_dvd_mul_right (pow_dvd_pow 2 ha) _
  have hx' : x^(2^a * 3^c * 2) = 2 := by rw [pow_mul, hx, ← map_pow, hu, map_ofNat]
  have hy' : y^(2^b * 3^c * 2) = 3 := by rw [pow_mul, hy, ← map_pow, hv, map_ofNat]
  have := normal_distinct ((Nat.mul_dvd_mul_right hl 2).trans hm) hm hx' hy' hg
  obtain ⟨_,hζ⟩ := roots (F := F) ((dvd_mul_right _ 2).trans hm)
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; norm_num at hu
  have hv0 : v ≠ 0 := by intro h; rw [h] at hv; norm_num at hv
  have hi : DucciIIIKummer.Independent (2^b * 3^c) v u := by
    intro i j w h
    exact (mixed hd he hb.le hc hu hv j i w ((mul_comm _ _).trans h)).symm
  have hg' : adjoin F ({y,x} : Set E) = ⊤ := by rw [Set.pair_comm, hg]
  obtain ⟨hgal,hdeg⟩ := DucciIIIKummer.degree_dvd hl hζ hy hx hv0 hu0 hi hg'
  rw [Nat.mul_comm] at hdeg
  refine ⟨IsGalois.mk, hgal, hdeg, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ F E, hdeg,
    IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat
      (by positivity : 0 < 2^d * 3^e))]

include hF in
theorem extension (hd : 3 ≤ d) (he : 1 ≤ e) (ha : a < d) (hb : b ≤ e)
    {u v : F} (hu : u^2 = 2) (hv : v^2 = 3) {x y : E}
    (hx : x^(2^a * 3^b) = algebraMap F E u) (hy : y^(2^a * 3^b) = algebraMap F E v)
    (hg : adjoin F ({x,y} : Set E) = ⊤) :
    IsGalois ℚ E ∧ IsGalois F E ∧ Module.finrank F E = (2^a * 3^b)^2 ∧
      Module.finrank ℚ E = Nat.totient (2^d * 3^e) * (2^a * 3^b)^2 := by
  simpa only [sq (2^a * 3^b : ℕ)] using distinct hd he (le_refl a) ha hb hu hv hx hy hg

end DucciSixMixed
#print axioms DucciSixMixed.normal_distinct
#print axioms DucciSixMixed.with_distinct
#print axioms DucciSixMixed.distinct
#print axioms DucciSixMixed.extension
