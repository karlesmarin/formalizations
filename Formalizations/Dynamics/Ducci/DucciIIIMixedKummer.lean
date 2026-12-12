module
public import Formalizations.Dynamics.Ducci.DucciIIIKummer
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Degrees for two independent radicals when one index divides the other


## Results and constructions

* `DucciIIIKummer.degree_dvd`
* `DucciIIIKummer.degree_two`
-/

@[expose] public section
noncomputable section
namespace DucciIIIKummer
open IntermediateField
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [CharZero F]
    {A B ζ : F} {x y : E}

open Polynomial in
omit [CharZero F] in
private theorem radical_bound {n : ℕ} (hn : 0 < n) (hx : x^n = algebraMap F E A) :
    Module.finrank F F⟮x⟯ ≤ n := by
  have hp : (aeval x) (X^n - C A) = 0 := by simp [hx]
  rw [adjoin.finrank (IsIntegral.of_pow hn (hx.symm ▸ isIntegral_algebraMap))]
  simpa only [natDegree_X_pow_sub_C] using
    natDegree_le_of_dvd (minpoly.dvd F x hp) (monic_X_pow_sub_C A hn.ne').ne_zero

private theorem lower_in [FiniteDimensional F E] {m : ℕ} [NeZero m]
    (hz : IsPrimitiveRoot ζ m) (hx : x^m = algebraMap F E A) (hy : y^m = algebraMap F E B)
    (ha : A ≠ 0) (hb : B ≠ 0) (hi : Independent m A B) : m^2 ≤ Module.finrank F E := by
  let M := F⟮x,y⟯
  let u : M := ⟨x, subset_adjoin F _ (by simp)⟩
  let v : M := ⟨y, subset_adjoin F _ (by simp)⟩
  have hu : u^m = algebraMap F M A := Subtype.ext hx
  have hv : v^m = algebraMap F M B := Subtype.ext hy
  have h0 : u ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne m)] at hu
    exact (map_ne_zero (algebraMap F M)).mpr ha hu.symm
  have h1 : v ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne m)] at hv
    exact (map_ne_zero (algebraMap F M)).mpr hb hv.symm
  have hg : F⟮u,v⟯ = ⊤ := by
    apply lift_injective M
    rw [lift_adjoin, lift_top, Set.image_pair]
  rw [← degree hz hu hv h0 h1 hi hg]
  exact Module.finrank_bot_le_finrank_of_isScalarTower F M E

theorem degree_dvd {m l : ℕ} [NeZero m] [NeZero l] (hl : l ∣ m)
    (hz : IsPrimitiveRoot ζ m) (hx : x^m = algebraMap F E A) (hy : y^l = algebraMap F E B)
    (ha : A ≠ 0) (hb : B ≠ 0) (hi : Independent m A B)
    (hg : F⟮x,y⟯ = ⊤) : IsGalois F E ∧ Module.finrank F E = m*l := by
  obtain ⟨d,hd⟩ := hl
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => NeZero.ne m (by rw [hd,h,mul_zero]))
  have hy' : y^m = algebraMap F E (B^d) := by rw [hd, pow_mul, hy, map_pow]
  obtain ⟨hfin,hgal⟩ := finite_galois hz hx hy' hg
  refine ⟨hgal, le_antisymm ?_ ?_⟩
  · have hu := finrank_sup_le F⟮x⟯ F⟮y⟯
    rw [← adjoin_union, Set.singleton_union, hg, finrank_top'] at hu
    exact hu.trans (Nat.mul_le_mul (radical_bound (NeZero.pos m) hx) (radical_bound (NeZero.pos l) hy))
  · obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E (AlgebraicClosure E) y) hd0
    let L := E⟮w⟯
    let t : L := ⟨w, mem_adjoin_simple_self E w⟩
    have ht : t^d = algebraMap E L y := Subtype.ext hw
    have hL : FiniteDimensional E L := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral w)
    have : FiniteDimensional F L := Module.Finite.trans E L
    have hx' : (algebraMap E L x)^m = algebraMap F L A := by
      rw [← map_pow, hx, IsScalarTower.algebraMap_apply F E L]
    have ht' : t^m = algebraMap F L B := by
      rw [hd, Nat.mul_comm l d, pow_mul, ht, ← map_pow, hy, IsScalarTower.algebraMap_apply F E L]
    apply Nat.le_of_mul_le_mul_right _ hd0
    calc
      m*l*d = m^2 := by rw [mul_assoc, ← hd, sq]
      _ ≤ Module.finrank F L := lower_in hz hx' ht' ha hb hi
      _ = Module.finrank F E * Module.finrank E L := (Module.finrank_mul_finrank F E L).symm
      _ ≤ Module.finrank F E * d := Nat.mul_le_mul_left _ (radical_bound hd0 hw)

theorem degree_two {a b : ℕ} (h : b ≤ a) (hz : IsPrimitiveRoot ζ (2^a))
    (hx : x^(2^a) = algebraMap F E A) (hy : y^(2^b) = algebraMap F E B)
    (ha : A ≠ 0) (hb : B ≠ 0) (hi : Independent (2^a) A B)
    (hg : F⟮x,y⟯ = ⊤) : IsGalois F E ∧ Module.finrank F E = 2^a * 2^b :=
  degree_dvd (pow_dvd_pow 2 h) hz hx hy ha hb hi hg

end DucciIIIKummer
