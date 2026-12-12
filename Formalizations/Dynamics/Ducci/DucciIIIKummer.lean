module
public import Formalizations.Dynamics.Ducci.DucciIIIGaloisFiber
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Degrees of independent radical extensions and normality in the length-five case


## Results and constructions

* `DucciIIIKummer.lower`
* `DucciIIIKummer.finite_galois`
* `DucciIIIKummer.degree`
* `DucciIIIKummer.five`
* `DucciIIIKummer.normal`
-/

@[expose] public section
noncomputable section
namespace DucciIIIKummer

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
  {m : ℕ} [NeZero m] {ζ a b : F} {x y : E}

def Independent (m : ℕ) (a b : F) : Prop :=
  ∀ (i j : ℕ) (c : F), a^i * b^j = c^m → m ∣ i ∧ m ∣ j

private def character (hz : IsPrimitiveRoot ζ m) (hx : x^m = algebraMap F E a)
    (hn : x ≠ 0) : Gal(E/F) →* E where
  toFun g := g x / x
  map_one' := by rw [AlgEquiv.one_apply, div_self hn]
  map_mul' g h := by
    have hu : (h x / x)^m = 1 := by
      rw [div_pow, ← map_pow, hx, h.commutes, div_self (hx ▸ pow_ne_zero m hn)]
    have hv : g (h x / x) = h x / x := by
      obtain ⟨i,_,he⟩ := (hz.map_of_injective (algebraMap F E).injective).eq_pow_of_pow_eq_one hu
      rw [← he, map_pow, g.commutes]
    rw [map_div₀] at hv
    rw [AlgEquiv.mul_apply, ← hv, mul_comm, div_mul_div_cancel₀ ((map_ne_zero g).mpr hn)]

omit [NeZero m] in
private theorem fin_eq {i j : Fin m} (h : m ∣ i.val + (m - j.val)) : i = j := by
  rw [← Nat.add_sub_assoc j.isLt.le, ← Nat.modEq_iff_dvd' (by omega : j.val ≤ i.val + m),
    Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt i.isLt] at h
  exact Fin.ext h.symm

omit [NeZero m] in
private theorem eq_of_relation (hi : Independent m a b) {i j : Fin m × Fin m} {c : F}
    (h : a^i.1.val * b^i.2.val = c^m * (a^j.1.val * b^j.2.val)) : i = j := by
  have he : a^(i.1.val+(m-j.1.val)) * b^(i.2.val+(m-j.2.val)) = (c*a*b)^m := by
    calc
      _ = (a^i.1.val * b^i.2.val) * (a^(m-j.1.val) * b^(m-j.2.val)) := by
        rw [pow_add, pow_add]; ring
      _ = c^m * (a^(j.1.val+(m-j.1.val)) * b^(j.2.val+(m-j.2.val))) := by
        rw [h, pow_add, pow_add]; ring
      _ = _ := by
        rw [Nat.add_sub_of_le j.1.isLt.le, Nat.add_sub_of_le j.2.isLt.le, mul_pow, mul_pow, mul_assoc]
  have hh := hi _ _ _ he
  exact Prod.ext (fin_eq hh.1) (fin_eq hh.2)

theorem lower [FiniteDimensional F E] [IsGalois F E]
    (hz : IsPrimitiveRoot ζ m) (hx : x^m = algebraMap F E a) (hy : y^m = algebraMap F E b)
    (h0 : x ≠ 0) (h1 : y ≠ 0) (hi : Independent m a b) :
    m^2 ≤ Module.finrank F E := by
  let w (i : Fin m × Fin m) := x^i.1.val * y^i.2.val
  let v (i : Fin m × Fin m) := a^i.1.val * b^i.2.val
  have hw (i) : w i ≠ 0 := mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1)
  have he (i) : (w i)^m = algebraMap F E (v i) := by
    unfold w v
    rw [mul_pow, pow_right_comm x, pow_right_comm y, hx, hy, map_mul, map_pow, map_pow]
  let χ (i : Fin m × Fin m) := character hz (he i) (hw i)
  have inj : Function.Injective χ := by
    intro i j h
    have hf (g : Gal(E/F)) : g (w i / w j) = w i / w j := by
      have hh : g (w i) / w i = g (w j) / w j := DFunLike.congr_fun h g
      rw [div_eq_div_iff (hw i) (hw j)] at hh
      rw [map_div₀, div_eq_div_iff ((map_ne_zero g).mpr (hw j)) (hw j), hh, mul_comm]
    obtain ⟨c,hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hf
    apply eq_of_relation hi (c := c)
    apply (algebraMap F E).injective
    change algebraMap F E (v i) = algebraMap F E (c^m * v j)
    rw [← he i, map_mul, map_pow, ← he j, ← mul_pow, hc, div_mul_cancel₀ _ (hw j)]
  let := Fintype.ofFinite Gal(E/F)
  have hh := ((linearIndependent_monoidHom Gal(E/F) E).comp χ inj).fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank] at hh
  simpa only [sq] using hh

open Polynomial in
theorem finite_galois [CharZero F] (hz : IsPrimitiveRoot ζ m)
    (hx : x^m = algebraMap F E a) (hy : y^m = algebraMap F E b)
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤) :
    FiniteDimensional F E ∧ IsGalois F E := by
  let f := (X^m - C a) * (X^m - C b)
  have hn : f ≠ 0 := mul_ne_zero (monic_X_pow_sub_C a (NeZero.ne m)).ne_zero
    (monic_X_pow_sub_C b (NeZero.ne m)).ne_zero
  have hs : IsSplittingField F E f := by
    apply isSplittingField_iff_intermediateField.mpr
    constructor
    · have he := hz.map_of_injective (algebraMap F E).injective
      simp only [f, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      exact (X_pow_sub_C_splits_of_isPrimitiveRoot he hx).mul
        (X_pow_sub_C_splits_of_isPrimitiveRoot he hy)
    · rw [eq_top_iff, ← hg]
      apply IntermediateField.adjoin.mono
      intro z h
      rw [mem_rootSet_of_ne hn]
      rcases Set.mem_insert_iff.mp h with rfl | h
      · simp [f, hx]
      · obtain rfl := Set.mem_singleton_iff.mp h
        simp [f, hy]
  have := IsSplittingField.finiteDimensional E f
  have := Normal.of_isSplittingField f (E := E)
  exact ⟨inferInstance, IsGalois.mk⟩

open DucciIIIGaloisFiber in
theorem degree [CharZero F] (hz : IsPrimitiveRoot ζ m)
    (hx : x^m = algebraMap F E a) (hy : y^m = algebraMap F E b)
    (h0 : x ≠ 0) (h1 : y ≠ 0) (hi : Independent m a b)
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤) :
    Module.finrank F E = m^2 := by
  obtain ⟨hfin,hgal⟩ := finite_galois hz hx hy hg
  refine le_antisymm ?_ (lower hz hx hy h0 h1 hi)
  let τ : Gal(F/F) := 1
  have hs : Nonempty (Fiber E τ) := ⟨1, fun _ => rfl⟩
  let f := pair h0 h1 hx hy (show τ a = a from rfl) (show τ b = b from rfl)
  have hf : Function.Injective f := by
    intro s t h
    apply DucciIIIGaloisFiber.ext hg
    · exact (div_left_inj' h0).mp (congrArg (fun w => w.1.val.val) h)
    · exact (div_left_inj' h1).mp (congrArg (fun w => w.2.val.val) h)
  rw [← DucciIIIGaloisFiber.card hs]
  apply (Nat.card_le_card_of_injective f hf).trans
  rw [Nat.card_prod, sq]
  exact Nat.mul_le_mul (card_rootsOfUnity E m) (card_rootsOfUnity E m)

theorem five [CharZero F] {k : ℕ} (hz : IsPrimitiveRoot ζ (5^(k+1)))
    (hx : x^(5^k) = 2) (hy : y^(5^k) = algebraMap F E b)
    (he : b^2 = b+1) (hi : Independent (5^k) 2 b)
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤) :
    IsGalois F E ∧ Module.finrank F E = (5^k)^2 := by
  have hz' := hz.pow (by positivity) (pow_succ' 5 k)
  have hx' := hx.trans (map_ofNat (algebraMap F E) 2).symm
  have h0 : x ≠ 0 := by
    intro hh
    rw [hh, zero_pow (by positivity)] at hx'
    have h2 : (2 : F) = 0 := (algebraMap F E).injective (hx'.symm.trans (map_zero _).symm)
    norm_num at h2
  have h1 : y ≠ 0 := by
    intro hh
    rw [hh, zero_pow (by positivity)] at hy
    have hu : b = 0 := (algebraMap F E).injective (hy.symm.trans (map_zero _).symm)
    simp [hu] at he
  exact ⟨(finite_galois hz' hx' hy hg).2, degree hz' hx' hy h0 h1 hi hg⟩

open Polynomial in
theorem normal [CharZero F] [CharZero E] [Normal ℚ F] [FiniteDimensional ℚ F]
    (hm : Odd m) (hz : IsPrimitiveRoot ζ m) (hx : x^m = 2)
    (hy : y^m = algebraMap F E b) (he : b^2 = b+1)
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤) : Normal ℚ E := by
  obtain ⟨f,hn,hf⟩ : ∃ f : ℚ[X], f ≠ 0 ∧ IsSplittingField ℚ F f := by
    obtain ⟨f,h⟩ := Normal.exists_isSplittingField ℚ F
    by_cases h0 : f = 0
    · refine ⟨1, one_ne_zero, isSplittingField_iff_intermediateField.mpr ⟨by simp, ?_⟩⟩
      simpa [h0] using (isSplittingField_iff_intermediateField.mp h).2
    exact ⟨f,h0,h⟩
  let c := 1-b
  have hc : b*c = -1 := by unfold c; linear_combination -he
  let g : ℚ[X] := (X^m - C 2) * ((X^m)^2 - X^m - 1)
  have heq : g.map (algebraMap ℚ F) = (X^m - C 2) * ((X^m - C b)*(X^m - C c)) := by
    simp only [g, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
      map_ofNat (algebraMap ℚ F) 2, Polynomial.map_one]
    have h1 : C b * C c = (-1 : F[X]) := by rw [← map_mul, hc, map_neg, map_one]
    have h2 : C b + C c = (1 : F[X]) := by rw [← map_add]; simp [c]
    congr 1
    linear_combination X^m * h2 - h1
  have h0 : g.map (algebraMap ℚ F) ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (monic_X_pow_sub_C _ (NeZero.ne m)).ne_zero
      (mul_ne_zero (monic_X_pow_sub_C _ (NeZero.ne m)).ne_zero
        (monic_X_pow_sub_C _ (NeZero.ne m)).ne_zero)
  have hs : IsSplittingField F E (g.map (algebraMap ℚ F)) := by
    apply isSplittingField_iff_intermediateField.mpr
    constructor
    · have hζ := hz.map_of_injective (algebraMap F E).injective
      have hcy : (-y⁻¹)^m = algebraMap F E c := by
        have hbc := congrArg (algebraMap F E) hc
        rw [map_mul, map_neg, map_one, ← hy] at hbc
        have hy0 : y^m ≠ 0 := by intro hh; simp [hh] at hbc
        rw [hm.neg_pow, inv_pow]
        apply mul_left_cancel₀ hy0
        rw [mul_neg, mul_inv_cancel₀ hy0, hbc]
      simp only [heq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
        map_ofNat (algebraMap F E) 2]
      exact (X_pow_sub_C_splits_of_isPrimitiveRoot hζ hx).mul
        ((X_pow_sub_C_splits_of_isPrimitiveRoot hζ hy).mul
          (X_pow_sub_C_splits_of_isPrimitiveRoot hζ hcy))
    · rw [eq_top_iff, ← hg]
      apply IntermediateField.adjoin.mono
      intro z h
      rw [mem_rootSet_of_ne h0, heq]
      rcases Set.mem_insert_iff.mp h with rfl | h
      · simp [hx, map_ofNat]
      · obtain rfl := Set.mem_singleton_iff.mp h
        simp [hy]
  have hgne : g ≠ 0 := by intro h; simp [h] at h0
  have := IsSplittingField.mul (K := F) E f g hn hgne
  exact Normal.of_isSplittingField (f*g)

end DucciIIIKummer
