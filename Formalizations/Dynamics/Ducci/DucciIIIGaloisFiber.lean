module
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Radical multipliers in a Galois restriction fibre of full relative degree


## Results and constructions

* `DucciIIIGaloisFiber.nonempty`
* `DucciIIIGaloisFiber.card`
* `DucciIIIGaloisFiber.ext`
* `DucciIIIGaloisFiber.bijective`
* `DucciIIIGaloisFiber.count`
* `DucciIIIGaloisFiber.five`
-/

@[expose] public section
noncomputable section
namespace DucciIIIGaloisFiber

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

abbrev Fiber (E : Type*) [Field E] [Algebra K E] [Algebra F E] (τ : Gal(F/K)) :=
  {σ : Gal(E/K) // ∀ a : F, σ (algebraMap F E a) = algebraMap F E (τ a)}

variable {E : Type*} [Field E] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
  {τ : Gal(F/K)}

theorem nonempty (E : Type*) [Field E] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [Normal K E] (τ : Gal(F/K)) : Nonempty (Fiber E τ) :=
  ⟨τ.liftNormal E, τ.liftNormal_commutes E⟩

def fiberEquiv (s : Fiber E τ) : Gal(E/F) ≃ Fiber E τ where
  toFun g := ⟨(g.restrictScalars K).trans s.val, fun a => by
    rw [AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply, g.commutes, s.property]⟩
  invFun t := AlgEquiv.ofRingEquiv (f := (t.val.trans s.val.symm).toRingEquiv) fun a => by
    change s.val.symm (t.val (algebraMap F E a)) = _
    rw [t.property, ← s.property, AlgEquiv.symm_apply_apply]
  left_inv g := AlgEquiv.ext fun a => s.val.symm_apply_apply (g a)
  right_inv t := Subtype.ext (AlgEquiv.ext fun a => s.val.apply_symm_apply (t.val a))

theorem card [FiniteDimensional F E] [IsGalois F E] (hs : Nonempty (Fiber E τ)) :
    Nat.card (Fiber E τ) = Module.finrank F E := by
  rw [← Nat.card_congr (fiberEquiv hs.some), IsGalois.card_aut_eq_finrank]

variable {m : ℕ} [NeZero m] {x y : E} {a b : F}

def multiplier (hx : x ≠ 0) (hxa : x^m = algebraMap F E a) (ha : τ a = a)
    (s : Fiber E τ) : rootsOfUnity m E :=
  rootsOfUnity.mkOfPowEq (s.val x / x) (by
    rw [div_pow, ← map_pow, hxa, s.property, ha, div_self (hxa ▸ pow_ne_zero m hx)])

def pair (hx : x ≠ 0) (hy : y ≠ 0) (hxa : x^m = algebraMap F E a)
    (hyb : y^m = algebraMap F E b) (ha : τ a = a) (hb : τ b = b)
    (s : Fiber E τ) : rootsOfUnity m E × rootsOfUnity m E :=
  (multiplier hx hxa ha s, multiplier hy hyb hb s)

omit [IsScalarTower K F E] in
theorem ext (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤)
    {s t : Fiber E τ} (hx : s.val x = t.val x) (hy : s.val y = t.val y) : s = t := by
  refine Subtype.ext (AlgEquiv.ext fun z => ?_)
  have hz : z ∈ IntermediateField.adjoin F ({x,y} : Set E) := by rw [hg]; trivial
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hx
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact hy
  | algebraMap a => rw [s.property, t.property]
  | add _ _ _ _ hu hv => rw [map_add, map_add, hu, hv]
  | inv _ _ hu => rw [map_inv₀, map_inv₀, hu]
  | mul _ _ _ _ hu hv => rw [map_mul, map_mul, hu, hv]

theorem bijective [FiniteDimensional F E] [IsGalois F E]
    (hs : Nonempty (Fiber E τ)) (hd : Module.finrank F E = m^2)
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxa : x^m = algebraMap F E a)
    (hyb : y^m = algebraMap F E b) (ha : τ a = a) (hb : τ b = b) :
    Function.Bijective (pair hx hy hxa hyb ha hb) := by
  apply Function.Injective.bijective_of_nat_card_le
  · intro s t h
    apply ext hg
    · exact (div_left_inj' hx).mp (congrArg (fun w => w.1.val.val) h)
    · exact (div_left_inj' hy).mp (congrArg (fun w => w.2.val.val) h)
  · rw [card hs, hd, Nat.card_prod, sq]
    exact Nat.mul_le_mul (card_rootsOfUnity E m) (card_rootsOfUnity E m)

theorem count [FiniteDimensional F E] [IsGalois F E]
    (hs : Nonempty (Fiber E τ)) (hd : Module.finrank F E = m^2)
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxa : x^m = algebraMap F E a)
    (hyb : y^m = algebraMap F E b) (ha : τ a = a) (hb : τ b = b) :
    Nat.card (Fiber E τ) = m^2 ∧
    Nat.card {s : Fiber E τ // s.val x = x ∧ s.val y = y} = 1 := by
  refine ⟨(card hs).trans hd, Nat.card_eq_one_iff_unique.mpr ⟨?_, ?_⟩⟩
  · exact ⟨fun s t => Subtype.ext (ext hg (s.property.1.trans t.property.1.symm)
      (s.property.2.trans t.property.2.symm))⟩
  · obtain ⟨s,h⟩ := (bijective hs hd hg hx hy hxa hyb ha hb).surjective (1,1)
    refine ⟨s, ?_, ?_⟩
    · exact (div_eq_one_iff_eq hx).mp (congrArg (fun w => w.1.val.val) h)
    · exact (div_eq_one_iff_eq hy).mp (congrArg (fun w => w.2.val.val) h)

theorem five [FiniteDimensional F E] [IsGalois F E] [Normal K E]
    {k : ℕ} (hd : Module.finrank F E = (5^k)^2)
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxa : x^(5^k) = algebraMap F E a)
    (hyb : y^(5^k) = algebraMap F E b) (ha : τ a = a) (hb : τ b = b) :
    (Nat.card {s : Fiber E τ // s.val x = x ∧ s.val y = y} : ℚ) /
      Nat.card (Fiber E τ) = 1 / 5^(2*k) := by
  obtain ⟨ht,hu⟩ := count (nonempty E τ) hd hg hx hy hxa hyb ha hb
  rw [ht, hu, Nat.cast_one, Nat.cast_pow, Nat.cast_pow, mul_comm 2, pow_mul]
  norm_num

end DucciIIIGaloisFiber
