/-
Usage example of the reusable layer, area GroupTheory, with the minimal import of that area: the
same code a user pastes into a file of their own project (README, section "Reusable layer").
-/
import Formalizations.Reusable.GroupTheory

open Formalizations.Reusable

open Classical in
/-- Counting colourings up to symmetry (all weights `1`): `|G| · #orbits` is the sum over `g` of
`|C|` to the number of cycles of `g` on `α`, fixed points included. -/
example {G α C : Type*} [Group G] [Fintype G] [MulAction G α] [Fintype α] [Fintype C] :
    letI := arrowAction (G := G) (A := α) (B := C)
    Fintype.card G * Fintype.card (MulAction.orbitRel.Quotient G (α → C)) =
      ∑ g : G, (Fintype.card C) ^
        (Fintype.card (Function.fixedPoints (MulAction.toPerm g : Equiv.Perm α)) +
          (MulAction.toPerm g : Equiv.Perm α).cycleType.card) := by
  let _ := arrowAction (G := G) (A := α) (B := C)
  have h := polya_redfield_card_mul_sum_orbit_weight (G := G) (α := α) (C := C) (R := ℤ)
    (fun _ => 1)
  simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, one_pow, nsmul_eq_mul,
    mul_one, Multiset.map_const', Multiset.prod_replicate] at h
  rw [← Nat.cast_inj (R := ℤ)]
  push_cast
  rw [h]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [pow_add]

/-- Separation: some permutation of `Fin 4` sends `0` outside `{1}` (`1 · 1 < 4`). -/
example : ∃ g : Equiv.Perm (Fin 4), ∀ a ∈ ({0} : Finset (Fin 4)), g • a ∉ ({1} : Finset (Fin 4)) :=
  separation_lemma_of_pretransitive (Equiv.Perm (Fin 4)) (by simp)

/-- Praeger with `m = 1`: if every point moves and no set of two or more points is moved off itself,
there is at most one orbit. -/
example {G Ω : Type*} [Group G] [MulAction G Ω] (hfix : ∀ x : Ω, ∃ g : G, g • x ≠ x)
    (hmove : ∀ (Γ : Finset Ω) (g : G), (∀ x ∈ Γ, g • x ∉ Γ) → Γ.card ≤ 1) :
    Nat.card (MulAction.orbitRel.Quotient G Ω) ≤ 1 :=
  (praeger_bounded_movement 1 le_rfl hfix hmove).2.1

/-- The hypotheses of Praeger's theorem can all hold: the swap on two points moves every point, and no
set of two points is moved off itself, so `m = 1` applies. (Non-vacuity
check.) -/
example : (∀ x : Fin 2, ∃ g : Equiv.Perm (Fin 2), g • x ≠ x) ∧
    (∀ (Γ : Finset (Fin 2)) (g : Equiv.Perm (Fin 2)), (∀ x ∈ Γ, g • x ∉ Γ) → Γ.card ≤ 1) := by
  decide

open scoped Pointwise in
/-- The collineation group of the Fano plane has order 168. -/
example :
    Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 7))
      ({{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}} :
        Finset (Finset (Fin 7)))) = 168 :=
  fanoGroup_card

/-- IBIS, (1) ⟹ (2): for a subgroup of `Equiv.Perm (Fin 3)` whose irredundant bases all have the same
length, every re-ordering of an irredundant base is again one. -/
example (G : Subgroup (Equiv.Perm (Fin 3)))
    (h : ∀ l l', IBIS.IsIrredundantBase G l → IBIS.IsIrredundantBase G l' → l.length = l'.length) :
    ∀ l l', IBIS.IsIrredundantBase G l → l.Perm l' → IBIS.IsIrredundantBase G l' :=
  ((ibis_tfae G).out 1 2).1 h

/-- Chan over `ZMod 5` with `n = 3` (`3 + 1 < 5`): a colouring of `(ZMod 5)³` that only the identity
of `GL₃(ZMod 5)` preserves. -/
example : ∃ Blue : Set (Fin 3 → ZMod 5), ∀ B : GL (Fin 3) (ZMod 5), B ≠ 1 →
    ∃ v : Fin 3 → ZMod 5, v ∉ Blue ∧ Matrix.mulVec (B : Matrix (Fin 3) (Fin 3) (ZMod 5)) v ∈ Blue := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact chan_exists_blue (ZMod 5) 3 (Or.inr ⟨inferInstance, by rw [ZMod.card]; norm_num⟩)

open scoped Pointwise in
/-- Neumann's separation lemma for `Equiv.Perm ℕ` (every orbit is `ℕ`, infinite): some permutation
maps `{0, 1}` off `{0, 1, 2}`. -/
example : ∃ g : Equiv.Perm ℕ, (g • ({0, 1} : Set ℕ)) ∩ {0, 1, 2} = ∅ :=
  neumann_separation_lemma (Equiv.Perm ℕ) (Set.toFinite _) (Set.toFinite _)
    (fun a _ => by rw [MulAction.orbit_eq_univ]; exact Set.infinite_univ)

/-- Wielandt, regular case: a permutation of `ℤ/4` commuting with every translation and fixing `0`
(the element `1` of `Multiplicative (ZMod 4)`) is the identity. -/
example (σ : Equiv.Perm (Multiplicative (ZMod 4)))
    (h : ∀ g : Multiplicative (ZMod 4), σ * MulAction.toPerm g = MulAction.toPerm g * σ)
    (h1 : σ 1 = 1) : σ = 1 :=
  wielandt_centralizing_fixedPoint_eq_one σ h 1 h1
