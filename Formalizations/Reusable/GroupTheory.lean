/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, Claude (AI assistant)
-/
module

public import Formalizations.GroupTheory.GroupAction.FanoOrder
public import Formalizations.GroupTheory.GroupAction.PolyaRedfield
public import Formalizations.GroupTheory.GroupAction.Separation
public import Formalizations.GroupTheory.GroupAction.BoundedMovement
public import Formalizations.GroupTheory.GroupAction.IBIS
public import Formalizations.GroupTheory.GroupAction.ChanGL
public import Formalizations.MusicTheory.NeoRiemannian

/-!
# Reusable layer: group actions

Stable names for results on group actions. Each theorem is proved by the archive theorem it
re-exposes (no proof is copied). The modules imported here import only Mathlib. All are general group
theory except `Formalizations.MusicTheory.NeoRiemannian`, the formal core of a note of ours on the
neo-Riemannian `PLR` group, from which only the abstract centralizer lemma (Wielandt's theorem in the
regular case) is re-exposed.

## Main results

* `Formalizations.Reusable.praeger_bounded_movement`: Praeger's theorem on bounded movement
  (archive: `Praeger.bounded_movement`).
* `Formalizations.Reusable.separation_lemma_of_pretransitive`: if `G` acts pretransitively on `Ω` and
  `#A · #B < #Ω`, some `g` moves `A` off `B` (archive: `TotD.separation_lemma_of_pretransitive`).
* `Formalizations.Reusable.polya_redfield_card_mul_sum_orbit_weight`: the weighted Pólya–Redfield
  enumeration theorem for colourings `α → C` under Mathlib's `arrowAction` (archive:
  `PolyaRedfield.card_mul_sum_orbit_weight`).
* `Formalizations.Reusable.ibis_tfae`: the Cameron–Fon-Der-Flaass IBIS theorem, equal lengths of
  irredundant bases, invariance under re-ordering and matroid bases are equivalent (archive: `IBIS.tfae`).
* `Formalizations.Reusable.chan_exists_blue`: Melody Chan's theorem, a two-colouring of `Fⁿ` that
  no invertible matrix other than the identity preserves (archive: `Chan.exists_blue`).
* `Formalizations.Reusable.neumann_separation_lemma`: P. M. Neumann's separation lemma, finite sets
  of points with infinite orbits can be moved off any finite set (archive:
  `TotD.neumann_separation_lemma`).
* `Formalizations.Reusable.wielandt_centralizing_fixedPoint_eq_one`: a permutation commuting with a
  transitive action and fixing a point is the identity (archive:
  `MusicTheory.Duality.centralizing_fixedPoint_eq_one`).
-/

@[expose] public section

namespace Formalizations.Reusable

open Classical in
/-- **The Pólya–Redfield enumeration theorem** (weighted form). A finite group `G` acting on a
finite set `α` acts on colourings `F : α → C` by Mathlib's `arrowAction`, `(g • F) a = F (g⁻¹ • a)`.
Give each colour a weight `w c` in a commutative ring and each colouring the weight
`W F = ∏ₐ w (F a)`. Then
`|G| · Σ_{orbits O} W O = Σ_{g ∈ G} p₁^{fix g} · ∏_{cycles of g of length k ≥ 2} p_k`, where
`p_k = Σ_c (w c)^k`: the cycle index of the action evaluated at the power sums of the weights
(Mathlib's `Equiv.Perm.cycleType` lists the cycles of length at least `2`; the fixed points are the
cycles of length `1`). With `w = 1` it counts colourings up to symmetry.

* Archive: `PolyaRedfield.card_mul_sum_orbit_weight`
  (`Formalizations.GroupTheory.GroupAction.PolyaRedfield`, a weighted Burnside lemma plus the
  factorization of the fixed colourings over the cycles); the module cites no paper DOI of ours.
* Classical reference: J. H. Redfield, *The theory of group-reduced distributions*, Amer. J. Math.
  49 (1927) 433–455; G. Pólya, Acta Math. 68 (1937) 145–254.
* Example: the necklaces of `4` beads in `2` colours up to rotation (`G = ZMod 4` acting on itself)
  are `(2⁴ + 2 + 2² + 2) / 4 = 6`. -/
theorem polya_redfield_card_mul_sum_orbit_weight {G α C R : Type*} [Group G] [Fintype G]
    [MulAction G α] [Fintype α] [Fintype C] [CommRing R] (w : C → R) :
    letI := arrowAction (G := G) (A := α) (B := C)
    (Fintype.card G : R) * ∑ O : MulAction.orbitRel.Quotient G (α → C), ∏ a, w (O.out a) =
      ∑ g : G, (∑ c, w c) ^ (Fintype.card (Function.fixedPoints (MulAction.toPerm g : Equiv.Perm α))) *
        ((MulAction.toPerm g : Equiv.Perm α).cycleType.map (fun k => ∑ c, w c ^ k)).prod :=
  PolyaRedfield.card_mul_sum_orbit_weight w


/-- **Separation lemma (transitive case).** If a group `G` acts pretransitively on `Ω` and `A B : Finset Ω`
satisfy `#A · #B < #Ω`, then some `g : G` maps `A` off `B`: `g • a ∉ B` for all `a ∈ A`. No finiteness of
`G` or `Ω` is assumed; the hypothesis forces `Ω` to be finite (`Nat.card` of an infinite type is `0`).

* Archive: `TotD.separation_lemma_of_pretransitive` (`Formalizations.GroupTheory.GroupAction.Separation`, a
  covering argument by B. H. Neumann's coset-cover lemma, `Subgroup.exists_index_le_card_of_leftCoset_cover`);
  the module cites no paper DOI of ours.
* Classical reference: P. J. Cameron, *Synchronization*, LTCC lecture notes, 2010, Lecture 3 (as cited in the
  archive module).
* Example: in `Perm (Fin 4)` some permutation moves `0` off `{1}`, since `1 · 1 < 4`. -/
theorem separation_lemma_of_pretransitive (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsPretransitive G Ω] {A B : Finset Ω} (h : A.card * B.card < Nat.card Ω) :
    ∃ g : G, ∀ a ∈ A, g • a ∉ B :=
  TotD.separation_lemma_of_pretransitive G h

/-- **Praeger's theorem on bounded movement.** Let a group `G` act on `Ω` so that every point is moved by
some element, and suppose that whenever `g` maps a finite set `Γ` off itself, `#Γ ≤ m` (with `m ≥ 1`).
Then `Ω` is finite, there are at most `2m − 1` orbits, every orbit has at most `3m` points, and
`|Ω| ≤ 3m + t − 1`, where `t` is the number of orbits.

* Archive: `Praeger.bounded_movement` (`Formalizations.GroupTheory.GroupAction.BoundedMovement`); the
  module cites no paper DOI of ours.
* Classical reference: C. E. Praeger, *On permutation groups with bounded movement*, J. Algebra 144
  (1991) 436–442; R. Whitty, Theorem of the Day, «Praeger's Theorem on Bounded Movement».
* Example: with `m = 1` there is at most one orbit. -/
theorem praeger_bounded_movement {G Ω : Type*} [Group G] [MulAction G Ω] (m : ℕ) (hm : 1 ≤ m)
    (hfix : ∀ x : Ω, ∃ g : G, g • x ≠ x)
    (hmove : ∀ (Γ : Finset Ω) (g : G), (∀ x ∈ Γ, g • x ∉ Γ) → Γ.card ≤ m) :
    Finite Ω ∧ Nat.card (MulAction.orbitRel.Quotient G Ω) ≤ 2 * m - 1 ∧
      (∀ x : Ω, Nat.card (MulAction.orbit G x) ≤ 3 * m) ∧
      Nat.card Ω ≤ 3 * m + Nat.card (MulAction.orbitRel.Quotient G Ω) - 1 :=
  Praeger.bounded_movement m hm hfix hmove

open scoped Pointwise in
/-- The collineation group of the Fano plane has order 168.
The group is the stabilizer of the seven lines on `Fin 7`.
Archive: `TotD.fanoGroup_card`. -/
theorem fanoGroup_card :
    Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 7))
      ({{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}} :
        Finset (Finset (Fin 7)))) = 168 :=
  TotD.fanoGroup_card

/-- **The Cameron–Fon-Der-Flaass IBIS theorem.** For a permutation group `G` on a finite set `Ω`,
the following are equivalent: (1) all irredundant bases of `G` have the same length; (2) every
re-ordering of an irredundant base is an irredundant base; (3) the underlying sets of the irredundant
bases are exactly the bases of a matroid on `Ω`. An irredundant base (`IBIS.IsIrredundantBase G l`)
is a list of points whose successive pointwise stabilizers strictly decrease down to the trivial
subgroup.

* Archive: `IBIS.tfae` (`Formalizations.GroupTheory.GroupAction.IBIS`); the module cites no paper
  DOI of ours.
* Classical reference: P. J. Cameron, D. G. Fon-Der-Flaass, *Bases for permutation groups and
  matroids*, European J. Combin. 16 (1995) 537–544; R. Whitty, Theorem of the Day, «The
  Cameron–Fon-Der-Flaass IBIS Theorem».
* Example: for every subgroup `G` of `Equiv.Perm (Fin 3)`, if all irredundant bases have the same
  length, then every re-ordering of an irredundant base is again one ((1) ⟹ (2)). -/
theorem ibis_tfae {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Equiv.Perm Ω)) :
    List.TFAE
      [∀ l l', IBIS.IsIrredundantBase G l → IBIS.IsIrredundantBase G l' → l.length = l'.length,
       ∀ l l', IBIS.IsIrredundantBase G l → l.Perm l' → IBIS.IsIrredundantBase G l',
       ∃ M : Matroid Ω, M.E = Set.univ ∧
         ∀ B, M.IsBase B ↔ ∃ l, IBIS.IsIrredundantBase G l ∧ {x | x ∈ l} = B] :=
  IBIS.tfae G

open Matrix in
/-- **Melody Chan's theorem on `GL_n(F)`.** Let `F` be a field, infinite or finite with
`|F| > n + 1`. Then the vectors of `Fⁿ` can be coloured Blue (a set `Blue`) and Green (its
complement) so that every invertible `n × n` matrix `B ≠ 1` sends some Green vector to a Blue one:
the identity is the only invertible matrix preserving the colouring, i.e. the distinguishing number
of `GL_n(F)` acting on `Fⁿ` is `2`.

* Archive: `Chan.exists_blue` (`Formalizations.GroupTheory.GroupAction.ChanGL`; Blue is
  `{α^i e_j : j : Fin n, 0 ≤ i ≤ j}` for an `α ≠ 0` with `α^r ≠ 1` for `1 ≤ r ≤ n`); the module cites no paper
  DOI of ours.
* Classical reference: M. Chan, *The maximum distinguishing number of a group*, Electron. J. Combin.
  13 (2006) R70; R. Whitty, Theorem of the Day, «A Theorem of Melody Chan on Group Actions».
* Example: over `ZMod 5` (`5 > 3 + 1`) there is such a colouring of `(ZMod 5)³`. -/
theorem chan_exists_blue (F : Type*) [Field F] (n : ℕ)
    (hF : Infinite F ∨ ∃ _ : Fintype F, n + 1 < Fintype.card F) :
    ∃ Blue : Set (Fin n → F), ∀ B : GL (Fin n) F, B ≠ 1 →
      ∃ v : Fin n → F, v ∉ Blue ∧ (B : Matrix (Fin n) (Fin n) F) *ᵥ v ∈ Blue :=
  Chan.exists_blue F n hF

open scoped Pointwise in
/-- **P. M. Neumann's separation lemma.** Let a group `G` act on `Ω` and let `A`, `B` be finite
subsets of `Ω`. If the orbit of every point of `A` is infinite, some `g : G` moves `A` off `B`:
`(g • A) ∩ B = ∅`. Proof: otherwise `G` is covered by finitely many cosets of point stabilizers of
`A`, so by B. H. Neumann's covering lemma one of them has finite index, i.e. a finite orbit.

* Archive: `TotD.neumann_separation_lemma` (`Formalizations.GroupTheory.GroupAction.Separation`, via
  Mathlib's `Subgroup.exists_index_le_card_of_leftCoset_cover`); the module cites no paper DOI of
  ours.
* Classical reference: P. M. Neumann's lemma, as cited in P. J. Cameron, *Synchronization*, LTCC
  lecture notes (2010), Lecture 3, and J. Araújo, P. J. Cameron, B. Steinberg, *Between primitive
  and 2-transitive: synchronization and its friends*, EMS Surv. Math. Sci. 4 (2017) 101–184.
* Example: some permutation of `ℕ` maps `{0, 1}` off `{0, 1, 2}`. -/
theorem neumann_separation_lemma (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω] {A B : Set Ω}
    (hA : A.Finite) (hB : B.Finite) (horb : ∀ a ∈ A, (MulAction.orbit G a).Infinite) :
    ∃ g : G, (g • A) ∩ B = ∅ :=
  TotD.neumann_separation_lemma G hA hB horb

/-- **Wielandt's theorem, regular case: the centralizer of a transitive group is semiregular.** If a
group `G` acts pretransitively on `α`, a permutation `σ` of `α` that commutes with every
`MulAction.toPerm g` and fixes one point is the identity. Hence evaluation at a point embeds the
centralizer of a transitive group into `α`.

* Archive: `MusicTheory.Duality.centralizing_fixedPoint_eq_one`
  (`Formalizations.MusicTheory.NeoRiemannian`, where it identifies the neo-Riemannian `PLR` group
  with the centralizer of the `T/I` group).
* Paper: none for this lemma; the archive module is the formal core of C. Marín, *A tritone-centered
  self-duality: the set class 6-30 and its order-12 neo-Riemannian dual*, Zenodo (2026),
  doi:10.5281/zenodo.20820961.
* Classical reference: H. Wielandt, *Finite Permutation Groups*, Academic Press (1964) (the
  centralizer of a transitive group is semiregular); A. S. Crans, T. M. Fiore, R. Satyendra,
  *Musical actions of dihedral groups*, Amer. Math. Monthly 116 (2009) 479–495.
* Example: a permutation of `ℤ/4` (as `Multiplicative (ZMod 4)` acting on itself by translation)
  that commutes with every translation and fixes `0` (the element `1` of `Multiplicative (ZMod 4)`)
  is the identity. -/
theorem wielandt_centralizing_fixedPoint_eq_one {G α : Type*} [Group G] [MulAction G α]
    [MulAction.IsPretransitive G α] (σ : Equiv.Perm α)
    (hcomm : ∀ g : G, σ * MulAction.toPerm g = MulAction.toPerm g * σ)
    (a : α) (hfix : σ a = a) : σ = 1 :=
  MusicTheory.Duality.centralizing_fixedPoint_eq_one σ hcomm a hfix

end Formalizations.Reusable
