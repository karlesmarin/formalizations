/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.EnsayosObservacion.Mitades
public import Formalizations.EnsayosObservacion.Observaciones
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Topology.Closure

/-!
# What an observation guarantees and what remains possible

For sets and an arbitrary reading `h`, the guarantee and possibility operators are obtained from the
two adjunctions of image and preimage in Mathlib. On the box of `Mitades`, the interior and the
closure in the topology of the records are checked, and two orders of quantification are separated.
Reading a signal presupposes the reading relation. No conscious knowledge is ascribed to anyone, and
the modalities of a general topos are not formalized.

## Main results

* `adjunction`: possibility and guarantee for a fixed reading are adjoint.
* `meet_iff`: possibility preserves intersections exactly when `h` is injective.
* `finite_guarantee`: the union of the finite guarantees is the interior in the topology of the
  records.
* `every_prefix`: the intersection of the possibilities is the closure in the same topology.
* `singleton_gap`: four statements on finite readings and the complete ideal profile.
-/

@[expose] public section

namespace Garantias

open Set Function

variable {X Y : Type*} (h : X → Y) (P Q : Set X)

/-- Predicates guaranteed by the reading and compatible with it. The reading `h` need not be
surjective. -/
def K (P : Set X) := h ⁻¹' kernImage h P

def L (P : Set X) := h ⁻¹' (h '' P)

theorem guaranteed (x : X) :
    x ∈ K h P ↔ ∀ y, h y = h x → y ∈ P :=
  ⟨fun g _ e => g e,fun g _ e => g _ e⟩

theorem possible (x : X) :
    x ∈ L h P ↔ ∃ y ∈ P, h y = h x := Iff.rfl

theorem between : K h P ⊆ P ∧ P ⊆ L h P :=
  ⟨(Set.preimage_kernImage (f:=h)).l_u_le P,(Set.image_preimage (f:=h)).le_u_l P⟩

theorem dual : K h Pᶜ = (L h P)ᶜ := by
  rw [K,kernImage_compl]
  rfl

theorem adjunction : GaloisConnection (L h) (K h) :=
  (Set.image_preimage (f:=h)).compose (Set.preimage_kernImage (f:=h))

theorem intersections : K h (P ∩ Q) = K h P ∩ K h Q := (adjunction h).u_inf

theorem unions : L h (P ∪ Q) = L h P ∪ L h Q := (adjunction h).l_sup

theorem fixed_reading (A : Set Y) :
    K h (h ⁻¹' A) = h ⁻¹' A ∧ L h (h ⁻¹' A) = h ⁻¹' A :=
  ⟨(Set.preimage_kernImage (f:=h)).l_u_l_eq_l A,(Set.image_preimage (f:=h)).u_l_u_eq_u A⟩

theorem repeat_tests :
    K h (K h P) = K h P ∧ L h (K h P) = K h P ∧
    K h (L h P) = L h P ∧ L h (L h P) = L h P :=
  ⟨(fixed_reading h _).1,(fixed_reading h _).2,fixed_reading h _⟩

theorem no_gap :
    K h P = L h P ↔ ∃ A : Set Y, P = h ⁻¹' A := by
  constructor
  · intro same
    have e := (between h P).2
    rw [← same] at e
    exact ⟨kernImage h P,Set.Subset.antisymm e (between h P).1⟩
  · rintro ⟨A,rfl⟩
    exact (fixed_reading h A).1.trans (fixed_reading h A).2.symm

theorem left_exact (i : Injective h) : L h P = P := Set.preimage_image_eq _ i

theorem right_exact (i : Injective h) : K h P = P := by
  refine Set.Subset.antisymm (between h _).1 ?_
  intro x hx y e
  rw [i e]
  exact hx

theorem one_reading (x y : X) (e : h x = h y) :
    x ∈ L h {x} ∩ L h {y} ∧ (x ∈ L h ({x} ∩ {y}) ↔ x = y) := by
  refine ⟨⟨⟨x,rfl,rfl⟩,⟨y,rfl,e.symm⟩⟩,?_,?_⟩
  · rintro ⟨z,⟨p,q⟩,_⟩
    exact (show z = x from p).symm.trans q
  · rintro rfl
    exact ⟨x,⟨rfl,rfl⟩,rfl⟩

/-- The saturation `L` respects binary meets of all subsets exactly when the reading already
separates every pair. -/
theorem meet_iff :
    (∀ S T : Set X, L h (S ∩ T) = L h S ∩ L h T) ↔ Injective h := by
  constructor
  · intro u x y e
    have a := one_reading h x y e
    exact a.2.mp (by rw [u]; exact a.1)
  · intro i S T
    rw [left_exact h _ i,left_exact h _ i,left_exact h _ i]

theorem extensive_iff : (∀ S : Set X, S ⊆ K h S) ↔ Injective h := by
  constructor
  · intro u x y e
    exact (guaranteed h {y} y).mp (u {y} rfl) x e
  · intro i S
    exact (right_exact h S i).symm.subset

theorem light :
    let read : Fin 4 → ℕ := fun x => x.val % 2
    0 ∈ L read {0} ∩ L read {2} ∧ 0 ∉ L read ({0} ∩ {2}) ∧
    0 ∉ K read {0} ∧ 0 ∈ K read {0,2} := by
  intro read
  have a := one_reading read 0 2 rfl
  refine ⟨a.1,fun v => (by decide : (0 : Fin 4) ≠ 2) (a.2.mp v),?_,?_⟩
  · intro g
    have bad : (2 : Fin 4)=0 := (guaranteed read {0} 0).mp g 2 rfl
    cases bad
  · rw [guaranteed]
    decide +kernel

open Mitades Observaciones
open scoped Topology

/-- The `k`-th finite card and the ideal profile of all of them. The second datum is not obtained
by running a branch of finite length. -/
def cardAt (k n : ℕ) := signals n n (halves k)

def full (n : ℕ) := fun k => cardAt k n

theorem finite_fiber (k n m : ℕ) :
    cardAt k m = cardAt k n ↔ m ∈ window k n :=
  eq_comm.trans (read_halves _ _ _ _ _)

theorem full_injective : Injective full := by
  intro n m e
  by_contra ne
  obtain ⟨k,d⟩ := Mitades.apart ne
  exact d (congrFun e k)

theorem full_exact (S : Set ℕ) :
    K full S = S ∧ L full S = S :=
  ⟨right_exact full S full_injective,left_exact full S full_injective⟩

theorem given_prefix (S : Set ℕ) (n k : ℕ) :
    n ∈ K (cardAt k) S ↔ window k n ⊆ S := by
  rw [guaranteed]
  exact ⟨fun g m e => g m ((finite_fiber _ _ _).mpr e),
    fun g m e => g ((finite_fiber _ _ _).mp e)⟩

theorem still_possible (S : Set ℕ) (n k : ℕ) :
    n ∈ L (cardAt k) S ↔ (window k n ∩ S).Nonempty := by
  rw [possible]
  exact ⟨fun ⟨m,u,v⟩ => ⟨m,(finite_fiber _ _ _).mp v,u⟩,
    fun ⟨m,u,v⟩ => ⟨m,v,(finite_fiber _ _ _).mpr u⟩⟩

theorem finite_guarantee (S : Set ℕ) :
    (⋃ k, K (cardAt k) S) = @interior ℕ lens S := by
  let : TopologicalSpace ℕ := lens
  ext n
  rw [mem_iUnion,mem_interior]
  constructor
  · rintro ⟨k,g⟩
    exact ⟨window k n,(given_prefix _ _ _).mp g,
      TopologicalSpace.GenerateOpen.basic _ (atomic k n),centre k n⟩
  · rintro ⟨T,ts,opened,a⟩
    obtain ⟨k,g⟩ := inside opened n a
    exact ⟨k,(given_prefix _ _ _).mpr (g.trans ts)⟩

theorem every_prefix (S : Set ℕ) :
    (⋂ k, L (cardAt k) S) = @closure ℕ lens S := by
  let : TopologicalSpace ℕ := lens
  ext n
  rw [mem_iInter,mem_closure_iff]
  constructor
  · intro g T opened a
    obtain ⟨k,hk⟩ := inside opened n a
    obtain ⟨m,u,v⟩ := (still_possible _ _ _).mp (g k)
    exact ⟨m,hk u,v⟩
  · intro g k
    exact (still_possible _ _ _).mpr (g _ (TopologicalSpace.GenerateOpen.basic _ (atomic k n))
      (centre k n))

/-- For each record there is another origin imitating it. A single different origin imitating
all records cannot be chosen. -/
theorem finite_or_all (n : ℕ) :
    (∀ k, ∃ m, m ≠ n ∧ cardAt k m = cardAt k n) ∧
    ¬ (∃ m, m ≠ n ∧ ∀ k, cardAt k m = cardAt k n) := by
  constructor
  · intro k
    exact ⟨n+2^(k+1),by simp,(finite_fiber _ _ _).mpr (neighbour k n)⟩
  · rintro ⟨m,ne,e⟩
    exact ne (full_injective (funext e))

theorem singleton_gap (n : ℕ) :
    n ∈ K full {n} ∧ n ∉ ⋃ k, K (cardAt k) {n} ∧
    n ∈ ⋂ k, L (cardAt k) {n}ᶜ ∧ n ∉ L full {n}ᶜ := by
  rw [(full_exact {n}).1,(full_exact {n}ᶜ).2,mem_iInter]
  refine ⟨rfl,?_,?_,fun h => h rfl⟩
  · intro u
    obtain ⟨k,g⟩ := Set.mem_iUnion.mp u
    obtain ⟨m,ne,e⟩ := (finite_or_all n).1 k
    exact ne ((guaranteed _ _ _).mp g m e)
  · intro k
    obtain ⟨m,ne,e⟩ := (finite_or_all n).1 k
    exact ⟨m,ne,e⟩

/-- In the topology of the records, the sets fixed by one of the two operations at a level `k`
are those recognized by that card. -/
theorem exact_at (k : ℕ) (S : Set ℕ) :
    K (cardAt k) S = L (cardAt k) S ↔ Fixed S k := by
  constructor
  · intro e
    obtain ⟨A,rfl⟩ := (no_gap _ _).mp e
    intro n m g
    simp only [mem_preimage,(finite_fiber _ n m).mpr g]
  · intro g
    have e : L (cardAt k) S = S := by
      refine Set.Subset.antisymm ?_ (between _ _).2
      rintro n ⟨m,v,h⟩
      exact (g n m ((finite_fiber k n m).mp h)).mpr v
    exact (no_gap _ _).mpr ⟨cardAt k '' S,e.symm⟩

end Garantias
