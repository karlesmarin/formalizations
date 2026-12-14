/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.RingBridge

/-!
# Characteristic polynomial of the thirteen fields

The matrix of the ring with the two insertions is reordered. The sparse Laplace expansion
preserves the thirteen columns and the signs of all the links. A pruning rule for submatrices with
an absent column is also proved.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Spectral
open Matrix GHUX.RingMatrix GHUX.Sparse
open scoped ComplexConjugate

def siteEntry (m t q r a b z : ℂ) : Site → Site → Option ℂ
  | .inl i, .inl j => if i = j then some (if i = 4 then z-a else z) else none
  | .inl i, .inr j => (bond m t q r i j).map Neg.neg
  | .inr j, .inl i => (bond m t q r i j).map Neg.neg
  | .inr i, .inr j => if i = j then some (if i = 3 then z-b else z) else none

private theorem slot_value (m t q r : ℝ) (a b z : ℂ) (i j : Site) :
    value (siteEntry m t q r a b z i j) =
      (Matrix.scalar Site z - model m t q r a b) i j := by
  rcases i with i|i <;> rcases j with j|j
  · by_cases hi : i=j
    · subst j
      by_cases hs : i = 4 <;> simp [siteEntry,value,model,GHUX.Propagator.mass,p,hs]
    · simp [siteEntry,value,model,GHUX.Propagator.mass,hi]
  · cases h : bond m t q r i j <;>
      simp [siteEntry,value,model,GHUX.Propagator.mass,coupling,h]
  · cases h : bond m t q r j i <;>
      simp [siteEntry,value,model,GHUX.Propagator.mass,coupling,h]
  · by_cases hi : i=j
    · subst j
      by_cases hs : i = 3 <;> simp [siteEntry,value,model,GHUX.Propagator.mass,rsite,hs]
    · simp [siteEntry,value,model,GHUX.Propagator.mass,hi]

def site (i : ℕ) : Site :=
  if h : i < 7 then .inl ⟨i,h⟩ else .inr ⟨(i-7)%6,Nat.mod_lt _ (by decide)⟩

def entry (m t q r a b z : ℂ) (i j : ℕ) :=
  siteEntry m t q r a b z (site i) (site j)

def visit : Fin 13 → ℕ := ![0,7,1,2,8,6,9,3,12,5,11,4,10]

def order : Fin 13 ≃ Site :=
  Equiv.ofBijective (site ∘ visit) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by intro i j; revert i j; decide,by simp [Site]⟩

theorem char_listed (m t q r : ℝ) (a b z : ℂ) :
    (model m t q r a b).charpoly.eval z =
      listed (entry m t q r a b z) [0,7,1,2,8,6,9,3,12,5,11,4,10] [0,7,1,2,8,6,9,3,12,5,11,4,10] := by
  have he : List.ofFn visit = [0,7,1,2,8,6,9,3,12,5,11,4,10] := by decide
  rw [Matrix.eval_charpoly,← det_submatrix_equiv_self order,← he,← via_lists,laplace_eq_det]
  congr 1
  ext i j
  exact (slot_value m t q r a b z (order i) (order j)).symm

private theorem no_entry {n : ℕ} (M : ℕ → ℕ → Option ℂ) (u v : Fin n → ℕ)
    (j : Fin n) (h : (List.ofFn u).all (fun i => (M i (v j)).isNone) = true) :
    listed M (List.ofFn u) (List.ofFn v) = 0 := by
  rw [← via_lists,laplace_eq_det]
  apply det_eq_zero_of_column_eq_zero j
  intro i
  have hh := List.all_eq_true.mp h (u i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  rw [Matrix.of_apply,value,Option.isNone_iff_eq_none.mp hh]
  rfl

theorem absent (M : ℕ → ℕ → Option ℂ) (us vs : List ℕ)
    (eq : us.length = vs.length) (j : Fin vs.length)
    (h : us.all (fun i => (M i (vs.get j)).isNone) = true) :
    listed M us vs = 0 := by
  let f := us.get ∘ (finCongr eq).symm
  have he : List.ofFn f = us := by
    refine List.ext_getElem (by simp [eq]) ?_
    intro i hi hu
    simp [f]
  have hu := no_entry M f vs.get j (by rw [he]; exact h)
  rwa [he,List.ofFn_get] at hu

end GHUX.Spectral
