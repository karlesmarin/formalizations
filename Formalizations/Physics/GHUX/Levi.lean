/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Data.Nat.Dist
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

/-!
# The two sectors of SU(4) in Gelfand–Tsetlin coordinates

Formalizes `th:levi` starting from the cited interlacing branching rule and the Weyl dimension
formula. The charge and parity equations are solved for every Dynkin triple and the rows are
counted by an explicit bijection. The two family indices are 0 for quarks and 1 for leptons. They
serve only to distinguish the two sectors of one and the same representation. The proof does not
rebuild representation theory or the mass mechanism from scratch.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Levi

/-- Intermediate row (h,z,l) for the entries 1,2,4. -/
def Row (a b c n₁ n₂ n₃ : ℕ) (p : ℕ × ℕ × ℕ) : Prop :=
  b+c ≤ p.1 ∧ p.1 ≤ a+b+c ∧ c ≤ p.2.1 ∧ p.2.1 ≤ b+c ∧ p.2.2 ≤ c ∧
  p.1+p.2.1+p.2.2+n₃ = a+2*b+3*c ∧
  n₁ ≤ p.1 ∧ p.2.1 ≤ n₁ ∧ n₂ ≤ p.2.1 ∧ p.2.2 ≤ n₂

/-- The three choices (u,v) are (0,0), (1,0) and (1,1).
In order they are the lower singlet, the doublet and the upper singlet.
The last two equalities are the charges X and 6Y without truncated subtractions. -/
def Charges (a b c e u v n₁ n₂ n₃ n₄ : ℕ) : Prop :=
  n₁+n₂+n₃+n₄ = a+2*b+3*c ∧ n₁+v = n₂+u ∧
  a+2*b+3*c+1 = 4*n₃+4*e ∧
  7*n₃+2+4*e = a+2*b+3*c+3*n₄+3*(u+v)

/-- p and q are the parity bits of the right-handed singlets.
The summand u+v flips both bits for the left-handed doublet. -/
def Sectors (a b c : ℕ) : Prop :=
  ∀ e : ℕ, e ≤ 1 → ∃ p q : ℕ, ∀ u v : ℕ, v ≤ u → u ≤ 1 →
    ∃ n₁ n₂ n₃ n₄ : ℕ, Charges a b c e u v n₁ n₂ n₃ n₄ ∧
      (n₄+u+v)%2 = p ∧ (n₃+n₄+u+v)%2 = q ∧ ∃ x, Row a b c n₁ n₂ n₃ x

/-- Linear cut of the interlacing box. -/
def Bounds (a b c k : ℕ) : Prop :=
  a+2*b+3*c = 4*k+3 ∧ c ≤ k ∧ k+2 ≤ b+c ∧ b+c ≤ 2*k+1

/-- Parametrization of the allowed labels. -/
def Admissible (a b c : ℕ) : Prop :=
  (a+c)%2 = 1 ∧ ∃ j : ℕ, b = 2 + Nat.dist (a+1) c / 2 + 2*j

variable {a b c k e u v n₁ n₂ n₃ n₄ : ℕ}

private theorem from_charges (hn : a+2*b+3*c = 4*k+3)
    (h : Charges a b c e u v n₁ n₂ n₃ n₄) :
    n₁ = k+e+u ∧ n₂ = k+e+v ∧ n₃ = k+1-e ∧ n₄ = k+2-e-u-v := by
  unfold Charges at h
  omega

private theorem bounds_of_sectors (h : Sectors a b c) : ∃ k, Bounds a b c k := by
  obtain ⟨p,q,hq⟩ := h 0 (by decide)
  obtain ⟨p',q',hl⟩ := h 1 (by decide)
  obtain ⟨i,j,l,m,h₀,_,_,x,hx⟩ := hq 0 0 (by decide) (by decide)
  obtain ⟨i',j',l',m',h₁,_,_,y,hy⟩ := hl 1 1 (by decide) (by decide)
  have hn : a+2*b+3*c = 4*l'+3 := by unfold Charges at h₁; omega
  have E := from_charges hn h₀
  have F := from_charges hn h₁
  refine ⟨l',hn,?_,?_,?_⟩ <;> unfold Row at hx hy <;> omega

/-- Integral elimination of k, including the parity of b. -/
theorem admissible_iff_bounds (a b c : ℕ) :
    Admissible a b c ↔ ∃ k, Bounds a b c k := by
  unfold Admissible Bounds Nat.dist
  constructor
  · rintro ⟨ha,j,hb⟩
    refine ⟨(a+2*b+3*c)/4,?_⟩
    omega
  · rintro ⟨k,hn,h₁,h₂,h₃⟩
    refine ⟨by omega,(b-2-((a+1-c)+(c-(a+1)))/2)/2,?_⟩
    omega

/-- We choose the shortest-path coordinate on the diagonal of the rectangle and the admissible
position of z. -/
def row_equiv (h : Bounds a b c k) (he : e ≤ 1) (hv : v ≤ u) (hu : u ≤ 1) :
    {x // Row a b c (k+e+u) (k+e+v) (k+1-e) x} ≃
      Fin (u-v+1) × Fin (1+min a c) where
  toFun p := (⟨p.1.2.1-(k+e+v),by have hp := p.2; unfold Row at hp; omega⟩,
    ⟨if a ≤ c then p.1.1-(b+c) else p.1.2.2,by
      have hp := p.2
      unfold Row at hp
      split <;> omega⟩)
  invFun p :=
    let z := k+e+v+p.1.val
    let s := 2*k+2-v-p.1.val
    let i := p.2.val
    if hsmall : a ≤ c then
      ⟨(b+c+i,z,s-(b+c+i)),by
        unfold Row
        dsimp only [s,z,i]
        unfold Bounds at h
        omega⟩
    else
      ⟨(s-i,z,i),by
        unfold Row
        dsimp only [s,z,i]
        unfold Bounds at h
        omega⟩
  left_inv p := by
    have hp := p.2
    unfold Row at hp
    unfold Bounds at h
    apply Subtype.ext
    dsimp only
    split <;> apply Prod.ext <;> try apply Prod.ext
    all_goals dsimp only
    all_goals omega
  right_inv p := by
    unfold Bounds at h
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> split_ifs <;> dsimp only <;> omega

/-- T1, rule of intrinsic labels of the two sectors. -/
theorem sectors_iff (a b c : ℕ) : Sectors a b c ↔ Admissible a b c := by
  rw [admissible_iff_bounds]
  refine ⟨bounds_of_sectors,?_⟩
  rintro ⟨k,h⟩ e he
  refine ⟨(k+2-e)%2,1,?_⟩
  intro u v hv hu
  have E := row_equiv h he hv hu
  obtain ⟨x,hx⟩ := E.symm (⟨0,by omega⟩,⟨0,by omega⟩)
  have hc : 1 ≤ k := by unfold Bounds at h; omega
  refine ⟨k+e+u,k+e+v,k+1-e,k+2-e-u-v,?_,?_,?_,x,hx⟩ <;>
    unfold Bounds at h
  · unfold Charges; omega
  · omega
  · omega

/-- T1. The multiplicities count copies of a multiplet and not its isospin states. The factor
u-v+1 equals two for the doublet. -/
theorem multiplicity (h : Sectors a b c) (he : e ≤ 1) (hv : v ≤ u) (hu : u ≤ 1)
    (hN : Charges a b c e u v n₁ n₂ n₃ n₄) :
    Nat.card {x // Row a b c n₁ n₂ n₃ x} = (u-v+1)*(1+min a c) := by
  obtain ⟨k,hk⟩ := bounds_of_sectors h
  obtain ⟨rfl,rfl,rfl,_⟩ := from_charges hk.1 hN
  rw [Nat.card_congr (row_equiv hk he hv hu), Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- Weyl formula in the three Dynkin labels. -/
def dimension (a b c : ℕ) :=
  (a+1)*(b+1)*(c+1)*(a+b+2)*(b+c+2)*(a+b+c+3) / 12

private theorem dim_mono {l m n : ℕ} (ha : l ≤ a) (hb : m ≤ b) (hc : n ≤ c) :
    dimension l m n ≤ dimension a b c := by
  unfold dimension
  gcongr

/-- T1, sharp bound and realization in the representation (0,2,1). -/
theorem least_dimension :
    (∀ a b c, Sectors a b c → 60 ≤ dimension a b c) ∧
    Sectors 0 2 1 ∧ dimension 0 2 1 = 60 := by
  refine ⟨?_,(sectors_iff 0 2 1).mpr ⟨by decide,0,by decide⟩,by decide⟩
  intro a b c h
  obtain ⟨ha,j,hb⟩ := (sectors_iff _ _ _).mp h
  unfold Nat.dist at hb
  by_cases hc : c = 0
  · exact le_trans (show 60 ≤ dimension 1 3 0 by decide)
      (dim_mono (by omega) (by omega) (by omega))
  · exact le_trans (show 60 ≤ dimension 0 2 1 by decide)
      (dim_mono (by omega) (by omega) (by omega))

end GHUX.Levi
