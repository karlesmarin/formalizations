/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDual7

/-!
# `th:peso` (2), kernel of the differential: case `S > 0` (GHU X, T8)

`coordIns p` are the coordinates `(f,t,q,r,m²,α,β)`. If `dpsi(w) = 0` the dual path
`x + εw` has the same data as `x`; the power sums give the `d_k` (Newton) and
`core_pos` forces `w = 0` when `α + β > 0`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral

noncomputable section

local notation "ι" => (TrivSqZeroExt.inl : ℝ → Dn)

/-- Coordinates `(f,t,q,r,m²,α,β)` of a point. -/
def coordIns (p : Parameters) : Fin 7 → ℝ := ![p.f, p.t, p.q, p.r, p.m ^ 2, p.a, p.b]

def Cst (x : Fin 7 → ℝ) : Fin 7 → Dn := fun i => TrivSqZeroExt.inl (x i)

def Epath (x w : Fin 7 → ℝ) : Fin 7 → Dn := fun i => TrivSqZeroExt.inl (x i) + TrivSqZeroExt.inr (w i)

theorem psiR_const (x : Fin 7 → ℝ) (j : Fin 10) :
    psiR (Cst x) j = TrivSqZeroExt.inl (psiR x j) := by
  have := map_psiR (TrivSqZeroExt.inlAlgHom ℝ ℝ ℝ) x j
  show psiR (fun i => TrivSqZeroExt.inl (x i)) j = _
  simpa using this.symm

theorem fst_psiR (E : Fin 7 → Dn) (j : Fin 10) :
    (psiR E j).fst = psiR (fun i => (E i).fst) j :=
  map_psiR (TrivSqZeroExt.fstHom ℝ ℝ ℝ) E j

theorem psiR_Epath_eq (x w : Fin 7 → ℝ) (j : Fin 10) (h : (psiR (Epath x w) j).snd = 0) :
    psiR (Epath x w) j = psiR (Cst x) j := by
  apply TrivSqZeroExt.ext
  · rw [fst_psiR, psiR_const]
    simp [Epath]
  · rw [h, psiR_const]
    simp

theorem psiR_zero' {R : Type*} [CommRing R] [Algebra ℝ R] (x : Fin 7 → R) :
    psiR x 0 = ZR (x 0) (x 2) := by
  simp [psiR]

theorem psiR_succ {R : Type*} [CommRing R] [Algebra ℝ R] (x : Fin 7 → R) (k : ℕ) (hk : 1 ≤ k)
    (hk9 : k ≤ 9) :
    psiR x ⟨k, by omega⟩ = TnR (dd (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)) k := by
  have hk0 : k ≠ 0 := by omega
  simp only [psiR, hk0, ite_false]
  rfl

theorem dd_of_Tn (d d' : ℕ → Dn) (M : ℕ) (h : ∀ k, 1 ≤ k → k ≤ M → TnR d k = TnR d' k) :
    ∀ k, 1 ≤ k → k ≤ M → d k = d' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1 hkM
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have e := h (n + 1) hk1 hkM
    rw [TnR, TnR] at e
    have hs : ∑ i : Fin n, TnR d (i + 1) * d (n - i) = ∑ i : Fin n, TnR d' (i + 1) * d' (n - i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h (i + 1) (by omega) (by omega), ih (n - i) (by omega) (by omega) (by omega)]
    rw [hs] at e
    have hu : ϖ ((n : Dn) + 1) ≠ 0 := by
      rw [map_add, map_natCast, map_one]
      positivity
    apply cancel hu
    linear_combination -e

theorem ker_data (x w : Fin 7 → ℝ) (hw : ∀ j, (psiR (Epath x w) j).snd = 0) :
    (∀ k, 1 ≤ k → k ≤ 9 →
      dd (Epath x w 0) (Epath x w 1) (Epath x w 2) (Epath x w 3) (Epath x w 4) (Epath x w 5)
        (Epath x w 6) k =
      dd (Cst x 0) (Cst x 1) (Cst x 2) (Cst x 3) (Cst x 4) (Cst x 5) (Cst x 6) k) ∧
    ZR (Epath x w 0) (Epath x w 2) = ZR (Cst x 0) (Cst x 2) := by
  have hEC := fun j => psiR_Epath_eq x w j (hw j)
  have hT : ∀ k, 1 ≤ k → k ≤ 9 →
      TnR (dd (Epath x w 0) (Epath x w 1) (Epath x w 2) (Epath x w 3) (Epath x w 4)
        (Epath x w 5) (Epath x w 6)) k =
      TnR (dd (Cst x 0) (Cst x 1) (Cst x 2) (Cst x 3) (Cst x 4) (Cst x 5) (Cst x 6)) k := by
    intro k h1 h9
    have := hEC ⟨k, by omega⟩
    rwa [psiR_succ _ k h1 h9, psiR_succ _ k h1 h9] at this
  refine ⟨dd_of_Tn _ _ 9 hT, ?_⟩
  have hZ := hEC 0
  rwa [psiR_zero', psiR_zero'] at hZ

theorem core_of_ker (p : Parameters) (hp : Box p) (hpos : 0 < p.a + p.b) (w : Fin 7 → ℝ)
    (hw : ∀ j, (psiR (Epath (coordIns p) w) j).snd = 0) : w = 0 := by
  obtain ⟨hd, hZ⟩ := ker_data (coordIns p) w hw
  have key := core_pos p hp hpos (Epath (coordIns p) w 0) (Epath (coordIns p) w 1)
    (Epath (coordIns p) w 2) (Epath (coordIns p) w 3) (Epath (coordIns p) w 4)
    (Epath (coordIns p) w 5) (Epath (coordIns p) w 6)
    (by simp [Epath, coordIns, ϖ_apply]) (by simp [Epath, coordIns, ϖ_apply])
    (by simp [Epath, coordIns, ϖ_apply]) (by simp [Epath, coordIns, ϖ_apply])
    (by simpa [Cst, coordIns] using hZ) (by simpa [Cst, coordIns] using hd)
  funext i
  have hi : ∀ (c : ℝ) (y : Dn), y = TrivSqZeroExt.inl c + TrivSqZeroExt.inr (w i) →
      y = TrivSqZeroExt.inl c → w i = 0 := by
    intro c y h1 h2
    have := congrArg TrivSqZeroExt.snd (h1.symm.trans h2)
    simpa using this
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := key
  fin_cases i
  · exact hi _ _ rfl k0
  · exact hi _ _ rfl k1
  · exact hi _ _ rfl k2
  · exact hi _ _ rfl k3
  · exact hi _ _ rfl k4
  · exact hi _ _ rfl k5
  · exact hi _ _ rfl k6

end

end GHUX.Spectral.Peso
