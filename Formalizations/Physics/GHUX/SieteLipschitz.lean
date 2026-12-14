/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.InverseLipschitz
public import Formalizations.Physics.GHUX.SieteMain

/-!
# Lipschitz inverse of `th:siete` by compactness (GHU X, T9, gap H4)

`subBox mmin` is compact, `dataMap` is injective on it (`siete_inj`) and, if its derivative is
injective at each point (remaining gap), `GHUX.General.exists_inverse_lipschitz` gives the bound.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace GHUX.Spectral
namespace Parameters
open Set
noncomputable section

/-- Endpoints of the subbox. -/
def boxLo (mmin : ℝ) : Fin 7 → ℝ := ![500, 2 / 5, 1 / 10, 1 / 5, mmin, 0, 0]
def boxHi : Fin 7 → ℝ := ![5000, 6 / 5, 2 / 5, 1 / 2, 1 / 25, 1 / 5000, 1 / 100000]

theorem subBox_eq {mmin : ℝ} (h0 : 0 ≤ mmin) :
    subBox mmin = Set.pi univ (fun i => Icc (boxLo mmin i) (boxHi i)) := by
  ext x
  simp only [subBox, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, Fin.forall_fin_succ,
    IsEmpty.forall_iff, and_true, boxLo, boxHi, mem_Icc]
  constructor
  · rintro ⟨⟨hf, ht, hq, hr, hm, ha, hb⟩, hmm⟩
    simp only [ofVec] at hf ht hq hr hm ha hb hmm
    refine ⟨hf, ht, hq, hr, ⟨hmm, hm.2⟩, ha, hb⟩ <;> simp_all
  · rintro ⟨hf, ht, hq, hr, hm, ha, hb⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [ofVec] <;> simp_all [mem_Icc] <;> linarith

theorem subBox_compact {mmin : ℝ} (h0 : 0 ≤ mmin) : IsCompact (subBox mmin) := by
  rw [subBox_eq h0]; exact isCompact_univ_pi fun _ => isCompact_Icc

theorem ofVec_injective : Function.Injective ofVec := by
  intro x y h
  have := congrArg Parameters.f h; have h1 := congrArg Parameters.t h
  have h2 := congrArg Parameters.q h; have h3 := congrArg Parameters.r h
  have h4 := congrArg Parameters.m h; have h5 := congrArg Parameters.a h
  have h6 := congrArg Parameters.b h
  funext i; fin_cases i <;> simpa [ofVec] using by assumption

theorem dataMap_injOn {mmin : ℝ} (hm : 0 < mmin) : InjOn dataMap (subBox mmin) := by
  intro x hx y hy h
  have hpx : BoxPos (ofVec x) := ⟨hx.1, lt_of_lt_of_le hm hx.2⟩
  have hpy : BoxPos (ofVec y) := ⟨hy.1, lt_of_lt_of_le hm hy.2⟩
  exact ofVec_injective (siete_inj hpx hpy h)

/-- Lipschitz inverse from the injective strict derivative (gap: rank). -/
theorem siete_lipschitz_of_rank {mmin : ℝ} (hm : 0 < mmin)
    {f' : (Fin 7 → ℝ) → (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ)}
    (hd : ∀ x ∈ subBox mmin, HasStrictFDerivAt dataMap (f' x) x)
    (hi : ∀ x ∈ subBox mmin, Function.Injective (f' x)) :
    ∃ C : ℝ, ∀ x ∈ subBox mmin, ∀ y ∈ subBox mmin, ‖x - y‖ ≤ C * ‖dataMap x - dataMap y‖ :=
  GHUX.General.exists_inverse_lipschitz (subBox_compact hm.le) hd hi (dataMap_injOn hm)

end
end Parameters
end GHUX.Spectral
