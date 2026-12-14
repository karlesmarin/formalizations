/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoTraces

/-!
# `th:peso` (1), determination (GHU X, T8)

Without insertions, `Z_a` and the even sums `sqSum 1..4` determine `(f,t,q,r,m²)`:
odd coefficients zero, odd traces zero and even ones real (Newton), prefix of eight data,
`phi_coord` and `phi_injOn`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral
open GHUX.Spectral.Parameters (phi coord ConsBox Za sqSum powerSum Conservative SameCoord phi_coord)

theorem data_odd_zero (p : Parameters) (hp : Conservative p) (k : ℕ)
    (hk : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) : p.data k = 0 := by
  obtain ⟨ha, hb⟩ := hp
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp [Parameters.data, Parameters.raw, Parameters.center, Parameters.s, ha, hb]

theorem traces_conservative (p q : Parameters) (cp : Conservative p) (cq : Conservative q)
    (hS : ∀ k ∈ Finset.Icc 1 4, sqSum p k = sqSum q k) :
    Traces p.physical q.physical 8 := by
  have hcoef : ∀ r : Parameters, Conservative r → ∀ i ≤ 8, i % 2 = 1 →
      r.physical.charpolyRev.coeff i = 0 := by
    intro r hr i hi hodd
    rw [Parameters.data_coeff r (by omega)]
    have : r.data i = 0 := by
      apply data_odd_zero r hr
      omega
    simp [this]
  have hreal : ∀ r : Parameters, ∀ i ≤ 8, (r.physical.charpolyRev.coeff i).im = 0 := by
    intro r i hi
    rw [Parameters.data_coeff r (by omega)]
    simp
  intro i hi
  by_cases hodd : (i + 1) % 2 = 1
  · rw [trace_odd_zero p.physical 8 (hcoef p cp) i (by omega) hodd,
      trace_odd_zero q.physical 8 (hcoef q cq) i (by omega) hodd]
  · obtain ⟨k, hk⟩ : ∃ k, i + 1 = 2 * k := ⟨(i + 1) / 2, by omega⟩
    have hk14 : k ∈ Finset.Icc 1 4 := by simp only [Finset.mem_Icc]; omega
    have h := hS k hk14
    simp only [sqSum, powerSum] at h
    rw [← hk] at h
    apply Complex.ext
    · linarith
    · rw [trace_im_zero p.physical 8 (hreal p) i (by omega),
        trace_im_zero q.physical 8 (hreal q) i (by omega)]

/-- `th:peso`, claim 1, determination. -/
theorem th_peso_1_inj_proof (p q : Parameters) (hp : Box p) (hq : Box q)
    (cp : Conservative p) (cq : Conservative q) (hZ : p.Za = q.Za)
    (hS : ∀ k ∈ Finset.Icc 1 4, sqSum p k = sqSum q k) : SameCoord p q := by
  have htr := traces_conservative p q cp cq hS
  have hpre := (Parameters.traces_iff p q (by norm_num : 8 ≤ 13)).mp htr
  have h2 := hpre 2 (by norm_num)
  have h4 := hpre 4 (by norm_num)
  have h6 := hpre 6 (by norm_num)
  have h8 := hpre 8 (by norm_num)
  have hphi : phi (coord p) = phi (coord q) := by
    rw [phi_coord p cp, phi_coord q cq, hZ, h2, h4, h6, h8]
  have hc := phi_injOn ⟨p, hp, cp, rfl⟩ ⟨q, hq, cq, rfl⟩ hphi
  have c0 := congrFun hc 0
  have c1 := congrFun hc 1
  have c2 := congrFun hc 2
  have c3 := congrFun hc 3
  have c4 := congrFun hc 4
  simp only [coord] at c0 c1 c2 c3 c4
  exact ⟨by simpa using c0, by simpa using c1, by simpa using c2, by simpa using c3,
    by simpa using c4⟩

end GHUX.Spectral.Peso
