/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoLip

/-!
# `th:peso` (1), global Lipschitz inverse: assembly (GHU X, T8)

Assembles compactness, injectivity and the rank of the differential (`PesoLip`, `PesoRank`) into the
globally Lipschitz inverse with uniform constant of the conservative case.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral
open GHUX.Spectral.Parameters (phi coord ConsBox Za sqSum Conservative phi_coord coordDist dataDist1)

theorem lipC_ge (B : ℝ) (hB : 1 ≤ B) : 1 ≤ lipC B := by
  unfold lipC
  have h0 : 0 ≤ B := by linarith
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]

theorem sum_Icc_four (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 4, f k = f 1 + f 2 + f 3 + f 4 := by
  have : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [this]
  simp [Finset.sum_insert]
  ring_nf

theorem arith_aux (l z s : ℝ) (hl : 1 ≤ l) (hz : 0 ≤ z) (hs : 0 ≤ s) :
    z ≤ l * (z + s) ∧ l * s ≤ l * (z + s) := by
  have h0 : 0 ≤ l := by linarith
  constructor <;> nlinarith [mul_nonneg h0 hz, mul_nonneg h0 hs, mul_nonneg (sub_nonneg.2 hl) hz]

/-- `th:peso`, claim 1, global Lipschitz inverse. -/
theorem th_peso_1_lip_proof :
    ∃ L : ℝ, 0 < L ∧ ∀ p q : Parameters, Box p → Box q → Conservative p → Conservative q →
      coordDist p q ≤ L * dataDist1 p q := by
  obtain ⟨C1, hC1⟩ := phi_inverse_lipschitz
  obtain ⟨B0, hB0, hb⟩ := phi_bound
  obtain ⟨B, hBB0, hsb⟩ := s_bound B0 hB0
  have hB1 : 1 ≤ B := hB0.trans hBB0
  have hl1 := lipC_ge B hB1
  refine ⟨5 * (|C1| + 1) * lipC B, by positivity, ?_⟩
  intro p q hp hq cp cq
  have hx : coord p ∈ ConsBox := ⟨p, hp, cp, rfl⟩
  have hy : coord q ∈ ConsBox := ⟨q, hq, cq, rfl⟩
  have hdat : ∀ r : Parameters, Box r → Conservative r → ∀ i : Fin 5,
      |(![r.Za, r.data 2, r.data 4, r.data 6, r.data 8] : Fin 5 → ℝ) i| ≤ B0 := by
    intro r hr cr i
    have := hb (coord r) ⟨r, hr, cr, rfl⟩ i
    rwa [phi_coord r cr] at this
  have e1 := hdat p hp cp 1
  have e2 := hdat p hp cp 2
  have e3 := hdat p hp cp 3
  have f1 := hdat q hq cq 1
  have f2 := hdat q hq cq 2
  have f3 := hdat q hq cq 3
  simp only [Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at e1 e2 e3 f1 f2 f3
  obtain ⟨np1, np2, np3, np4⟩ := newton_real p cp
  obtain ⟨nq1, nq2, nq3, nq4⟩ := newton_real q cq
  obtain ⟨sp1, sp2, sp3, sp4⟩ := hsb _ _ _ _ _ _ _ _ np1 np2 np3 np4 e1 e2 e3
    (by simpa using hdat p hp cp 4)
  obtain ⟨sq1, sq2, sq3, sq4⟩ := hsb _ _ _ _ _ _ _ _ nq1 nq2 nq3 nq4 f1 f2 f3
    (by simpa using hdat q hq cq 4)
  obtain ⟨c1, c2, c3, c4⟩ := lip_chain B hB1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ np2 np3 np4 np1
    nq1 nq2 nq3 nq4 (e1.trans hBB0) (e2.trans hBB0) (e3.trans hBB0) sq1 sq2 sq3
  -- distance of data
  have hdd : dataDist1 p q = |p.Za - q.Za| + (|sqSum p 1 - sqSum q 1| + |sqSum p 2 - sqSum q 2|
      + |sqSum p 3 - sqSum q 3| + |sqSum p 4 - sqSum q 4|) := by
    unfold dataDist1
    rw [sum_Icc_four (fun k => |sqSum p k - sqSum q k|)]
  have hD0 := abs_nonneg (p.Za - q.Za)
  have hDs : 0 ≤ |sqSum p 1 - sqSum q 1| + |sqSum p 2 - sqSum q 2|
      + |sqSum p 3 - sqSum q 3| + |sqSum p 4 - sqSum q 4| := by positivity
  have hdd0 : 0 ≤ dataDist1 p q := by rw [hdd]; linarith
  -- norm of phi
  set Ds := |sqSum p 1 - sqSum q 1| + |sqSum p 2 - sqSum q 2| + |sqSum p 3 - sqSum q 3|
    + |sqSum p 4 - sqSum q 4| with hDs_def
  have hl0 : (0:ℝ) ≤ lipC B := by linarith
  have har := arith_aux (lipC B) |p.Za - q.Za| Ds hl1 hD0 hDs
  have hlZ : |p.Za - q.Za| ≤ lipC B * dataDist1 p q := by rw [hdd]; exact har.1
  have hlK : lipC B * Ds ≤ lipC B * dataDist1 p q := by rw [hdd]; exact har.2
  have hv : phi (coord p) - phi (coord q) = ![p.Za - q.Za, p.data 2 - q.data 2,
      p.data 4 - q.data 4, p.data 6 - q.data 6, p.data 8 - q.data 8] := by
    rw [phi_coord p cp, phi_coord q cq]
    ext i
    fin_cases i <;> simp
  have hphi : ‖phi (coord p) - phi (coord q)‖ ≤ lipC B * dataDist1 p q := by
    rw [hv, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · simpa [Real.norm_eq_abs] using hlZ
    · simpa [Real.norm_eq_abs] using c1.trans hlK
    · simpa [Real.norm_eq_abs] using c2.trans hlK
    · simpa [Real.norm_eq_abs] using c3.trans hlK
    · simpa [Real.norm_eq_abs] using c4.trans hlK
  have hcd : coordDist p q ≤ 5 * ‖coord p - coord q‖ := by
    unfold coordDist
    have k0 : |p.f - q.f| ≤ ‖coord p - coord q‖ := by
      simpa [coord] using norm_le_pi_norm (coord p - coord q) 0
    have k1 : |p.t - q.t| ≤ ‖coord p - coord q‖ := by
      simpa [coord] using norm_le_pi_norm (coord p - coord q) 1
    have k2 : |p.q - q.q| ≤ ‖coord p - coord q‖ := by
      simpa [coord] using norm_le_pi_norm (coord p - coord q) 2
    have k3 : |p.r - q.r| ≤ ‖coord p - coord q‖ := by
      simpa [coord] using norm_le_pi_norm (coord p - coord q) 3
    have k4 : |p.m ^ 2 - q.m ^ 2| ≤ ‖coord p - coord q‖ := by
      simpa [coord] using norm_le_pi_norm (coord p - coord q) 4
    linarith
  have hlip := hC1 _ hx _ hy
  have hC1' : C1 * ‖phi (coord p) - phi (coord q)‖ ≤ |C1| * ‖phi (coord p) - phi (coord q)‖ :=
    mul_le_mul_of_nonneg_right (le_abs_self C1) (norm_nonneg _)
  have hC2 : |C1| * ‖phi (coord p) - phi (coord q)‖ ≤ |C1| * (lipC B * dataDist1 p q) :=
    mul_le_mul_of_nonneg_left hphi (abs_nonneg _)
  have hfin : 5 * (|C1| + 1) * lipC B * dataDist1 p q
      = 5 * (|C1| * (lipC B * dataDist1 p q)) + 5 * (lipC B * dataDist1 p q) := by ring
  have hpos : 0 ≤ lipC B * dataDist1 p q := mul_nonneg hl0 hdd0
  have hC5 : 5 * ‖coord p - coord q‖ ≤ 5 * (|C1| * (lipC B * dataDist1 p q)) := by
    linarith
  linarith

end GHUX.Spectral.Peso
