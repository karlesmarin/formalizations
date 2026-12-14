/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.MuestrasFinal
public import Formalizations.Physics.GHUX.MuestrasModel
public import Formalizations.Physics.GHUX.MuestrasMoments

/-!
# `Bridge mmin` from premises on the matrix (GHU X, T12)

With `exists_G` (H1, closed) and `iteratedDeriv_Gfun_zero` (moment identity), the structure
`Bridge` of `MuestrasFinal` reduces to three premises formulated on the physical matrix:

* `ActivaInverse mmin`: `eq:soloactiva` of `th:activa` with the moments `M_1..M_8` (premise H3,
  T10);
* `DerivBound mmin`: the uniform bound of the derivatives `∂ₓ^j (Gfun p - Gfun q)` on `[0,r₀]`,
  `j = 1..8`, by `ρ · paramDist p q` (premise H2);
* `SevenPair mmin`: two geometries of the subbox with `M_1..M_7` equal (H4, `app:ocho`).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

open Set GHUX.Spectral
open scoped ContDiff

noncomputable section

/-- H3 (= `th:activa`, `eq:soloactiva`): `‖Δγ‖ + ‖Δ(hh^T)‖_F ≤ C ‖(M_1..M_8) - (M_1..M_8)'‖`. -/
def ActivaInverse (mmin : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ SubBox mmin, ∀ q ∈ SubBox mmin,
    paramDist p q ≤ C * ∑ k : Fin 8, |moment p (k.val + 1) - moment q (k.val + 1)|

/-- H2: derivatives of `G(x) = K(1/x)/x` for `x ∈ [0, r₀]` are `O(d)` uniformly. -/
def DerivBound (mmin : ℝ) : Prop :=
  ∃ ρ r₀ : ℝ, 0 ≤ ρ ∧ 0 < r₀ ∧ ∀ p ∈ SubBox mmin, ∀ q ∈ SubBox mmin, ∀ j : Fin 8,
    ∀ t ∈ Icc (0 : ℝ) r₀,
      |iteratedDeriv (j.val + 1) (fun x => Gfun p x - Gfun q x) t| ≤ ρ * paramDist p q

/-- H4: the two branches of appendix `app:ocho` (`M_1..M_7` equal, distinct geometries). -/
def SevenPair (mmin : ℝ) : Prop :=
  ∃ p ∈ SubBox mmin, ∃ q ∈ SubBox mmin, 0 < paramDist p q ∧
    ∀ k < 7, moment p (k + 1) = moment q (k + 1)

theorem paramDist_nonneg (p q : Parameters) : 0 ≤ paramDist p q := by
  unfold paramDist
  positivity

theorem bridge_of_premises {mmin : ℝ} (hA : ActivaInverse mmin) (hD : DerivBound mmin)
    (hP : SevenPair mmin) : Nonempty (Bridge mmin) := by
  obtain ⟨G, hG, hGe, hlink⟩ := exists_G
  obtain ⟨C, hC, hAC⟩ := hA
  obtain ⟨ρ, r₀, hρ, hr, hDB⟩ := hD
  have hdiff : ∀ p q : Parameters, ∀ j : ℕ, j < 8 → iteratedDeriv j (fun x => G p x - G q x) 0 =
      (-1) ^ j * (j.factorial : ℝ) * (moment p (j + 1) - moment q (j + 1)) := by
    intro p q j hj
    have hle : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj.le
    have hcp : ContDiffAt ℝ j (G p) 0 := (hG p).contDiffAt.of_le hle
    have hcq : ContDiffAt ℝ j (G q) 0 := (hG q).contDiffAt.of_le hle
    rw [iteratedDeriv_fun_sub hcp hcq, (hGe p 0 le_rfl).iteratedDeriv_eq j,
      (hGe q 0 le_rfl).iteratedDeriv_eq j, iteratedDeriv_Gfun_zero, iteratedDeriv_Gfun_zero]
    ring
  refine ⟨{ G := G, C := C, ρ := ρ, r₀ := r₀, analytic := ?_, pair := ?_ }⟩
  · refine ⟨hC, hρ, hr, fun p q => paramDist_nonneg _ _, fun p => hG p.1, ?_, ?_, ?_⟩
    · intro p s hs
      exact hlink p.1 s (lt_of_lt_of_le (one_div_pos.mpr hr) hs)
    · intro p q j t ht
      have hev : (fun x => G p.1 x - G q.1 x) =ᶠ[nhds t] fun x => Gfun p.1 x - Gfun q.1 x := by
        filter_upwards [hGe p.1 t ht.1, hGe q.1 t ht.1] with x h1 h2
        simp [h1, h2]
      rw [hev.iteratedDeriv_eq]
      exact hDB p.1 p.2 q.1 q.2 j t ht
    · intro p q
      refine (hAC p.1 p.2 q.1 q.2).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) hC)
      apply Finset.sum_congr rfl
      intro j _
      rw [hdiff p.1 q.1 j.val j.isLt]
      have hf : (0 : ℝ) < (j.val.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      rw [mul_div_assoc, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hf]
      rw [abs_div, abs_of_pos hf]
      field_simp
  · obtain ⟨p, hp, q, hq, hd, hm⟩ := hP
    refine ⟨⟨p, hp⟩, ⟨q, hq⟩, hd, fun k hk => ?_⟩
    rw [hdiff p q k (by omega), hm k hk]
    simp

/-- `th:muestras` (all clauses) from the premises on the physical matrix:
`ActivaInverse` (H3), `DerivBound` (H2), `SevenPair` (H4) and the non-injectivity with seven
readings (H5). -/
theorem th_muestras_of_matrix_premises {mmin : ℝ} (hA : ActivaInverse mmin) (hD : DerivBound mmin)
    (hP : SevenPair mmin)
    (seven : ∃ S₁ : ℝ, ∀ D : Design 7 S₁, ¬ Set.InjOn (readingsW D.win) (SubBox mmin)) :
    ThMuestras mmin :=
  muestras_of_bridge (bridge_of_premises hA hD hP).some seven

end

end GHUX.Muestras
