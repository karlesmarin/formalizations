/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.CondicionHolder
public import Formalizations.Physics.GHUX.CondicionHolderMass
public import Formalizations.Physics.GHUX.CondicionLower
public import Formalizations.Physics.GHUX.CondicionUpperAlg
public import Formalizations.Physics.GHUX.UpperProof

/-!
# Statement of `th:condicion` (GHU X, T7): cubic conditioning near the symmetry

Statement faithful to the paper (`sec:condicion`, theorem `th:condicion`): on the part of the box
with `s = α + β ≥ ε > 0` the best global Lipschitz constant of the inverse of the ordered masses
to the vector `(f, t, q, r, m², α, β)` is `Θ(ε⁻³)`; the uniform Hölder exponent at the boundary
`m = 0` is `1/2` and is optimal.

Formalization decisions (the text says «units and a norm on each space are fixed»):

* Units: those of `Parameters`/`Box` (box `eq:caja`): `f` and the masses in GeV, the rest
  dimensionless. The text measures `f` in TeV only in the lower bound; changing the unit
  multiplies one coordinate and the masses by constants and does not change the order `Θ(ε⁻³)`.
* Norms: max norm (`‖·‖` of `Fin n → ℝ`) on the coordinate space
  `coords p = (f, t, q, r, m², α, β) ∈ ℝ⁷` and on the mass space `massVec p ∈ ℝ¹³` (ordered
  masses `Parameters.masses`, from `SpectralMasses`).
* The coordinate of the vector is `m²`, not `m`; `m` is recovered with `√`.
* «Θ(ε⁻³)» is stated with the two bounds (`condicion_upper`, `condicion_lower`) and
  `condicion_theta` is deduced for the best constant `bestConst ε` (supremum of quotients).
* «Best Lipschitz constant of the inverse»: only pairs with distinct masses are considered (with
  equal masses and `s > 0` exact reconstruction already gives equal parameters; this is covered
  by `condicion_upper`, which does not exclude those pairs).

The definitions of `coords` and `massVec` are in `CondicionMasses`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion
open GHUX.Spectral
noncomputable section

/-- Upper bound of `Θ(ε⁻³)`: there exists `C` such that, for all `ε ∈ (0, ε₀]` and every pair of
the box with `s ≥ ε`, `‖x − y‖ ≤ C ε⁻³ ‖masses(x) − masses(y)‖`. -/
theorem condicion_upper :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ p q : Parameters, Box p → Box q → ε ≤ p.s → ε ≤ q.s →
        ‖coords p - coords q‖ ≤ C * (ε⁻¹) ^ 3 * ‖massVec p - massVec q‖ := by
  exact condicion_upper_proof

/-- Lower bound of `Θ(ε⁻³)`: there exist `c > 0` and, for each small `ε`, a pair in the box with
`s = ε`, distinct masses and quotient `‖x − y‖ / ‖masses(x) − masses(y)‖ ≥ c ε⁻³`. -/
theorem condicion_lower :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ p q : Parameters, Box p ∧ Box q ∧ p.s = ε ∧ q.s = ε ∧
        0 < ‖massVec p - massVec q‖ ∧
        c * (ε⁻¹) ^ 3 ≤ ‖coords p - coords q‖ / ‖massVec p - massVec q‖ := by
  exact condicion_lower_proof

/-- Best Lipschitz constant of the inverse on the part of the box with `s ≥ ε`: supremum of the
quotients `‖x − y‖ / ‖masses(x) − masses(y)‖` (pairs with distinct masses). -/
def bestConst (ε : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ p q : Parameters, Box p ∧ Box q ∧ ε ≤ p.s ∧ ε ≤ q.s ∧
    0 < ‖massVec p - massVec q‖ ∧ x = ‖coords p - coords q‖ / ‖massVec p - massVec q‖}

/-- `th:condicion`, first sentence: the best Lipschitz constant is `Θ(ε⁻³)`: there exist
`0 < c ≤ C` and `ε₀ > 0` with `c ε⁻³ ≤ bestConst ε ≤ C ε⁻³` on `(0, ε₀]`. -/
theorem condicion_theta :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c * (ε⁻¹) ^ 3 ≤ bestConst ε ∧ bestConst ε ≤ C * (ε⁻¹) ^ 3 := by
  obtain ⟨e1, he1, C, hC, hup⟩ := condicion_upper
  obtain ⟨e2, he2, c, hc, hlo⟩ := condicion_lower
  refine ⟨min e1 e2, lt_min he1 he2, c, C, hc, hC, fun ε hε hεe => ?_⟩
  have hε1 : ε ≤ e1 := hεe.trans (min_le_left _ _)
  have hε2 : ε ≤ e2 := hεe.trans (min_le_right _ _)
  have hpos : (0:ℝ) < (ε⁻¹) ^ 3 := by positivity
  constructor
  · obtain ⟨p, q, hp, hq, hps, hqs, hd, hcq⟩ := hlo ε hε hε2
    refine hcq.trans (le_csSup ?_ ⟨p, q, hp, hq, hps.ge, hqs.ge, hd, rfl⟩)
    refine ⟨C * (ε⁻¹) ^ 3, ?_⟩
    rintro x ⟨p', q', hp', hq', hp's, hq's, hd', rfl⟩
    rw [div_le_iff₀ hd']
    exact hup ε hε hε1 p' q' hp' hq' hp's hq's
  · obtain ⟨p, q, hp, hq, hps, hqs, hd, hcq⟩ := hlo ε hε hε2
    refine csSup_le ⟨_, p, q, hp, hq, hps.ge, hqs.ge, hd, rfl⟩ ?_
    rintro x ⟨p', q', hp', hq', hp's, hq's, hd', rfl⟩
    rw [div_le_iff₀ hd']
    exact hup ε hε hε1 p' q' hp' hq' hp's hq's

/-- Hölder 1/2 in `m`, bound: for pairs of the box with `s ≥ ε`,
`|m_x − m_y| ≤ √(C ε⁻³ ‖masses(x) − masses(y)‖)`. It is deduced from `condicion_upper` and from
`|√u − √v| ≤ √|u − v|`. -/
theorem holder_upper :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ p q : Parameters, Box p → Box q → ε ≤ p.s → ε ≤ q.s →
        |p.m - q.m| ≤ √(C * (ε⁻¹) ^ 3 * ‖massVec p - massVec q‖) := by
  obtain ⟨e, he, C, hC, hup⟩ := condicion_upper
  refine ⟨e, he, C, hC, fun ε hε hεe p q hp hq hps hqs => ?_⟩
  refine (abs_sub_le_sqrt_abs_sub_sq hp.m.1 hq.m.1).trans (Real.sqrt_le_sqrt ?_)
  refine le_trans ?_ (hup ε hε hεe p q hp hq hps hqs)
  have h4 := norm_le_pi_norm (coords p - coords q) 4
  simpa [coords] using h4

/-- Optimality of the exponent: no `θ > 1/2` works. There is no `K` with
`m ≤ K ‖masses(p₀ with m) − masses(p₀)‖^θ` for all `m ∈ (0, 1/25]`. It is deduced from
`holder_mass_quadratic`. -/
theorem holder_optimal (p₀ : Parameters) (hp : Box p₀) (hm : p₀.m = 0)
    (θ : ℝ) (hθ : 1 / 2 < θ) :
    ¬ ∃ K : ℝ, ∀ m : ℝ, m ∈ Set.Ioc (0:ℝ) (1/25) →
      m ≤ K * ‖massVec { p₀ with m := m } - massVec p₀‖ ^ θ := by
  rintro ⟨K, hK⟩
  obtain ⟨C, hC⟩ := holder_mass_quadratic p₀ hp hm
  set C' := max C 0 with hC'
  set K' := max K 0 with hK'
  set M := K' * C' ^ θ with hM
  have hθ0 : 0 < 2 * θ - 1 := by linarith
  have hT : Filter.Tendsto (fun m : ℝ => M * m ^ (2 * θ - 1)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℝ => m ^ (2 * θ - 1)) (nhds 0) (nhds ((0:ℝ) ^ (2 * θ - 1))) :=
      (Real.continuousAt_rpow_const 0 (2 * θ - 1) (Or.inr hθ0.le)).tendsto
    rw [Real.zero_rpow hθ0.ne'] at h1
    have h2 := (h1.const_mul M).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using h2
  have hev1 : ∀ᶠ m : ℝ in nhdsWithin 0 (Set.Ioi 0), M * m ^ (2 * θ - 1) < 1 :=
    hT.eventually (gt_mem_nhds one_pos)
  have hev2 : ∀ᶠ m : ℝ in nhdsWithin 0 (Set.Ioi 0), m ∈ Set.Ioo (0:ℝ) (1/25) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨m, h1, h2⟩ := (hev1.and hev2).exists
  obtain ⟨hm0, hm1⟩ := h2
  have hmI : m ∈ Set.Ioc (0:ℝ) (1/25) := ⟨hm0, hm1.le⟩
  have hmI' : m ∈ Set.Icc (0:ℝ) (1/25) := ⟨hm0.le, hm1.le⟩
  have hq := hC m hmI'
  have hk := hK m hmI
  have hn : 0 ≤ ‖massVec { p₀ with m := m } - massVec p₀‖ := norm_nonneg _
  have hq' : ‖massVec { p₀ with m := m } - massVec p₀‖ ≤ C' * m ^ 2 :=
    hq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg m))
  have h3 : ‖massVec { p₀ with m := m } - massVec p₀‖ ^ θ ≤ (C' * m ^ 2) ^ θ :=
    Real.rpow_le_rpow hn hq' (by linarith)
  have hC0 : 0 ≤ C' := le_max_right _ _
  have h4 : (C' * m ^ 2) ^ θ = C' ^ θ * m ^ (2 * θ) := by
    have h : (m ^ 2) ^ θ = m ^ (2 * θ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
    rw [Real.mul_rpow hC0 (sq_nonneg m), h]
  have h5 : m ^ (2 * θ) = m * m ^ (2 * θ - 1) := by
    rw [← Real.rpow_one_add' hm0.le (by linarith)]
    ring_nf
  have hK0 : 0 ≤ K' := le_max_right _ _
  have h6 : m ≤ M * (m * m ^ (2 * θ - 1)) := by
    calc m ≤ K * ‖massVec { p₀ with m := m } - massVec p₀‖ ^ θ := hk
      _ ≤ K' * ‖massVec { p₀ with m := m } - massVec p₀‖ ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn _)
      _ ≤ K' * (C' * m ^ 2) ^ θ := mul_le_mul_of_nonneg_left h3 hK0
      _ = M * (m * m ^ (2 * θ - 1)) := by rw [h4, h5, hM]; ring
  have h7 : m * 1 ≤ m * (M * m ^ (2 * θ - 1)) := by nlinarith
  have := le_of_mul_le_mul_left h7 hm0
  linarith

end

end GHUX.Condicion
