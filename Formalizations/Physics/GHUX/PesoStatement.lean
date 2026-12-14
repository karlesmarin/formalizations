/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDefs
public import Formalizations.Physics.GHUX.PesoLem
public import Formalizations.Physics.GHUX.PesoThm1
public import Formalizations.Physics.GHUX.PesoLip2
public import Formalizations.Physics.GHUX.PesoLip4
public import Formalizations.Physics.GHUX.PesoThm2Closed
public import Formalizations.Physics.GHUX.PesoMin1

/-!
# Statements of `lem:peso` and `th:peso` (GHU X, T8)

Statements faithful to the text of the paper, over `Parameters` and `Box`, with the proofs in the
modules `GHUX.Peso*` (`th_peso_1_min` is left as an unproved `Prop`, `Th1MinStatement`, and as the conditional `th_peso_1_min_of_dominio`). The definitions are in `GHUX.PesoDefs`.

* `lem_peso`: `paper/cotasactivas.tex`, lines 10-14.
* `th_peso_*`: `paper/peso.tex`, lines 9-22.

Conventions (formalization decisions, they do not change the statement):

* "Conservative case" is `a = 0 ∧ b = 0` (both insertions zero).
* The datum `Z_a = f²(c²+q²)` with `c = 1/4` (`paper/modelo.tex`, mass matrix).
* "Signed power sums" of the thirteen masses: `tr (M^k)` of the physical matrix, real part.
  The sums of the `c_i²` are `tr(M^(2k))/2` (the masses come in pairs `±c_i` and a zero).
* "Globally Lipschitz inverse with uniform constant": there is `L` with
  `‖coordinates‖₁ ≤ L ‖data‖₁` for every pair of the box (fixed ℓ¹ norms, equivalent to any other).
* The coordinate map of the lemma `phi` is the polynomial in `(f,t,q,r,m²)` of the even data
  `data 2, 4, 6, 8` with `a = b = 0`; `phi_coord` links it with `Parameters.data`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters

noncomputable section

/-- `lem:peso` (`paper/cotasactivas.tex`, lines 10-14): in the conservative case, the map
`(Z_a, first 4 non-monic coefficients of F_0)` is injective on the whole box and its
differential has rank five at every point, in coordinates `(f,t,q,r,m²)`. -/
theorem lem_peso :
    Set.InjOn phi ConsBox ∧
      ∀ x ∈ ConsBox,
        Module.finrank ℝ
          (LinearMap.range ((fderiv ℝ phi x : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)) :
            (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))) = 5 :=
  GHUX.Spectral.Peso.lem_peso_proof

/-- `th:peso`, claim 1, determination (`paper/peso.tex`, lines 13-15): without insertions,
`Z_a` and the first four power sums of the `c_i²` determine `(f,t,q,r,m²)`. -/
theorem th_peso_1_inj (p q : Parameters) (hp : Box p) (hq : Box q)
    (cp : Conservative p) (cq : Conservative q) (hZ : p.Za = q.Za)
    (hS : ∀ k ∈ Finset.Icc 1 4, sqSum p k = sqSum q k) : SameCoord p q :=
  GHUX.Spectral.Peso.th_peso_1_inj_proof p q hp hq cp cq hZ hS

/-- `th:peso`, claim 1, global Lipschitz inverse with uniform constant
(`paper/peso.tex`, lines 19-20). -/
theorem th_peso_1_lip :
    ∃ L : ℝ, 0 < L ∧ ∀ p q : Parameters, Box p → Box q → Conservative p → Conservative q →
      coordDist p q ≤ L * dataDist1 p q :=
  GHUX.Spectral.Peso.th_peso_1_lip_proof

/-- `th:peso`, claim 2, determination (`paper/peso.tex`, lines 15-18): with insertions,
even if both are zero, `Z_a` and the first nine signed power sums
determine `(f,t,q,r,m²,α,β)`. -/
theorem th_peso_2_inj (p q : Parameters) (hp : Box p) (hq : Box q) (hZ : p.Za = q.Za)
    (hS : ∀ k ∈ Finset.Icc 1 9, powerSum p k = powerSum q k) : SameCoordIns p q :=
  GHUX.Spectral.Peso.th_peso_2_inj_proof p q hp hq hZ hS

/-- `th:peso`, claim 2, global Lipschitz inverse with uniform constant
(`paper/peso.tex`, lines 19-20). -/
theorem th_peso_2_lip :
    ∃ L : ℝ, 0 < L ∧ ∀ p q : Parameters, Box p → Box q →
      coordDistIns p q ≤ L * dataDist2 p q :=
  GHUX.Spectral.Peso.th_peso_2_lip_proof

/-- `th:peso`, minimality of the first prefix (`paper/peso.tex`, lines 20-21): with `m > 0`,
`Z_a` and the first three sums of the `c_i²` do not suffice. Complete statement, WITHOUT proof
here (the proof is the TauCeti bridge `GHUX.Dominio.exists_ne_eq_of_five_four`). -/
def Th1MinStatement : Prop :=
  ∃ p q : Parameters, Box p ∧ Box q ∧ Conservative p ∧ Conservative q ∧ 0 < p.m ∧ 0 < q.m ∧
    p.Za = q.Za ∧ (∀ k ∈ Finset.Icc 1 3, sqSum p k = sqSum q k) ∧ ¬ SameCoord p q

/-- `th:peso`, minimality of the first prefix, conditional on the literal premise of the domain
bridge (`GHUX.Dominio.exists_ne_eq_of_five_four`): proves `Th1MinStatement`. -/
theorem th_peso_1_min_of_dominio
    (h : ∀ U : Set (Fin 5 → ℝ), IsOpen U → U.Nonempty → ∀ g : (Fin 5 → ℝ) → (Fin 4 → ℝ),
      ContinuousOn g U → ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ g x = g y) :
    Th1MinStatement :=
  GHUX.Spectral.Peso.th_peso_1_min_of_dominio h

/-- `th:peso`, minimality of the second prefix (`paper/peso.tex`, lines 20-21): with `m > 0`,
`Z_a` and the first eight signed sums do not suffice (exchange `α = 10⁻⁶`, `β = 2·10⁻⁶`
at fixed geometry, `paper/cotasactivas.tex`, lines 177-180). -/
theorem th_peso_2_min :
    ∃ p q : Parameters, Box p ∧ Box q ∧ 0 < p.m ∧ 0 < q.m ∧ p.Za = q.Za ∧
      (∀ k ∈ Finset.Icc 1 8, powerSum p k = powerSum q k) ∧ ¬ SameCoordIns p q := by
  let x : ℝ → ℝ → Parameters := fun a b => ⟨1000, 1, 3/10, 2/5, 1/100, a, b⟩
  have hbox : ∀ a b : ℝ, 0 ≤ a → a ≤ 1/5000 → 0 ≤ b → b ≤ 1/100000 → Box (x a b) := by
    intro a b h1 h2 h3 h4
    constructor <;> simp only [x, Set.mem_Icc] <;> norm_num <;> constructor <;> linarith
  have hbox' : ∀ a b : ℝ, 0 ≤ a → a ≤ 1/100000 → 0 ≤ b → b ≤ 1/100000 → Box (x a b) :=
    fun a b h1 h2 h3 h4 => hbox a b h1 (h2.trans (by norm_num)) h3 h4
  have htr : Traces (x (1/10^6) (2/10^6)).physical (x (2/10^6) (1/10^6)).physical 8 := by
    apply (traces_iff _ _ (by decide : 8 ≤ 13)).mpr
    apply (shifted_iff (p := x (1/10^6) (2/10^6)) (q := x (2/10^6) (1/10^6))
      (by decide : 8 ≤ 13) rfl (by norm_num [x]) rfl).mpr
    intro i hi
    interval_cases i <;> norm_num [center, D, F, I, N, P, Q, R, s, v, A, h, x]
  refine ⟨x (1/10^6) (2/10^6), x (2/10^6) (1/10^6),
    hbox' _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hbox _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by norm_num [x], by norm_num [x], by simp [Za, x], ?_, ?_⟩
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have := htr (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk'.1] at this
    simp only [powerSum, this]
  · intro h
    have := h.2.1
    norm_num [x] at this

end

end Parameters
end GHUX.Spectral
