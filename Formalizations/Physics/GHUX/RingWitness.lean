/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Radiative
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Instances.Matrix

/-!
# Radiative signs in the five-site ring

Uses the mixed moments of orders five and six to prove that each site communicates with the
active channel. Deduces the signs and the drop of the correction per unit of insertion on the
axes, at zero external momentum.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section

namespace GHUX.RingWitness

open GHUX.Radiative Set
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonzero matrix moment forces communication at some positive squared
momentum. The proof uses the adjugate near the identity and allows repeated poles. -/
theorem witness_of_power (M : Matrix ι ι ℝ) (R : ℝ → Matrix ι ι ℂ)
    (hR : ∀ s : ℝ, 0 < s → R s * shifted M s = 1) (i j : ι) (k : ℕ)
    (hne : (M ^ k) i j ≠ 0) : ∃ s : ℝ, 0 < s ∧ R s i j ≠ 0 := by
  by_contra! h
  let W := M.map Complex.ofRealHom
  let d : ℝ → ℂ := fun t => -(t : ℂ) * Complex.I
  let X : ℝ → Matrix ι ι ℂ := fun t => 1 + d t • W
  let H := fun t => (X t).adjugate
  have hd {t : ℝ} (ht : 0 < t) : d t ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht.ne')) Complex.I_ne_zero
  have hc : Continuous X := by
    unfold X d
    exact continuous_const.add ((Complex.continuous_ofReal.neg.mul continuous_const).smul
      continuous_const)
  have hz (n : ℕ) (hn : ∀ t : ℝ, 0 < t → (H t * W ^ n) i j = 0) : (W ^ n) i j = 0 := by
    have hc' : Continuous (fun t => (H t * W ^ n) i j) :=
      (hc.matrix_adjugate.matrix_mul continuous_const).matrix_elem i j
    have hsub : Ioi (0 : ℝ) ⊆ {t | (H t * W ^ n) i j = 0} := fun t ht => hn t ht
    have h0 := closure_minimal hsub (isClosed_eq hc' continuous_const)
      (show (0 : ℝ) ∈ closure (Ioi 0) by simp [closure_Ioi])
    change (H 0 * W ^ n) i j = 0 at h0
    simpa [H, X, d] using h0
  have step (n : ℕ) : ∀ t : ℝ, 0 < t → (H t * W ^ n) i j = 0 := by
    induction n with
    | zero =>
      intro t ht
      let s := t⁻¹ ^ 2
      have hs : 0 < s := by unfold s; positivity
      have hX : X t = d t • shifted M s := by
        ext u v : 1
        by_cases he : u = v
        · simp [X, d, shifted, W, s, he, Real.sqrt_sq ht.le]
          have hc₀ := Complex.ofReal_ne_zero.mpr ht.ne'
          field_simp
          linear_combination Complex.I_sq
        · simp [X, d, shifted, W, he]
      have haux : d t • H t = (X t).det • R s := by
        calc
          _ = R s * (X t * H t) := by
            rw [← Matrix.mul_assoc, hX, Matrix.mul_smul, hR s hs, Matrix.smul_mul, Matrix.one_mul]
          _ = _ := by
            unfold H
            rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      have he := congrArg (fun A : Matrix ι ι ℂ => A i j) haux
      rw [Matrix.smul_apply, Matrix.smul_apply, h s hs, smul_zero, smul_eq_mul] at he
      rw [pow_zero, Matrix.mul_one]
      exact (mul_eq_zero.mp he).resolve_left (hd ht)
    | succ n ih =>
      intro t ht
      have haux : H t * W ^ n + d t • (H t * W ^ (n + 1)) = (X t).det • W ^ n := by
        calc
          _ = H t * X t * W ^ n := by
            conv_rhs => arg 1; arg 2; unfold X
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul,
              Matrix.smul_mul, Matrix.mul_assoc, pow_succ']
          _ = _ := by
            unfold H
            rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      have he := congrArg (fun A : Matrix ι ι ℂ => A i j) haux
      rw [Matrix.add_apply, ih t ht, zero_add, Matrix.smul_apply, Matrix.smul_apply, hz n ih,
        smul_zero, smul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_left (hd ht)
  have hn := hz k (step k)
  unfold W at hn
  rw [← Matrix.map_pow, Matrix.map_apply] at hn
  exact hne (Complex.ofReal_eq_zero.mp hn)

/-- A left inverse for a real symmetric matrix shifted by i √s. -/
def inverse (M : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℂ :=
  let W := M.map Complex.ofReal
  ((s : ℂ) • (1 : Matrix ι ι ℂ) + Wᴴ * W)⁻¹ *
    (W - ((Real.sqrt s : ℂ) * Complex.I) • 1)

/-- The positive shift of the Gram matrix guarantees invertibility at each s > 0. -/
theorem inverse_left (M : Matrix ι ι ℝ) (hM : ∀ i j, M j i = M i j)
    (s : ℝ) (hs : 0 < s) : inverse M s * shifted M s = 1 := by
  let W := M.map Complex.ofReal
  let c := (Real.sqrt s : ℂ) * Complex.I
  let G := (s : ℂ) • (1 : Matrix ι ι ℂ) + Wᴴ * W
  have hG : IsUnit G :=
    ((Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hs)).add_posSemidef
      (Matrix.posSemidef_conjTranspose_mul_self W)).isUnit
  have hw : Wᴴ = W := by
    ext i j : 1
    simp [W, hM i j]
  have hc : c * c = -(s : ℂ) := by
    rw [← pow_two]
    unfold c
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hs.le, mul_neg_one]
  have ha : shifted M s = W + c • (1 : Matrix ι ι ℂ) := by
    ext i j : 1
    by_cases h : i = j <;> simp [W, c, shifted, h]
  have he : (W - c • (1 : Matrix ι ι ℂ)) * shifted M s = G := by
    unfold G
    rw [hw, ha, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, hc, neg_smul]
    abel
  change G⁻¹ * (W - c • (1 : Matrix ι ι ℂ)) * shifted M s = 1
  rw [Matrix.mul_assoc, he]
  exact Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det _).mp hG)

/-- Physical parameters. The moment witnesses do not need bounds on c or r. -/
structure RingData where
  f : ℝ
  m : ℝ
  c : ℝ
  q : ℝ
  r : ℝ
  t : ℝ
  f_pos : 0 < f
  m_pos : 0 < m
  q_pos : 0 < q
  t_pos : 0 < t

/-- Left and right sites in the order (ν, S, a₀, ..., a₄), (N, b₀, ..., b₄). -/
abbrev Site := Fin 7 ⊕ Fin 6

open Sum

def active : Site := inl 0
def siteA : Site := inl 4
def siteB : Site := inr 3

variable (p : RingData)

/-- Dimensionful Dirac block, including the sign of the bond crossing the cut. -/
def dirac : Matrix (Fin 7) (Fin 6) ℝ :=
  p.f • !![p.m, 0,   0,    0,    0,    0;
           p.c, p.r, 0,    0,    0,    0;
           p.q, 2,   -p.t, 0,    0,    0;
           0,   0,   2,    -p.t, 0,    0;
           0,   0,   0,    2,    -p.t, 0;
           0,   0,   0,    0,    2,    -p.t;
           0,   p.t, 0,    0,    0,    2]

/-- Full dimensionful mass matrix before the two insertions. -/
def mass : Matrix Site Site ℝ := Matrix.fromBlocks 0 (dirac p) (dirac p).transpose 0

def side : Site → Bool := Sum.elim (fun _ => true) (fun _ => false)

theorem symm (u v : Site) : mass p v u = mass p u v := by
  cases u <;> cases v <;> simp [mass]

theorem colors (u v : Site) (h : side u = side v) : mass p u v = 0 := by
  cases u <;> cases v <;> simp_all [side, mass]

def advance (x : Site → ℝ) : Site → ℝ :=
  let l := fun i : Fin 7 => x (inl i)
  let r := fun j : Fin 6 => x (inr j)
  Sum.elim
    ![p.f * (p.m * r 0),
      p.f * (p.c * r 0 + p.r * r 1),
      p.f * (p.q * r 0 + 2 * r 1 - p.t * r 2),
      p.f * (2 * r 2 - p.t * r 3),
      p.f * (2 * r 3 - p.t * r 4),
      p.f * (2 * r 4 - p.t * r 5),
      p.f * (p.t * r 1 + 2 * r 5)]
    ![p.f * (p.m * l 0 + p.c * l 1 + p.q * l 2),
      p.f * (p.r * l 1 + 2 * l 2 + p.t * l 6),
      p.f * (2 * l 3 - p.t * l 2),
      p.f * (2 * l 4 - p.t * l 3),
      p.f * (2 * l 5 - p.t * l 4),
      p.f * (2 * l 6 - p.t * l 5)]

theorem mass_step (A : Matrix Site Site ℝ) (i : Site) :
    (A * mass p) i = advance p (A i) := by
  funext j
  cases j with
  | inl j =>
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [mass, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      Matrix.transpose_apply, mul_zero, Finset.sum_const_zero, zero_add]
    fin_cases j <;> simp [dirac, Fin.sum_univ_succ, advance] <;> ring
  | inr j =>
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [mass, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero]
    fin_cases j <;> simp [dirac, Fin.sum_univ_succ, advance] <;> ring

theorem row_succ (n : ℕ) :
    (mass p ^ (n + 1)) active = advance p ((mass p ^ n) active) := by
  rw [pow_succ, mass_step]

theorem row_two :
    (mass p ^ 2) active (inl 2) = p.f ^ 2 * p.m * p.q ∧
    (mass p ^ 2) active (inl 3) = 0 ∧
    (mass p ^ 2) active (inl 4) = 0 ∧
    (mass p ^ 2) active (inl 5) = 0 ∧
    (mass p ^ 2) active (inl 6) = 0 := by
  rw [row_succ p 1, pow_one]
  simp [advance, mass, active, dirac]
  ring

theorem row_three :
    (mass p ^ 3) active (inr 2) = -(p.f ^ 3 * p.m * p.q * p.t) ∧
    (mass p ^ 3) active (inr 3) = 0 ∧ (mass p ^ 3) active (inr 4) = 0 ∧
    (mass p ^ 3) active (inr 5) = 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := row_two p
  rw [row_succ p 2]
  simp [advance, h0, h1, h2, h3, h4]
  ring

theorem row_four :
    (mass p ^ 4) active (inl 3) = -(2 * p.f ^ 4 * p.m * p.q * p.t) ∧
    (mass p ^ 4) active (inl 4) = 0 ∧ (mass p ^ 4) active (inl 5) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := row_three p
  rw [row_succ p 3]
  simp [advance, h1, h2, h3, h4]
  ring

/-- The first path to b₂, together with the absent length-five path to b₃. -/
theorem fifth :
    (mass p ^ 5) active siteB = 2 * p.f ^ 5 * p.m * p.q * p.t ^ 2 ∧
    (mass p ^ 5) active (inr 4) = 0 := by
  obtain ⟨h1, h2, h3⟩ := row_four p
  rw [row_succ p 4]
  simp [advance, siteB, h1, h2, h3]
  ring

/-- The sixth moment does not cancel at a₂. -/
theorem sixth : (mass p ^ 6) active siteA = 4 * p.f ^ 6 * p.m * p.q * p.t ^ 2 := by
  obtain ⟨h1, h2⟩ := fifth p
  unfold siteB at h1
  rw [row_succ p 5]
  simp [advance, siteA, h1, h2]
  ring

/-- The selected insertion at a₂ (same side) or b₂ (opposite side). -/
inductive Insertion where
  | A
  | B

def target : Insertion → Site
  | .A => siteA
  | .B => siteB

/-- Both insertion sites communicate with the active coordinate. -/
theorem communicate (j : Insertion) :
    ∃ s : ℝ, 0 < s ∧ inverse (mass p) s active (target j) ≠ 0 := by
  have hf := p.f_pos
  have hm := p.m_pos
  have hq := p.q_pos
  have ht := p.t_pos
  cases j with
  | A =>
    apply witness_of_power (mass p) _ (inverse_left _ (symm p)) active siteA 6
    rw [sixth p]
    positivity
  | B =>
    apply witness_of_power (mass p) _ (inverse_left _ (symm p)) active siteB 5
    rw [(fifth p).1]
    positivity

/-- All input data for the abstract axis law, including a proof of communication. -/
def axis (j : Insertion) : Axis Site where
  M := mass p
  R := inverse (mass p)
  i := active
  j := target j
  side := side
  symm := symm p
  bipartite := colors p
  inverse := inverse_left _ (symm p)
  witness := communicate p j

theorem distinct (j : Insertion) : (axis p j).i ≠ (axis p j).j := by
  change active ≠ target j
  cases j <;> decide

theorem hermitian (j : Insertion) (x : ℝ) :
    (mass p + Matrix.single (target j) (target j) x).IsHermitian := by
  unfold Matrix.IsHermitian
  ext u v
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, star_trivial, symm p u v,
    Matrix.single_apply, and_comm]

def vectors (j : Insertion) (x : ℝ) : Matrix Site Site ℝ :=
  (hermitian p j x).eigenvectorUnitary

theorem orthogonal (j : Insertion) (x : ℝ) :
    vectors p j x * (vectors p j x).transpose = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_mul_star_self (hermitian p j x).eigenvectorUnitary

theorem diagonalize (j : Insertion) (x : ℝ) :
    ((axis p j).M + Matrix.single (axis p j).j (axis p j).j x) * vectors p j x =
      vectors p j x * Matrix.diagonal (hermitian p j x).eigenvalues := by
  ext i k : 1
  rw [Matrix.mul_apply, Matrix.mul_diagonal, mul_comm (vectors p j x i k)]
  have he := congrFun ((hermitian p j x).mulVec_eigenvectorBasis k) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at he
  exact he

/-- The measured spectrum at one insertion, obtained from the spectral theorem
with no assumptions about eigenvalue separation or the existence of a zero pole. -/
def measured (j : Insertion) (x : ℝ) : Spectrum Site :=
  eigenSpectrum (axis p j) x (vectors p j x) (hermitian p j x).eigenvalues (distinct p j)
    (orthogonal p j x) (diagonalize p j x)

/-- Link the concrete orthogonal spectrum to the abstract inverse equations. -/
theorem measured_realizes (j : Insertion) (x : ℝ) :
    realizes (axis p j) (measured p j x) x :=
  realizes_eigen (axis p j) x (vectors p j x) (hermitian p j x).eigenvalues (distinct p j)
    (orthogonal p j x) (diagonalize p j x)

variable {h z v : ℝ}

/-- For all positive insertions the active-block correction is negative at a₂
and positive at b₂, for the full thirteen-dimensional spectrum. -/
theorem ring_sign (hh : 0 < h) (hz : 0 < z) (hv : 0 < v) {x : ℝ} (hx : 0 < x) :
    correction (measured p .A x) h z v < 0 ∧ 0 < correction (measured p .B x) h z v := by
  have ha := axis_sign (measured_realizes p .A x) hx hh hz hv
  have hb := axis_sign (measured_realizes p .B x) hx hh hz hv
  change 1 * correction (measured p .A x) h z v < 0 at ha
  change (-1) * correction (measured p .B x) h z v < 0 at hb
  exact ⟨by simpa using ha, by simpa using hb⟩

/-- Strict decrease per unit insertion at either specified site. -/
theorem ring_drop (hh : 0 < h) (hz : 0 < z) (hv : 0 < v) (j : Insertion) :
    StrictAntiOn (fun x => |correction (measured p j x) h z v| / x) (Ioi 0) := by
  intro x hx y _ hxy
  exact axis_drop (measured_realizes p j x) (measured_realizes p j y) hx hxy hh hz hv

end GHUX.RingWitness
