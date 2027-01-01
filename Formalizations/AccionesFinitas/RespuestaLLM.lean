/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# When an answer admits a certificate

In a vector space over a fixed field we consider a finite family of scalar linear equations and a linear
query. If there is a solution, exactly one answer admits a certificate: a value with a combination of rows,
or two solutions that disagree. The space of unknowns need not be finite-dimensional. The binary case,
transport and an inconsistent example are included. A verdict does not certify the truth of the premises.

## Main results

* `rows_iff`: if a solution exists, giving the rows and their value is the same as certifying a value common
  to all solutions.
* `certificate_or_two_solutions`: there is a unique certifiable answer. There may be several certificates.
* `transport`: the answer is preserved when the solution set and the query are transported by a bijection.
* `binary_split`: over F₂ a disagreement amounts to realising both values.
* `inconsistent`: a contradictory premise certifies opposite values by combining rows.
-/

@[expose] public section

namespace RespuestaLLM

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E] [Fintype I]

/-- Every equation, including the displayed values, is a row. -/
def Solves (L : I → E →ₗ[K] K) (b : I → K) (x : E) : Prop :=
  ∀ i, L i x = b i

def Forced (L : I → E →ₗ[K] K) (b : I → K) (q : E →ₗ[K] K) (d : K) : Prop :=
  ∀ x, Solves L b x → q x = d

/-- An answer must account for both sides of the equations. -/
def Rows (L : I → E →ₗ[K] K) (b : I → K) (q : E →ₗ[K] K) (d : K) : Prop :=
  ∃ c : I → K, (∑ i, c i • L i) = q ∧ (∑ i, c i * b i) = d

def Split (L : I → E →ₗ[K] K) (b : I → K) (q : E →ₗ[K] K) : Prop :=
  ∃ x y, Solves L b x ∧ Solves L b y ∧ q x ≠ q y

/-- Here none is a positive assertion of indeterminacy. Silence is outside the type. -/
def Certified (L : I → E →ₗ[K] K) (b : I → K) (q : E →ₗ[K] K) : Option K → Prop
  | some d => Rows L b q d
  | none => Split L b q

variable {L : I → E →ₗ[K] K} {b : I → K} {q : E →ₗ[K] K} {x₀ : E} {d : K}

theorem evaluate (h : Solves L b x₀) (c : I → K) :
    (∑ i, c i • L i) x₀ = ∑ i, c i * b i := by
  unfold Solves at h
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, h]

theorem sound (h : Rows L b q d) : Forced L b q d := by
  obtain ⟨c, hc, hb⟩ := h
  intro x hx
  rw [← hc, evaluate hx, hb]

omit [Fintype I] in
theorem vanish (h₀ : Solves L b x₀) (h : Forced L b q d) :
    (⨅ i, LinearMap.ker (L i)) ≤ LinearMap.ker q := by
  intro z hz
  have hz' : Solves L b (x₀ + z) := by
    intro i
    have hi : L i z = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hz i)
    rw [map_add, h₀ i, hi, add_zero]
  have e := h _ hz'
  rw [map_add, h _ h₀] at e
  exact LinearMap.mem_ker.mpr (add_left_cancel (e.trans (add_zero d).symm))

theorem complete (h₀ : Solves L b x₀) (h : Forced L b q d) : Rows L b q d := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (mem_span_of_iInf_ker_le_ker (vanish h₀ h))
  refine ⟨c, hc, ?_⟩
  rw [← evaluate h₀, hc, h _ h₀]

theorem rows_iff (h₀ : Solves L b x₀) : Rows L b q d ↔ Forced L b q d :=
  ⟨sound, complete h₀⟩

theorem excludes (h : Split L b q) (e : Rows L b q d) : False := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  exact hxy ((sound e _ hx).trans (sound e _ hy).symm)

theorem split_iff (h₀ : Solves L b x₀) :
    Split L b q ↔ ¬ Rows L b q (q x₀) := by
  refine ⟨fun h e => excludes h e, fun h => ?_⟩
  by_contra hn
  apply h
  apply complete h₀
  intro x hx
  by_contra hne
  exact hn ⟨x, x₀, hx, h₀, hne⟩

theorem certificate_or_two_solutions (q : E →ₗ[K] K) (h₀ : Solves L b x₀) :
    ∃! a, Certified L b q a := by
  by_cases hs : Split L b q
  · refine ⟨none, hs, ?_⟩
    rintro (_ | d) hd
    · rfl
    · exact (excludes hs hd).elim
  · have hc : Rows L b q (q x₀) := by
      by_contra hn
      exact hs ((split_iff h₀).mpr hn)
    refine ⟨some (q x₀), hc, ?_⟩
    rintro (_ | d) hd
    · exact (hs hd).elim
    · exact congrArg some (sound hd _ h₀).symm

variable {F J : Type*} [AddCommGroup F] [Module K F] [Fintype J]
  {L' : J → F →ₗ[K] K} {b' : J → K} {q' : F →ₗ[K] K}

/-- Any two-way transport of solutions preserving the query suffices. -/
theorem transport (h₀ : Solves L b x₀) (e : E ≃ F)
    (hs : ∀ x, Solves L b x ↔ Solves L' b' (e x))
    (hq : ∀ x, q' (e x) = q x) (a : Option K) :
    Certified L b q a ↔ Certified L' b' q' a := by
  have he := (hs x₀).mp h₀
  cases a with
  | none =>
    change Split L b q ↔ Split L' b' q'
    constructor
    · rintro ⟨x, y, hx, hy, hxy⟩
      exact ⟨e x, e y, (hs x).mp hx, (hs y).mp hy, by rw [hq, hq]; exact hxy⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      obtain ⟨x, rfl⟩ := e.surjective u
      obtain ⟨y, rfl⟩ := e.surjective v
      rw [hq, hq] at huv
      exact ⟨x, y, (hs x).mpr hu, (hs y).mpr hv, huv⟩
  | some d =>
    change Rows L b q d ↔ Rows L' b' q' d
    rw [rows_iff h₀, rows_iff he]
    constructor
    · intro h u hu
      obtain ⟨x, rfl⟩ := e.surjective u
      rw [hq, h _ ((hs x).mpr hu)]
    · intro h x hx
      rw [← hq, h _ ((hs x).mp hx)]

abbrev Bit := ZMod 2

/-- Two distinct bits exhaust the binary alphabet. -/
theorem binary_split {V R : Type*} [AddCommGroup V] [Module Bit V]
    {M : R → V →ₗ[Bit] Bit} {a : R → Bit} {f : V →ₗ[Bit] Bit} :
    Split M a f ↔ (∃ x, Solves M a x ∧ f x = 0) ∧ (∃ y, Solves M a y ∧ f y = 1) := by
  constructor
  · rintro ⟨x, y, hx, hy, hne⟩
    have hc : ∀ t : Bit, t = 0 ∨ t = 1 := by decide +kernel
    rcases hc (f x) with h | h <;> rcases hc (f y) with k | k
    · exact (hne (h.trans k.symm)).elim
    · exact ⟨⟨x, hx, h⟩, ⟨y, hy, k⟩⟩
    · exact ⟨⟨y, hy, k⟩, ⟨x, hx, h⟩⟩
    · exact (hne (h.trans k.symm)).elim
  · rintro ⟨⟨x, hx, fx⟩, ⟨y, hy, fy⟩⟩
    exact ⟨x, y, hx, hy, by rw [fx, fy]; exact zero_ne_one⟩

/-- The inconsistent row 0 = 1 produces both row certificates for the zero query. -/
theorem inconsistent :
    let M : Unit → Bit →ₗ[Bit] Bit := fun _ => 0
    let a : Unit → Bit := fun _ => 1
    (¬ ∃ x, Solves M a x) ∧ Rows M a 0 0 ∧ Rows M a 0 1 := by
  dsimp only
  refine ⟨?_, ⟨fun _ => 0, by simp, by simp⟩, ⟨fun _ => 1, by simp, by simp⟩⟩
  rintro ⟨x, hx⟩
  exact zero_ne_one (hx ())

end RespuestaLLM
