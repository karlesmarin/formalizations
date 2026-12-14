/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Secant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.FinCases

/-!
# Unoriented chords and projective directions

One passes from the oriented endpoints of T23 to unordered pairs of the torus. For a direction
without zero coordinates that passes the cubic test there is a unique pair if the Heron product is
positive. Distinct projective directions share no pair.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.ThreeTests
noncomputable section
open scoped ComplexConjugate
open GHUX.Secant

abbrev X := Fin 3 → ℂ

def Torus (x : X) : Prop :=
  Complex.normSq (x 0) = 1 ∧ Complex.normSq (x 1) = 1 ∧ x 2 = x 0*x 1

def cubic (h : X) := P (h 0) (h 1) (h 2)
def heron (h : X) := H (h 0) (h 1) (h 2)
def full (h : X) := ∀ j, h j ≠ 0

def Chord (h : X) (p : Sym2 X) : Prop :=
  ∃ (x y : X) (t : ℝ), Torus x ∧ Torus y ∧ 0 < t ∧ x-y = (2*t) • h ∧ p = s(x,y)

variable {h f x y : X} {p q : Sym2 X} {t : ℝ}

theorem nonzero (hf : full h) : h ≠ 0 := fun hz => hf 0 (congrFun hz 0)

theorem coords (hn : h ≠ 0) : h 0 ≠ 0 ∨ h 1 ≠ 0 ∨ h 2 ≠ 0 := by
  by_contra! hh
  apply hn
  ext j : 1
  fin_cases j <;> simp [hh.1,hh.2.1,hh.2.2]

theorem endpoints_iff (hx : Torus x) (hy : Torus y) :
    Endpoints (h 0) (h 1) (h 2) t (x 0) (x 1) (y 0) (y 1) ↔ x-y = (2*t) • h := by
  simp only [Endpoints,hx.1,hx.2.1,hy.1,hy.2.1,true_and,← hx.2.2,← hy.2.2]
  constructor
  · rintro ⟨ha,hb,hc⟩
    ext j : 1
    fin_cases j <;> simp [Complex.real_smul,ha,hb,hc]
  · intro hd
    have hh (j : Fin 3) : x j-y j = 2*(t:ℂ)*h j := by
      simpa [Complex.real_smul] using congrFun hd j
    exact ⟨hh _,hh _,hh _⟩

theorem chord_test (hn : h ≠ 0) :
    (∃ p, Chord h p) ↔
      (cubic h = 0 ∧ 0 < heron h) ∨ (cubic h = 0 ∧ heron h = 0 ∧ h 0*h 1*h 2 = 0) := by
  rw [cubic,heron,← secant_iff (coords hn)]
  constructor
  · rintro ⟨_,x,y,t,hx,hy,ht,hd,_⟩
    exact ⟨t,ht,_,_,_,_,(endpoints_iff hx hy).mpr hd⟩
  · rintro ⟨t,ht,u,v,w,z,he⟩
    let x : X := ![u,v,u*v]
    let y : X := ![w,z,w*z]
    have hx : Torus x := ⟨he.1,he.2.1,rfl⟩
    have hy : Torus y := ⟨he.2.2.1,he.2.2.2.1,rfl⟩
    exact ⟨s(x,y),x,y,t,hx,hy,ht,(endpoints_iff hx hy).mp he,rfl⟩

theorem chord_full (hf : full h) (hc : cubic h = 0) :
    (∃ p, Chord h p) ↔ 0 < heron h := by
  rw [chord_test (nonzero hf)]
  simp [hc,hf 0,hf 1,hf 2]

private theorem pair_eq {z : X} (hx : Torus x) (hz : Torus z)
    (hu : x 0 = z 0) (hv : x 1 = z 1) : x = z := by
  ext j : 1
  fin_cases j <;> simp [hx.2.2,hz.2.2,hu,hv]

theorem chord_unique (hh : 0 < heron h) (hp : Chord h p) (hq : Chord h q) : p = q := by
  obtain ⟨x,y,t,hx,hy,ht,hd,rfl⟩ := hp
  obtain ⟨z,w,r,hz,hw,hr,he,rfl⟩ := hq
  obtain ⟨_,ha,hb,hc,hd'⟩ := unique_endpoints hh ht hr
    ((endpoints_iff hx hy).mpr hd) ((endpoints_iff hz hw).mpr he)
  rw [pair_eq hx hz ha hb,pair_eq hy hw hc hd']

theorem chord_line (hp : Chord h p) (hq : Chord f p) : ∃ t : ℝ, h = t • f := by
  obtain ⟨x,y,t,hx,hy,ht,hd,rfl⟩ := hp
  obtain ⟨z,w,r,hz,hw,hr,he,hs⟩ := hq
  have hh : (2*t:ℝ) ≠ 0 := by positivity
  rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(2*t)⁻¹*(2*r),by rw [mul_smul,← he,hd,inv_smul_smul₀ hh]⟩
  · exact ⟨-((2*t)⁻¹*(2*r)),by
      rw [neg_smul,mul_smul,← he,← neg_sub x y,hd,smul_neg,neg_neg,inv_smul_smul₀ hh]⟩

theorem chord_of_line (hx : Torus x) (hy : Torus y) (hne : x ≠ y)
    (he : x-y = t • h) : Chord h s(x,y) := by
  rcases lt_trichotomy t 0 with ht|ht|ht
  · refine ⟨y,x,-t/2,hy,hx,by linarith only [ht],?_,Sym2.eq_swap⟩
    rw [← neg_sub,he,show 2*(-t/2) = -t by ring,neg_smul]
  · exact False.elim (hne (sub_eq_zero.mp (by simpa [ht] using he)))
  · exact ⟨x,y,t/2,hx,hy,by positivity,by rw [show 2*(t/2) = t by ring,he],rfl⟩

end
end GHUX.ThreeTests
