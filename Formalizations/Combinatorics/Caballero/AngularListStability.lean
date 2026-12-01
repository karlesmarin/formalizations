/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, Claude (AI assistant)
-/
/-
# encaje: integración de Estab_extra.lean, de Argox, con la clasificación CaballeroPeaks.enLista.
Modelo solicitado gpt-6.2-astra, esfuerzo max. Valores efectivos no expuestos. Superficie: agente Codex.
Tarea: aplicar la prueba entera de estabilidad a la lista utilizada por Paper III.
Alcance: vectores enteros con las cotas indicadas por el teorema estabilidad.
-/
module

public import Formalizations.Combinatorics.Caballero.AngularPeaks

/-!
# AngularListStability
-/

/-!
## References

* C. Marín, Exact angular ambiguity profile for Dyck words of divisors (Part III), Zenodo (2026), doi:10.5281/zenodo.24699411.
* C. Marín, How Many Dyck Words Do the Divisors of an Integer Make? Exact Counts and Quasipolynomial Growth (Part I), Zenodo (2026), doi:10.5281/zenodo.24536372 (concept DOI).
-/

@[expose] public section

namespace CaballeroListStability

open CaballeroPeaks

/-! ## Núcleo combinatorio del Teorema A del III (paso b ↦ b+3): estabilidad de la lista del Lema 9.3 de I
Argox, 30-11-2026. Enunciado entero comprobado antes por barrido (20261130_estabilidad_entera.py; los mutantes con el
desplazamiento equivocado en R₁ o R₂ fallan). Vectores c = (a0,…,a4) monótonos, de semianchuras a2 − a0 ≤ H y a4 − a2 ≤ H, sin recorte
inferior, donde b ≥ 6H + 12 (H entero; con H = ⌈2θ⌉ ≤ 2θ + 1, la cota b ≥ 12θ + 18 del texto implica b ≥ 6H + 12). La región la fija c₀ = a2:
R₀: a2 < ⌊b/6⌋, R₁: < ⌊b/2⌋, R₂: < ⌊5b/6⌋, R₃: el resto; el desplazamiento es t = 0, 1, 2, 3. -/

/-- O₁(s) ≠ O₂(s) para 1 ≤ s ≤ 3b: la condición de la clase O(s) es automática. -/
theorem O1_ne_O2 (b s : Int) (hb : 1 ≤ b) (h0 : 1 ≤ s) (h1 : s ≤ 3 * b) : O1 b s ≠ O2 b s := by
  intro h
  simp only [O1, O2, Prod.mk.injEq] at h
  obtain ⟨h1', h2', h3', -, -⟩ := h
  unfold clip at h1' h2' h3'
  omega

/-- Vectores interiores con c₀ ≥ 1: en la lista ⇔ O₁(s) sin recorte (1 ≤ s ≤ 3b) o G(s) sin recorte con
s ∈ I_b = {b, b+1} ∪ [2b+1, 3b−1]. -/
theorem car_medio (b a0 a1 a2 a3 a4 : Int) (hb : 6 ≤ b) (hlo : -b - 1 < a0)
    (m1 : a0 ≤ a1) (m2 : a1 ≤ a2) (m3 : a2 ≤ a3) (m4 : a3 ≤ a4) (hhi : a4 < b) (h2 : 1 ≤ a2) :
    enLista b (a0, a1, a2, a3, a4) ↔
      (∃ s, 1 ≤ s ∧ s ≤ 3 * b ∧ a0 = (s - 2) / 3 ∧ a1 = (s - 1) / 3 ∧ a2 = s / 3 ∧ a3 = (s + 1) / 3 ∧
        a4 = (s + 2) / 3) ∨
      (∃ s, (s = b ∨ s = b + 1 ∨ (2 * b + 1 ≤ s ∧ s ≤ 3 * b - 1)) ∧ a0 = (s - 4) / 3 ∧ a1 = (s - 2) / 3 ∧
        a2 = s / 3 ∧ a3 = (s + 2) / 3 ∧ a4 = (s + 4) / 3) := by
  constructor
  · intro h
    simp only [enLista, O1, O2, G, Prod.mk.injEq] at h
    rcases h with ⟨m1', m2', h⟩ | ⟨s, hs0, hs1, -, h⟩ | ⟨k, h⟩ | ⟨v, h⟩ | h | ⟨i, e, h⟩ | ⟨i, h⟩ | ⟨x, h⟩
    · omega
    · rcases h with h | h
      · left; exact ⟨s, hs0, hs1, by unfold clip at h; omega⟩
      · unfold clip at h; omega
    · omega
    · omega
    · rcases h with h | h | h | h
      · omega
      · right; exact ⟨b, by omega, by unfold clip at h; omega⟩
      · omega
      · right; exact ⟨b + 1, by omega, by unfold clip at h; omega⟩
    · omega
    · omega
    · obtain ⟨hx0, hx1, h⟩ := h
      rcases h with h | h | ⟨-, h⟩
      · omega
      · right; exact ⟨2 * b + 2 + x, by omega, by unfold clip at h; omega⟩
      · omega
  · rintro (⟨s, hs0, hs1, h⟩ | ⟨s, hs, h⟩)
    · refine Or.inr (Or.inl ⟨s, hs0, hs1, O1_ne_O2 b s (by omega) hs0 hs1, Or.inl ?_⟩)
      simp only [O1, Prod.mk.injEq]; unfold clip; omega
    · rcases hs with hs | hs | hs
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ?_))))))
        simp only [G, Prod.mk.injEq]; unfold clip; omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ?_)))))))
        simp only [G, Prod.mk.injEq]; unfold clip; omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s - 2 * b - 2, by omega, by omega,
          Or.inr (Or.inl ?_)⟩))))))
        simp only [G, Prod.mk.injEq]; unfold clip
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Vectores interiores con c₀ = 0: en la lista ⇔ forma O(0), forma A_k u O₁(1), O₁(2); la descripción no depende
de b. -/
theorem car_fondo (b a0 a1 a3 a4 : Int) (hb : 6 ≤ b) (hlo : -b - 1 < a0)
    (m1 : a0 ≤ a1) (m2 : a1 ≤ 0) (m3 : 0 ≤ a3) (m4 : a3 ≤ a4) (hhi : a4 < b) :
    enLista b (a0, a1, 0, a3, a4) ↔
      (∃ p q : Int, 0 ≤ p ∧ (q = 2 * p ∨ q = 2 * p + 1) ∧ a0 = -q - 1 ∧ a1 = -p - 1 ∧ a3 = p ∧ a4 = q) ∨
      (∃ k : Int, 1 ≤ k ∧ ((a0 = -2 * k - 1 ∧ a1 = -k ∧ a3 = k ∧ a4 = 2 * k) ∨
                           (a0 = -2 * k ∧ a1 = -k ∧ a3 = k ∧ a4 = 2 * k - 1))) ∨
      (a0 = -1 ∧ a1 = 0 ∧ a3 = 0 ∧ a4 = 1) ∨ (a0 = 0 ∧ a1 = 0 ∧ a3 = 1 ∧ a4 = 1) := by
  constructor
  · intro h
    simp only [enLista, O1, O2, G, Prod.mk.injEq] at h
    rcases h with ⟨p, q, hp, hq, h⟩ | ⟨s, hs0, hs1, -, h⟩ | ⟨k, h⟩ | ⟨v, h⟩ | h | ⟨i, e, h⟩ | ⟨i, h⟩ | ⟨x, h⟩
    · left; exact ⟨p, q, hp, hq, by omega⟩
    · rcases h with h | h <;> unfold clip at h <;> omega
    · right; left; exact ⟨k, by omega, by omega⟩
    · omega
    · rcases h with h | h | h | h <;> (try unfold clip at h) <;> omega
    · omega
    · omega
    · obtain ⟨hx0, hx1, h⟩ := h
      rcases h with h | h | ⟨-, h⟩ <;> (try unfold clip at h) <;> omega
  · rintro (⟨p, q, hp, hq, h⟩ | ⟨k, hk, h⟩ | h | h)
    · refine Or.inl ⟨p, q, hp, hq, ?_⟩
      obtain ⟨e0, e1, e3, e4⟩ := h
      rw [Int.min_eq_right (by omega : p ≤ b), Int.min_eq_right (by omega : q ≤ b)]
      simp only [Prod.mk.injEq]
      exact ⟨by omega, by omega, trivial, by omega, by omega⟩
    · refine Or.inr (Or.inr (Or.inl ⟨k, hk, ?_, ?_⟩))
      · rcases h with ⟨-, -, -, e4⟩ | ⟨-, -, -, e4⟩ <;> omega
      · rcases h with ⟨e0, e1, e3, e4⟩ | ⟨e0, e1, e3, e4⟩
        · left; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial, by omega, by omega⟩
        · right; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial, by omega, by omega⟩
    · refine Or.inr (Or.inl ⟨1, by omega, by omega, O1_ne_O2 b 1 (by omega) (by omega) (by omega), Or.inl ?_⟩)
      simp only [O1, Prod.mk.injEq]; unfold clip; omega
    · refine Or.inr (Or.inl ⟨2, by omega, by omega, O1_ne_O2 b 2 (by omega) (by omega) (by omega), Or.inl ?_⟩)
      simp only [O1, Prod.mk.injEq]; unfold clip; omega

/-- R₀ (t = 0). -/
theorem estab_R0 (b H a0 a1 a2 a3 a4 : Int) (hH : 0 ≤ H) (hb : 6 * H + 12 ≤ b)
    (m1 : a0 ≤ a1) (m2 : a1 ≤ a2) (m3 : a2 ≤ a3) (m4 : a3 ≤ a4) (hs1 : a2 - a0 ≤ H) (hs2 : a4 - a2 ≤ H) (hlo : -b - 1 < a0)
    (h0 : 0 ≤ a2) (hr : a2 < b / 6) :
    enLista b (a0, a1, a2, a3, a4) ↔ enLista (b + 3) (a0, a1, a2, a3, a4) := by
  rcases Int.lt_or_le 0 a2 with h2 | h2
  · rw [car_medio b a0 a1 a2 a3 a4 (by omega) hlo m1 m2 m3 m4 (by omega) (by omega),
      car_medio (b + 3) a0 a1 a2 a3 a4 (by omega) (by omega) m1 m2 m3 m4 (by omega) (by omega)]
    constructor
    · rintro (⟨s, h⟩ | ⟨s, hs, h⟩)
      · exact Or.inl ⟨s, by omega⟩
      · omega
    · rintro (⟨s, h⟩ | ⟨s, hs, h⟩)
      · exact Or.inl ⟨s, by omega⟩
      · omega
  · have e : a2 = 0 := by omega
    subst e
    rw [car_fondo b a0 a1 a3 a4 (by omega) hlo m1 m2 m3 m4 (by omega),
      car_fondo (b + 3) a0 a1 a3 a4 (by omega) (by omega) m1 m2 m3 m4 (by omega)]

/-- R₁ (t = 1): O₁(s) ↦ O₁(s+3), G(b), G(b+1) ↦ G(b+3), G(b+4). -/
theorem estab_R1 (b H a0 a1 a2 a3 a4 : Int) (hH : 0 ≤ H) (hb : 6 * H + 12 ≤ b)
    (m1 : a0 ≤ a1) (m2 : a1 ≤ a2) (m3 : a2 ≤ a3) (m4 : a3 ≤ a4) (hs1 : a2 - a0 ≤ H) (hs2 : a4 - a2 ≤ H) (hlo : -b - 1 < a0)
    (hr0 : b / 6 ≤ a2) (hr1 : a2 < b / 2) :
    enLista b (a0, a1, a2, a3, a4) ↔ enLista (b + 3) (a0 + 1, a1 + 1, a2 + 1, a3 + 1, a4 + 1) := by
  rw [car_medio b a0 a1 a2 a3 a4 (by omega) hlo m1 m2 m3 m4 (by omega) (by omega),
    car_medio (b + 3) (a0 + 1) (a1 + 1) (a2 + 1) (a3 + 1) (a4 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)]
  constructor
  · rintro (⟨s, h⟩ | ⟨s, hs, h⟩)
    · exact Or.inl ⟨s + 3, by omega⟩
    · exact Or.inr ⟨s + 3, by omega, by omega⟩
  · rintro (⟨s, h⟩ | ⟨s, hs, h⟩)
    · exact Or.inl ⟨s - 3, by omega⟩
    · exact Or.inr ⟨s - 3, by omega, by omega⟩

/-- R₂ (t = 2): O₁(s) ↦ O₁(s+6), G(s) ↦ G(s+6); el extremo 2b+1 pasa a 2(b+3)+1. -/
theorem estab_R2 (b H a0 a1 a2 a3 a4 : Int) (hH : 0 ≤ H) (hb : 6 * H + 12 ≤ b)
    (m1 : a0 ≤ a1) (m2 : a1 ≤ a2) (m3 : a2 ≤ a3) (m4 : a3 ≤ a4) (hs1 : a2 - a0 ≤ H) (hs2 : a4 - a2 ≤ H) (hlo : -b - 1 < a0)
    (hr0 : b / 2 ≤ a2) (hr1 : a2 < 5 * b / 6) :
    enLista b (a0, a1, a2, a3, a4) ↔ enLista (b + 3) (a0 + 2, a1 + 2, a2 + 2, a3 + 2, a4 + 2) := by
  rw [car_medio b a0 a1 a2 a3 a4 (by omega) hlo m1 m2 m3 m4 (by omega) (by omega),
    car_medio (b + 3) (a0 + 2) (a1 + 2) (a2 + 2) (a3 + 2) (a4 + 2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)]
  constructor
  · rintro (⟨s, h⟩ | ⟨s, hs, h⟩)
    · exact Or.inl ⟨s + 6, by omega⟩
    · exact Or.inr ⟨s + 6, by omega, by omega⟩
  · rintro (⟨s, h⟩ | ⟨s, hs, h⟩)
    · exact Or.inl ⟨s - 6, by omega⟩
    · exact Or.inr ⟨s - 6, by omega, by omega⟩

set_option maxHeartbeats 2000000 in
/-- R₃ (t = 3), familia por familia: O₁, G, O₂: s ↦ s+9; D, E: mismo índice; F: x ↦ x+3 (los dos lados y la clase
triple x = b−4 ↦ (b+3)−4). Los índices nuevos de b+3 (D, E con i grande, F con x' ≤ 1) tienen semianchura > H o
c₀ < 5b/6 y no aparecen; O(0), A_k, B, C tienen c₀ = 0, una coordenada negativa o c₀ ≈ b/3. -/
theorem estab_R3 (b H a0 a1 a2 a3 a4 : Int) (hH : 0 ≤ H) (hb : 6 * H + 12 ≤ b)
    (m1 : a0 ≤ a1) (m2 : a1 ≤ a2) (m3 : a2 ≤ a3) (m4 : a3 ≤ a4) (hs1 : a2 - a0 ≤ H) (hs2 : a4 - a2 ≤ H)
    (hhi : a4 ≤ b) (hr : 5 * b / 6 ≤ a2) :
    enLista b (a0, a1, a2, a3, a4) ↔ enLista (b + 3) (a0 + 3, a1 + 3, a2 + 3, a3 + 3, a4 + 3) := by
  constructor
  · intro h
    simp only [enLista, O1, O2, G, Prod.mk.injEq] at h
    rcases h with ⟨p, q, -, -, h⟩ | ⟨s, hs0, hs1', -, h⟩ | ⟨k, h⟩ | ⟨v, h⟩ | h | ⟨i, e, h⟩ | ⟨i, h⟩ | ⟨x, h⟩
    · omega
    · rcases h with h | h
      · refine Or.inr (Or.inl ⟨s + 9, by omega, by omega, O1_ne_O2 (b + 3) (s + 9) (by omega) (by omega) (by omega),
          Or.inl ?_⟩)
        simp only [O1, Prod.mk.injEq]; unfold clip at h ⊢
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · refine Or.inr (Or.inl ⟨s + 9, by omega, by omega, O1_ne_O2 (b + 3) (s + 9) (by omega) (by omega) (by omega),
          Or.inr ?_⟩)
        simp only [O2, Prod.mk.injEq]; unfold clip at h ⊢
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · omega
    · omega
    · rcases h with h | h | h | h <;> (try unfold clip at h) <;> omega
    · obtain ⟨hi0, hi1, he0, he1, h⟩ := h
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, e, hi0, by omega, he0, he1, ?_⟩)))))
      rcases h with h | h
      · left; simp only [Prod.mk.injEq]; omega
      · right; simp only [Prod.mk.injEq]; omega
    · obtain ⟨hi0, hi1, h⟩ := h
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi0, by omega, ?_⟩))))))
      rcases h with h | h
      · left; simp only [Prod.mk.injEq]; omega
      · right; simp only [Prod.mk.injEq]; omega
    · obtain ⟨hx0, hx1, h⟩ := h
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x + 3, by omega, by omega, ?_⟩))))))
      rcases h with h | h | ⟨hx, h⟩
      · left; simp only [Prod.mk.injEq]; omega
      · right; left; simp only [G, Prod.mk.injEq]; unfold clip at h ⊢
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · right; right; exact ⟨by omega, by simp only [Prod.mk.injEq]; omega⟩
  · intro h
    simp only [enLista, O1, O2, G, Prod.mk.injEq] at h
    rcases h with ⟨p, q, -, -, h⟩ | ⟨s, hs0, hs1', -, h⟩ | ⟨k, h⟩ | ⟨v, h⟩ | h | ⟨i, e, h⟩ | ⟨i, h⟩ | ⟨x, h⟩
    · omega
    · rcases h with h | h
      · unfold clip at h
        refine Or.inr (Or.inl ⟨s - 9, by omega, by omega, O1_ne_O2 b (s - 9) (by omega) (by omega) (by omega),
          Or.inl ?_⟩)
        simp only [O1, Prod.mk.injEq]; unfold clip
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · unfold clip at h
        refine Or.inr (Or.inl ⟨s - 9, by omega, by omega, O1_ne_O2 b (s - 9) (by omega) (by omega) (by omega),
          Or.inr ?_⟩)
        simp only [O2, Prod.mk.injEq]; unfold clip
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · omega
    · omega
    · rcases h with h | h | h | h <;> (try unfold clip at h) <;> omega
    · obtain ⟨hi0, hi1, he0, he1, h⟩ := h
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, e, hi0, ?_, he0, he1, ?_⟩)))))
      · rcases h with h | h <;> omega
      · rcases h with h | h
        · left; simp only [Prod.mk.injEq]; omega
        · right; simp only [Prod.mk.injEq]; omega
    · obtain ⟨hi0, hi1, h⟩ := h
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi0, ?_, ?_⟩))))))
      · rcases h with h | h <;> omega
      · rcases h with h | h
        · left; simp only [Prod.mk.injEq]; omega
        · right; simp only [Prod.mk.injEq]; omega
    · obtain ⟨hx0, hx1, h⟩ := h
      rcases h with h | h | ⟨hx, h⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x - 3, by omega, by omega, ?_⟩))))))
        left; simp only [Prod.mk.injEq]; omega
      · unfold clip at h
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x - 3, by omega, by omega, ?_⟩))))))
        right; left; simp only [G, Prod.mk.injEq]; unfold clip
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x - 3, by omega, by omega, ?_⟩))))))
        right; right; exact ⟨by omega, by simp only [Prod.mk.injEq]; omega⟩

/-- Desplazamiento según la región de c₀: 0, 1, 2, 3 en R₀, R₁, R₂, R₃. -/
def tReg (b a2 : Int) : Int :=
  if a2 < b / 6 then 0 else if a2 < b / 2 then 1 else if a2 < 5 * b / 6 then 2 else 3

/-- Coordinatewise addition of the region shift. -/
def translated (t a0 a1 a2 a3 a4 : Int) : Palabra :=
  (a0 + t, a1 + t, a2 + t, a3 + t, a4 + t)

/-- **Núcleo combinatorio del Teorema A del III.** Para todo vector monótono sin recorte inferior, con c₂ ≤ b,
c₀ ≥ 0 y semianchuras ≤ H, y todo b ≥ 6H + 12: c está en la lista del Lema 9.3 de I para b ⇔ c + t está en la lista
para b + 3, con t = tReg b c₀. -/
theorem estabilidad (b H a0 a1 a2 a3 a4 : Int) (hH : 0 ≤ H) (hb : 6 * H + 12 ≤ b)
    (m1 : a0 ≤ a1) (m2 : a1 ≤ a2) (m3 : a2 ≤ a3) (m4 : a3 ≤ a4) (hs1 : a2 - a0 ≤ H) (hs2 : a4 - a2 ≤ H)
    (hlo : -b - 1 < a0) (hhi : a4 ≤ b) (h0 : 0 ≤ a2) :
    enLista b (a0, a1, a2, a3, a4) ↔
      enLista (b + 3) (translated (tReg b a2) a0 a1 a2 a3 a4) := by
  simp only [translated, tReg]
  split
  · simp only [Int.add_zero]
    exact estab_R0 b H a0 a1 a2 a3 a4 hH hb m1 m2 m3 m4 hs1 hs2 hlo h0 (by omega)
  · split
    · exact estab_R1 b H a0 a1 a2 a3 a4 hH hb m1 m2 m3 m4 hs1 hs2 hlo (by omega) (by omega)
    · split
      · exact estab_R2 b H a0 a1 a2 a3 a4 hH hb m1 m2 m3 m4 hs1 hs2 hlo (by omega) (by omega)
      · exact estab_R3 b H a0 a1 a2 a3 a4 hH hb m1 m2 m3 m4 hs1 hs2 hhi (by omega)


end CaballeroListStability
