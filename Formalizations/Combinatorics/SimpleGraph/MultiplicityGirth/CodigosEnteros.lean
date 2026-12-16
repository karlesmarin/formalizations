/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Init

/-!
# Estabilización del exceso y comparación con Griesmer

Para longitudes enteras L(d), una cota lineal inferior y un incremento eventual de paso p
implican igualdad eventual. La prueba usa una suma móvil de p términos. Se formalizan el salto
exacto de la suma de techos de Griesmer y el incremento de la diferencia para todo múltiplo
común de los dos pasos. Las hipótesis sobre L se separan de los argumentos de grafos y de
programación lineal que las producen. No se presupone que p sea el período mínimo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Huellas 546b85ba, 900bab34, 55ffaa4f, 443dcc33, ae7a1bc2 y parte de 1a49e0c2.

## Main results

* `eventual_step`: Del incremento unilateral a una identidad eventual.
* `griesmer_step`: Incremento exacto para la cota binaria.
* `difference_step`: Recurrencia afín para la diferencia con cualquier paso común.
-/

@[expose] public section

namespace Multiplicidad.CodigosEnteros

/-- Suma de una ventana de anchura k a partir de n. -/
def window (f : Nat → Nat) (n : Nat) : Nat → Nat
 | 0 => 0
 | k + 1 => window f n k + f (n+k)

theorem shift_window (f : Nat → Nat) (n p : Nat) :
    window f (n+1) p + f n = window f n p + f (n+p) := by
  induction p with
  | zero => simp [window]
  | succ p ih =>
    simp only [window, Nat.add_succ, Nat.succ_add] at *
    omega

/-- El mínimo en una cola se alcanza. La búsqueda no requiere una cota efectiva del índice. -/
theorem tail_min (f : Nat → Nat) (D : Nat) :
    ∃ n, D ≤ n ∧ ∀ t, D ≤ t → f n ≤ f t := by
  suffices ∀ v, ∀ k, D ≤ k → f k = v →
      ∃ n, D ≤ n ∧ ∀ t, D ≤ t → f n ≤ f t from this (f D) D (Nat.le_refl D) rfl
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro k hk he
    by_cases h : ∃ t, D ≤ t ∧ f t < v
    · obtain ⟨t, hD, ht⟩ := h
      exact ih (f t) ht t hD rfl
    · refine ⟨k, hk, ?_⟩
      intro t ht
      exact Nat.le_of_not_gt (fun hl => h ⟨t, ht, he ▸ hl⟩)

theorem stabilize (f : Nat → Nat) (D p : Nat)
    (step : ∀ n, D ≤ n → f (n+p) ≤ f n) :
    ∃ N, D ≤ N ∧ ∀ n, N ≤ n → f (n+p) = f n := by
  obtain ⟨N, hN, mn⟩ := tail_min (fun n => window f n p) D
  change ∀ t, D ≤ t → window f N p ≤ window f t p at mn
  refine ⟨N, hN, ?_⟩
  have const : ∀ l, window f (N+l) p = window f N p := by
    intro l
    induction l with
    | zero => rfl
    | succ l ih =>
      have h := step (N+l) (by omega)
      have lo := mn (N+l+1) (by omega)
      have e := shift_window f (N+l) p
      rw [← Nat.add_assoc] at *
      omega
  intro n hn
  have h₀ := const (n-N)
  have h₁ := const (n+1-N)
  rw [Nat.add_sub_of_le hn] at h₀
  rw [Nat.add_sub_of_le (show N ≤ n+1 by omega)] at h₁
  have e := shift_window f n p
  omega

/-- Si el denominador p es positivo, el exceso escalado no pierde información por resta natural. -/
theorem eventual_step (L : Nat → Nat) (p s D : Nat) (hp : 0 < p)
    (lower : ∀ d, D ≤ d → s*d ≤ p*L d)
    (upper : ∀ d, D ≤ d → L (d+p) ≤ L d+s) :
    ∃ N, D ≤ N ∧ ∀ d, N ≤ d → L (d+p) = L d+s := by
  let f := fun d => p*L d - s*d
  have h : ∀ d, D ≤ d → f (d+p) ≤ f d := by
    intro d hd
    have hu := Nat.mul_le_mul_left p (upper d hd)
    simp only [f, Nat.mul_add, Nat.mul_comm s p] at hu ⊢
    omega
  obtain ⟨N, hN, done⟩ := stabilize f D p h
  refine ⟨N, hN, ?_⟩
  intro d hd
  have h₀ := lower d (by omega)
  have h₁ := lower (d+p) (by omega)
  have h₂ := done d hd
  apply Nat.eq_of_mul_eq_mul_left hp
  simp only [f, Nat.mul_add, Nat.mul_comm s p] at h₁ h₂ ⊢
  omega

theorem multiples_exact (L : Nat → Nat) (p s j : Nat) (hp : 0 < p)
    (lo : s*(p*j) ≤ p*L (p*j)) (hi : L (p*j) ≤ s*j) :
    L (p*j) = s*j := by
  rw [Nat.mul_left_comm s p] at lo
  exact Nat.le_antisymm hi (Nat.le_of_mul_le_mul_left lo hp)

/-- Una brecha de coste positiva excluye este núcleo para distancias mayores que B/δ. -/
theorem finite_gap {d δ B gap : Nat} (hδ : 0 < δ)
    (lo : d*δ ≤ gap) (hi : gap ≤ B) : d ≤ B/δ :=
  (Nat.le_div_iff_mul_le hδ).2 (Nat.le_trans lo hi)

/-- La expresión representa el techo de d/q cuando q es positivo. -/
def ceiling (d q : Nat) := (d+q-1)/q

theorem ceiling_jump (d q : Nat) (hq : 0 < q) :
    ceiling (d+q) q = ceiling d q + 1 := by
  unfold ceiling
  rw [show d+q+q-1 = d+q-1+q by omega, Nat.add_div_right _ hq]

def griesmer : Nat → Nat → Nat
  | 0, _ => 0
  | b+1, d => griesmer b d + ceiling d (2^b)

theorem griesmer_step (b d : Nat) :
    griesmer (b+1) (d+2^b) + 1 = griesmer (b+1) d + 2^(b+1) := by
  induction b generalizing d with
  | zero =>
    simp only [griesmer, Nat.pow_zero, ceiling, Nat.div_one]
    omega
  | succ b ih =>
    have h₀ := ih d
    have h₁ := ih (d+2^b)
    change griesmer (b+1) (d+2^(b+1)) + ceiling (d+2^(b+1)) (2^(b+1)) + 1 =
      griesmer (b+1) d + ceiling d (2^(b+1)) + 2^(b+1+1)
    rw [ceiling_jump _ _ (Nat.pow_pos (by decide))]
    rw [show d+2^(b+1) = d+2^b+2^b by rw [Nat.pow_succ]; omega]
    rw [Nat.pow_succ 2 (b+1)]
    omega

theorem repeat_step (f : Nat → Nat) (N p h : Nat)
    (hs : ∀ n, N ≤ n → f (n+p) = f n+h) (t d : Nat) (hd : N ≤ d) :
    f (d+t*p) = f d+t*h := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hs _ (by omega), ih, Nat.succ_mul]
    omega

/-- La igualdad cruzada no supone que la diferencia se pueda restar en Nat. -/
theorem difference_step (L : Nat → Nat) (b p s D : Nat) (hp : 0 < p)
    (lower : ∀ d, D ≤ d → s*d ≤ p*L d)
    (upper : ∀ d, D ≤ d → L (d+p) ≤ L d+s) :
    ∃ N, D ≤ N ∧ ∀ d i j, N ≤ d → i*p = j*2^b →
      L (d+i*p) + griesmer (b+1) d + j*(2^(b+1)-1) =
        L d + griesmer (b+1) (d+i*p) + i*s := by
  obtain ⟨N, hN, hL⟩ := eventual_step L p s D hp lower upper
  refine ⟨N, hN, ?_⟩
  intro d i j hd he
  have hG : ∀ n, 0 ≤ n →
      griesmer (b+1) (n+2^b) = griesmer (b+1) n + (2^(b+1)-1) := by
    intro n _
    have := griesmer_step b n
    have he' : 0 < 2^(b+1) := Nat.pow_pos (by decide)
    omega
  rw [repeat_step L N p s hL i d hd, he,
      repeat_step (griesmer (b+1)) 0 (2^b) _ hG j d (Nat.zero_le _)]
  omega

end Multiplicidad.CodigosEnteros
