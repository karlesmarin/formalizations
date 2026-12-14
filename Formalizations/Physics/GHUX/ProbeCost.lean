/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeVaries

/-!
# Uniform control of normalized observables

The bound of the value and the bound of its variation are separated. The cost does not have to
satisfy a triangle inequality. In particular it may already include the division by the square of
the smaller of the two active couplings.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
variable {T : Type}

variable {c : Cost T} {a b : T → ℝ}

def flat (T : Type) : Cost T := ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ _ => rfl⟩

theorem flatKnown (h : Small a) : Known (flat T) a := by
  refine ⟨h,?_⟩
  obtain ⟨K,hK,e⟩ := h
  refine ⟨K+K,add_nonneg hK hK, fun p q => ?_⟩
  change |a p - a q| ≤ (K+K)*1
  rw [mul_one]
  exact (abs_sub _ _).trans (add_le_add (e _) (e _))

namespace Known

theorem replace (h : Known c a) (e : ∀ p, a p = b p) : Known c b :=
  funext e ▸ h

theorem const (c : Cost T) (x : ℝ) : Known c (fun _ => x) :=
  ⟨⟨|x|,abs_nonneg _,fun _ => le_rfl⟩,⟨0,le_rfl,fun _ _ => by simp [diff]⟩⟩

theorem neg (u : Known c a) : Known c (fun p => -a p) := by
  refine ⟨?_,u.change.mono ?_⟩
  · obtain ⟨K,hK,h⟩ := u.bound
    exact ⟨K,hK,fun p => by simpa using h p⟩
  · intro p q
    simp only [diff, neg_sub_neg]
    exact (abs_sub_comm ..).le

theorem add (u : Known c a) (v : Known c b) : Known c (fun p => a p + b p) := by
  obtain ⟨K,hK,h⟩ := u.bound
  obtain ⟨L,hL,g⟩ := v.bound
  refine ⟨⟨K+L,add_nonneg hK hL,fun p => (abs_add_le ..).trans (add_le_add (h p) (g p))⟩,
    (u.change.add v.change).mono ?_⟩
  intro p q
  simp only [diff]
  rw [show a p + b p - (a q + b q) = a p - a q + (b p - b q) by ring]
  exact abs_add_le ..

theorem sub (u : Known c a) (v : Known c b) : Known c (fun p => a p - b p) :=
  u.add v.neg

theorem mul (u : Known c a) (v : Known c b) : Known c (fun p => a p * b p) := by
  obtain ⟨K,hK,h⟩ := u.bound
  obtain ⟨L,hL,g⟩ := v.bound
  refine ⟨⟨K*L,mul_nonneg hK hL,fun p => by
    rw [abs_mul]; exact mul_le_mul (h p) (g p) (abs_nonneg _) hK⟩,
    ((v.change.scale K hK).add (u.change.scale L hL)).mono ?_⟩
  intro p q
  simp only [diff]
  rw [show a p * b p - a q * b q = a p * (b p - b q) + b q * (a p - a q) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (h p) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (g q) (abs_nonneg _))

theorem pow (u : Known c a) (n : ℕ) : Known c (fun p => a p ^ n) := by
  induction n with
  | zero => simpa using const c 1
  | succ n ih => exact (ih.mul u).replace (fun _ => (pow_succ ..).symm)

theorem inv (u : Known c a) {r : ℝ} (hr : 0 < r) (ha : ∀ p, r ≤ a p) :
    Known c (fun p => (a p)⁻¹) := by
  have pos := fun p => hr.trans_le (ha p)
  refine ⟨⟨r⁻¹,by positivity,fun p => ?_⟩,
    (u.change.scale ((r*r)⁻¹) (by positivity)).mono ?_⟩
  · rw [abs_of_pos (inv_pos.mpr (pos p))]
    exact inv_anti₀ hr (ha p)
  · intro p q
    simp only [diff]
    rw [show (a p)⁻¹ - (a q)⁻¹ = (a q - a p)/(a p * a q) by
      have hp := (pos p).ne'; have hq := (pos q).ne'; field_simp]
    rw [abs_div, abs_of_pos (mul_pos (pos _) (pos _)), abs_sub_comm, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hr hr)
      (mul_le_mul (ha _) (ha _) hr.le (pos _).le)

theorem div (u : Known c a) (v : Known c b) {r : ℝ} (hr : 0 < r) (hb : ∀ p, r ≤ b p) :
    Known c (fun p => a p / b p) := (u.mul (v.inv hr hb)).replace fun _ => (div_eq_mul_inv ..).symm

theorem root (u : Known c (fun p => a p ^ 2)) {r : ℝ}
    (hr : 0 < r) (ha : ∀ p, r ≤ a p) (hu : Small a) : Known c a := by
  refine ⟨hu,(u.change.scale (r⁻¹) (by positivity)).mono ?_⟩
  intro p q
  simp only [diff]
  rw [← div_eq_inv_mul, le_div_iff₀ hr, sq_sub_sq, abs_mul]
  have lo : r ≤ |a p + a q| := by linarith [ha p, ha q, le_abs_self (a p + a q)]
  rw [mul_comm |a p + a q|]
  exact mul_le_mul_of_nonneg_left lo (abs_nonneg _)

end Known
end
end GHUX.Probe
