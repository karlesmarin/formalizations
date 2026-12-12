module
public import Formalizations.Dynamics.Ducci.DucciPrimeDensity
public import Formalizations.Dynamics.Ducci.DucciRadical
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# Natural densities of disjoint layers with a vanishing tail bound


## Results and constructions

* `DucciIIIDensity.union`
* `DucciIIIDensity.mono`
* `DucciIIIDensity.layers`
* `DucciIIIDensity.size_iff`
-/

@[expose] public section
noncomputable section
namespace DucciIIIDensity
open Filter DucciPrimeDensity
open scoped Topology Classical

theorem union {P Q : ℕ → Prop} {d e : ℝ} (h : Has P d) (g : Has Q e)
    (hd : ∀ p, P p → ¬ Q p) : Has (fun p => P p ∨ Q p) (d+e) := by
  have hh := (h.compl.diff g (fun p hq hp => hd p hp hq)).compl
  rw [show 1-(1-d-e) = d+e by ring] at hh
  exact hh.congr 0 (by intros; tauto)

theorem mono {P Q : ℕ → Prop} (h : ∀ p, Nat.Prime p → P p → Q p) (X : ℕ) :
    freq P X ≤ freq Q X := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  unfold count
  exact Nat.count_mono_left (fun p _ hp => ⟨hp.1, h p hp.1 hp.2⟩)

/-- B k contains the tail starting at k. The limits are taken successively. -/
theorem layers (P : ℕ → Prop) (B : ℕ → ℕ → Prop) {d b : ℕ → ℝ} {s : ℝ}
    (hsub : ∀ k p, B (k+1) p → B k p)
    (hd : ∀ k, Has (fun p => P p ∧ B k p ∧ ¬ B (k+1) p) (d k))
    (hb : ∀ k, Has (B k) (b k)) (ht : Tendsto b atTop (𝓝 0)) (hs : HasSum d s) :
    Has (fun p => P p ∧ B 0 p) s := by
  let A (k p : ℕ) := P p ∧ B 0 p ∧ ¬ B k p
  have sub (k p) (h : B k p) : B 0 p := by
    induction k with
    | zero => exact h
    | succ k ih => exact ih (hsub k p h)
  let S k := ∑ i ∈ Finset.range k, d i
  have low (k) : Has (A k) (S k) := by
    induction k with
    | zero =>
      simp only [S, Finset.range_zero, Finset.sum_empty]
      exact DucciPrimeDensity.none.congr 0 (by simp [A])
    | succ k ih =>
      have hh := union ih (hd k) (fun _ ha he => ha.2.2 he.2.1)
      rw [show S (k+1) = S k + d k from Finset.sum_range_succ _ _]
      refine hh.congr 0 fun p _ _ => ?_
      unfold A
      have := sub k p
      have := hsub k p
      tauto
  have high (k) : Has (fun p => A k p ∨ B k p) (S k + b k) :=
    union (low k) (hb k) (fun _ ha => ha.2.2)
  have hl : Tendsto S atTop (𝓝 s) := hs.tendsto_sum_nat
  have hu : Tendsto (fun k => S k + b k) atTop (𝓝 s) := by simpa using hl.add ht
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨k,hk⟩ := (hl.eventually_const_lt ha).exists
    filter_upwards [Tendsto.eventually_const_lt hk (low k)] with X hX
    exact hX.trans_le (mono (fun _ _ h => ⟨h.1,h.2.1⟩) X)
  · intro a ha
    obtain ⟨k,hk⟩ := (hu.eventually_lt_const ha).exists
    filter_upwards [Tendsto.eventually_lt_const hk (high k)] with X hX
    refine lt_of_le_of_lt (mono ?_ X) hX
    intro p _ h
    by_cases h' : B k p
    · exact Or.inr h'
    · exact Or.inl ⟨h.1,h.2,h'⟩

/-- Fibras consideradas entre los primos racionales, con las excepciones del artículo. -/
def sizeAt (n b p : ℕ) := ∃ _ : NeZero p, ¬ p ∣ 2*n ∧ (DucciRadical.B p n).ncard = b

theorem size_iff {p n b : ℕ} [Fact p.Prime] (hn : 0 < n) (hp : 2*n < p) :
    sizeAt n b p ↔ (DucciRadical.B p n).ncard = b := by
  have h : ¬ p ∣ 2*n := by
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < 2*n) hd
    omega
  exact ⟨fun ⟨_,_,hb⟩ => hb, fun hb => ⟨inferInstance,h,hb⟩⟩

end DucciIIIDensity
