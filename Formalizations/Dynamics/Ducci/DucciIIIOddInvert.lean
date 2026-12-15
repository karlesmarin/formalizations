/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Ducci III: reading the defects from the digits

For a multiset of defects `c`, let `N(k) = k + Σ_j (k - c_j)` with truncated subtraction. The
increments of `N` give the number of defects below `k`, and `N` on positive `k` determines `c`. A
real number has at most one base-`q` expansion that does not end in the digit `q - 1`. Together with
a no-carry identity for finitely many injective streams of positions and an explicit parity
hypothesis, the defect multiset is recovered from the digits.

## Main results

* `V451.ducci3_invert_step`: the increment of `N` counts the defects below `k`
* `V451.ducci3_invert`: `N` on positive `k` determines the multiset of defects
* `V451.ducci3_digits_unique`: uniqueness of base-`q` digits not ending in `q - 1`
* `V451.ducci3_aux_defects_from_digits`: defects recovered from the even-digit positions of the expansion

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; `cor:odd-invert`.
-/

@[expose] public section

open scoped Classical

noncomputable section
namespace V451

def Nf (c : Multiset ℕ) (k : ℕ) : ℕ := k + (c.map fun cj => k - cj).sum

theorem ducci3_aux_Nf_increment (c : Multiset ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nf c k = Nf c (k - 1) + 1 + (c.filter (· < k)).card := by
  induction c using Multiset.induction_on with
  | empty =>
      simp [Nf]
      omega
  | @cons a c ih =>
      by_cases ha : a < k
      · simp [Nf, ha] at ih ⊢
        omega
      · simp [Nf, ha] at ih ⊢
        omega

theorem ducci3_invert_step (c : Multiset ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nf c k - Nf c (k - 1) - 1 = (c.filter (· < k)).card := by
  have h := ducci3_aux_Nf_increment c hk
  omega

theorem ducci3_aux_filter_increment (c : Multiset ℕ) (v : ℕ) :
    (c.filter (· < v + 1)).card = (c.filter (· < v)).card + c.count v := by
  induction c using Multiset.induction_on with
  | empty => simp
  | @cons a c ih =>
      by_cases hav : a < v
      · have hav' : a < v + 1 := by omega
        have hne : v ≠ a := by omega
        rw [Multiset.filter_cons_of_pos (p := fun x : ℕ => x < v + 1) c hav',
          Multiset.filter_cons_of_pos (p := fun x : ℕ => x < v) c hav]
        simp only [Multiset.card_cons, Multiset.count_cons_of_ne hne]
        omega
      · by_cases heq : a = v
        · subst a
          rw [Multiset.filter_cons_of_pos (p := fun x : ℕ => x < v + 1) c
              (Nat.lt_succ_self v),
            Multiset.filter_cons_of_neg (p := fun x : ℕ => x < v) c (lt_irrefl v)]
          simp only [Multiset.card_cons, Multiset.count_cons_self]
          omega
        · have hav' : ¬ a < v + 1 := by omega
          have hne : v ≠ a := by omega
          rw [Multiset.filter_cons_of_neg (p := fun x : ℕ => x < v + 1) c hav',
            Multiset.filter_cons_of_neg (p := fun x : ℕ => x < v) c hav,
            Multiset.count_cons_of_ne hne]
          exact ih

theorem ducci3_invert {c c' : Multiset ℕ}
    (h : ∀ k, 1 ≤ k → Nf c k = Nf c' k) : c = c' := by
  have hN : ∀ k, Nf c k = Nf c' k := by
    intro k
    cases k with
    | zero => simp [Nf]
    | succ k => exact h _ (by omega)
  have hF : ∀ k, (c.filter (· < k)).card = (c'.filter (· < k)).card := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
        have hc := ducci3_invert_step c (k := k + 1) (by omega)
        have hc' := ducci3_invert_step c' (k := k + 1) (by omega)
        have h₁ := hN (k + 1)
        have h₀ := hN k
        simp only [Nat.add_sub_cancel] at hc hc'
        omega
  apply Multiset.ext.mpr
  intro v
  have hc := ducci3_aux_filter_increment c v
  have hc' := ducci3_aux_filter_increment c' v
  have h₁ := hF (v + 1)
  have h₀ := hF v
  omega

theorem ducci3_aux_Nf_strictMono (c : Multiset ℕ) : StrictMono (Nf c) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := ducci3_aux_Nf_increment c (k := k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  omega

theorem ducci3_aux_invert_positions {c c' : Multiset ℕ}
    (h : Set.range (fun k => Nf c (k + 1)) =
      Set.range (fun k => Nf c' (k + 1))) : c = c' := by
  have hs (s : Multiset ℕ) : StrictMono (fun k => Nf s (k + 1)) := by
    intro a b hab
    exact ducci3_aux_Nf_strictMono s (by omega)
  have heq := ((hs c).range_inj_of_wellFoundedLT (hs c')).mp h
  apply ducci3_invert
  intro k hk
  have hk' := congrFun heq (k - 1)
  simpa only [Nat.sub_add_cancel hk] using hk'

theorem ducci3_aux_ofDigits_lt_one {q : ℕ} (hq : 2 ≤ q)
    (a : ℕ → Fin q) (ha : ∃ t, (a t : ℕ) + 1 < q) :
    Real.ofDigits a < 1 := by
  obtain ⟨t, ht⟩ := ha
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let b : ℕ → Fin q := fun _ => ⟨q - 1, by omega⟩
  have hb : Real.ofDigits b = 1 := by
    simpa only [b] using
      (Real.ofDigits_const_last_eq_one' (b := q) (by omega))
  rw [← hb]
  unfold Real.ofDigits
  refine Summable.tsum_lt_tsum (i := t) ?_ ?_
    Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm
  · intro i
    dsimp only [Real.ofDigitsTerm, b]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show (a i : ℕ) ≤ q - 1 by have := (a i).isLt; omega)
  · dsimp only [Real.ofDigitsTerm, b]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    exact_mod_cast (show (a t : ℕ) < q - 1 by omega)

theorem ducci3_aux_ofDigits_lt {q : ℕ} (hq : 2 ≤ q) (a b : ℕ → Fin q)
    (hf : ∀ T, ∃ t, T ≤ t ∧ (a t : ℕ) + 1 < q)
    {n : ℕ} (hp : ∀ i, i < n → a i = b i)
    (hn : (a n : ℕ) < (b n : ℕ)) :
    Real.ofDigits a < Real.ofDigits b := by
  let u : ℝ := ((q : ℝ) ^ (n + 1))⁻¹
  let P : ℝ := ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hu : 0 < u := by dsimp [u]; positivity
  have hprefix :
      (∑ i ∈ Finset.range n, Real.ofDigitsTerm a i) =
        ∑ i ∈ Finset.range n, Real.ofDigitsTerm b i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Real.ofDigitsTerm, hp i (Finset.mem_range.mp hi)]
  have ha : Real.ofDigits a =
      P + ((a n : ℕ) : ℝ) * u +
        u * Real.ofDigits (fun i => a (i + (n + 1))) := by
    have ha' := Real.ofDigits_eq_sum_add_ofDigits a (n + 1)
    rw [Finset.sum_range_succ] at ha'
    simpa only [Real.ofDigitsTerm, P, u] using ha'
  have hb : Real.ofDigits b =
      P + ((b n : ℕ) : ℝ) * u +
        u * Real.ofDigits (fun i => b (i + (n + 1))) := by
    have hb' := Real.ofDigits_eq_sum_add_ofDigits b (n + 1)
    rw [Finset.sum_range_succ, ← hprefix] at hb'
    simpa only [Real.ofDigitsTerm, P, u] using hb'
  have htail : Real.ofDigits (fun i => a (i + (n + 1))) < 1 := by
    apply ducci3_aux_ofDigits_lt_one hq
    obtain ⟨t, hnt, ht⟩ := hf (n + 1)
    refine ⟨t - (n + 1), ?_⟩
    simpa only [Nat.sub_add_cancel hnt] using ht
  have hnR : ((a n : ℕ) : ℝ) + 1 ≤ ((b n : ℕ) : ℝ) := by
    exact_mod_cast (show (a n : ℕ) + 1 ≤ (b n : ℕ) by omega)
  calc
    Real.ofDigits a =
        P + u * (((a n : ℕ) : ℝ) +
          Real.ofDigits (fun i => a (i + (n + 1)))) := by rw [ha]; ring
    _ < P + u * (((a n : ℕ) : ℝ) + 1) :=
      add_lt_add_right (mul_lt_mul_of_pos_left (add_lt_add_right htail _) hu) _
    _ ≤ P + u * ((b n : ℕ) : ℝ) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hnR hu.le) _
    _ ≤ P + u * (((b n : ℕ) : ℝ) +
          Real.ofDigits (fun i => b (i + (n + 1)))) := by
      have hnonneg := mul_nonneg hu.le
        (Real.ofDigits_nonneg (fun i => b (i + (n + 1))))
      nlinarith
    _ = Real.ofDigits b := by rw [hb]; ring

theorem ducci3_digits_unique {q : ℕ} (hq : 2 ≤ q) {d d' : ℕ → ℕ}
    (hd : ∀ t, d t < q) (hd' : ∀ t, d' t < q)
    (hf : ∀ T, ∃ t, T ≤ t ∧ d t + 1 < q)
    (hf' : ∀ T, ∃ t, T ≤ t ∧ d' t + 1 < q)
    (h : ∑' t, (d t : ℝ) / (q : ℝ) ^ (t + 1) =
      ∑' t, (d' t : ℝ) / (q : ℝ) ^ (t + 1)) :
    d = d' := by
  let a : ℕ → Fin q := fun t => ⟨d t, hd t⟩
  let b : ℕ → Fin q := fun t => ⟨d' t, hd' t⟩
  have hab : Real.ofDigits a = Real.ofDigits b := by
    simpa only [Real.ofDigits, Real.ofDigitsTerm, a, b, div_eq_mul_inv] using h
  have heq : ∀ n, a n = b n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hv := ducci3_aux_ofDigits_lt hq a b
            (by simpa only [a] using hf) ih hlt
          exact (ne_of_lt hv) hab
        · have hv := ducci3_aux_ofDigits_lt hq b a
            (by simpa only [b] using hf') (fun i hi => (ih i hi).symm) hgt
          exact (ne_of_lt hv) hab.symm
  funext t
  exact congrArg Fin.val (heq t)

theorem ducci3_aux_no_carry {q : ℕ} {ι : Type*} [Fintype ι]
    (N : ι → ℕ → ℕ) (hN : ∀ i, Function.Injective (N i)) (w : ι → ℕ)
    (hw : ∀ t, (∑ i, if t ∈ Set.range (N i) then w i else 0) < q) :
    (∑ i, ∑' k, (w i : ℝ) / (q : ℝ) ^ (N i k + 1)) =
      ∑' t, ((∑ i, if t ∈ Set.range (N i) then w i else 0 : ℕ) : ℝ) /
        (q : ℝ) ^ (t + 1) := by
  let A : ι → ℕ → ℕ := fun i t => if t ∈ Set.range (N i) then w i else 0
  let F : ι → ℕ → ℝ := fun i t => (A i t : ℝ) / (q : ℝ) ^ (t + 1)
  have hA : ∀ i t, A i t < q := by
    intro i t
    have hle : A i t ≤ ∑ j, A j t :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (A j t)) (Finset.mem_univ i)
    exact hle.trans_lt (hw t)
  have hF : ∀ i, Summable (F i) := by
    intro i
    let a : ℕ → Fin q := fun t => ⟨A i t, hA i t⟩
    have hterm : F i = Real.ofDigitsTerm a := by
      funext t
      simp only [F, a, Real.ofDigitsTerm, div_eq_mul_inv]
    rw [hterm]
    exact Real.summable_ofDigitsTerm
  have hrow : ∀ i,
      (∑' k, (w i : ℝ) / (q : ℝ) ^ (N i k + 1)) = ∑' t, F i t := by
    intro i
    calc
      (∑' k, (w i : ℝ) / (q : ℝ) ^ (N i k + 1)) =
          ∑' k, F i (N i k) := by
        apply tsum_congr
        intro k
        simp [F, A]
      _ = ∑' t, F i t := (hN i).tsum_eq <| by
        intro t ht
        by_contra hnot
        exact ht (by simp only [F, A, ite_eq_right hnot, Nat.cast_zero, zero_div])
  calc
    (∑ i, ∑' k, (w i : ℝ) / (q : ℝ) ^ (N i k + 1)) =
        ∑ i, ∑' t, F i t := by
      apply Finset.sum_congr rfl
      intro i _
      exact hrow i
    _ = ∑' t, ∑ i, F i t :=
      (Summable.tsum_finsetSum (s := Finset.univ) (fun i _ => hF i)).symm
    _ = ∑' t, ((∑ i, if t ∈ Set.range (N i) then w i else 0 : ℕ) : ℝ) /
        (q : ℝ) ^ (t + 1) := by
      apply tsum_congr
      intro t
      simp only [F, A, Nat.cast_sum, Finset.sum_div]

theorem ducci3_aux_no_carry_unique {q : ℕ} (hq : 2 ≤ q)
    {ι : Type*} [Fintype ι]
    (N : ι → ℕ → ℕ) (hN : ∀ i, Function.Injective (N i)) (w : ι → ℕ)
    (hw : ∀ t, (∑ i, if t ∈ Set.range (N i) then w i else 0) < q)
    (hf : ∀ T, ∃ t, T ≤ t ∧
      (∑ i, if t ∈ Set.range (N i) then w i else 0) + 1 < q)
    {d : ℕ → ℕ} (hd : ∀ t, d t < q)
    (hfd : ∀ T, ∃ t, T ≤ t ∧ d t + 1 < q)
    (h : (∑ i, ∑' k, (w i : ℝ) / (q : ℝ) ^ (N i k + 1)) =
      ∑' t, (d t : ℝ) / (q : ℝ) ^ (t + 1)) :
    d = fun t => ∑ i, if t ∈ Set.range (N i) then w i else 0 := by
  apply ducci3_digits_unique hq hd hw hfd hf
  exact h.symm.trans (ducci3_aux_no_carry N hN w hw)

theorem ducci3_aux_defects_from_digits {q : ℕ} (hq : 2 ≤ q)
    {c c' : Multiset ℕ} {d d' : ℕ → ℕ}
    (hd : ∀ t, d t < q) (hd' : ∀ t, d' t < q)
    (hf : ∀ T, ∃ t, T ≤ t ∧ d t + 1 < q)
    (hf' : ∀ T, ∃ t, T ≤ t ∧ d' t + 1 < q)
    (hc : ∀ t, Even (d t) ↔ ∃ k, Nf c (k + 1) = t + 1)
    (hc' : ∀ t, Even (d' t) ↔ ∃ k, Nf c' (k + 1) = t + 1)
    (h : ∑' t, (d t : ℝ) / (q : ℝ) ^ (t + 1) =
      ∑' t, (d' t : ℝ) / (q : ℝ) ^ (t + 1)) : c = c' := by
  have heq := ducci3_digits_unique hq hd hd' hf hf' h
  apply ducci3_aux_invert_positions
  ext n
  cases n with
  | zero => simp [Set.mem_range, Nf]
  | succ t =>
      change (∃ k, Nf c (k + 1) = t + 1) ↔
        ∃ k, Nf c' (k + 1) = t + 1
      rw [← hc t, ← hc' t, heq]

end V451
