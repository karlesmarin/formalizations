module
public import Formalizations.Dynamics.Ducci.DucciSmallDensity
public import Formalizations.Dynamics.Ducci.DucciTailCount
public import Formalizations.Dynamics.Ducci.DucciTail

/-!
# Covering omitted primes by congruence classes under progression equidistribution


## Results and constructions

* `DucciTailCover.cover`
* `DucciTailCover.local_bound`
* `DucciTailCover.global_bound`
* `DucciTailCover.density`
* `DucciTailCover.classes`
-/

@[expose] public section
noncomputable section
namespace DucciTailCover
open DucciPrimeDensity Filter
open scoped Topology Classical

theorem cover {ι : Type*} (s : Finset ι) (P : ℕ → Prop) (Q : ι → ℕ → Prop)
    (h : ∀ p, Nat.Prime p → P p → ∃ i ∈ s, Q i p) (X : ℕ) :
    freq P X ≤ ∑ i ∈ s, freq (Q i) X := by
  have aux (t : ℕ) : count P t ≤ ∑ i ∈ s, count (Q i) t := by
    induction t with
    | zero => simp [count]
    | succ t ih =>
      unfold count at *
      simp only [Nat.count_succ, Finset.sum_add_distrib]
      apply Nat.add_le_add ih
      split
      · next ht =>
          obtain ⟨i,hi,hu⟩ := h t ht.1 ht.2
          exact (show 1 ≤ (if Nat.Prime t ∧ Q i t then 1 else 0 : ℕ) by simp [ht.1,hu]).trans
            (Finset.single_le_sum (f := fun i => if Nat.Prime t ∧ Q i t then 1 else 0) (by intros; omega) hi)
      · exact Nat.zero_le _
  unfold freq
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by exact_mod_cast aux (X+1)) (by positivity)

def AP := ∀ (m : ℕ), 0 < m → ∀ u : (ZMod m)ˣ,
  Has (fun p => (p : ZMod m) = u.val) (1 / (m.totient : ℝ))

def Bad (F m p : ℕ) := (p : ZMod m)^F = 1

theorem local_bound (h : AP) {F q : ℕ} (hF : 0 < F) (hq : q.Prime) (k : ℕ) :
    ∃ (g : ℕ → ℝ) (r : ℝ), Tendsto g atTop (𝓝 r) ∧ r ≤ 2*F*(1 / ((q^k).totient : ℝ)) ∧
      ∀ X, freq (Bad F (q^k)) X ≤ g X := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let I := {u : (ZMod (q^k))ˣ // u^F = 1}
  let Q (i : I) (p : ℕ) := (p : ZMod (q^k)) = i.val.val
  refine ⟨fun X => ∑ i : I, freq (Q i) X, ∑ _ : I, (1 / ((q^k).totient : ℝ)), ?_, ?_, ?_⟩
  · exact tendsto_finsetSum _ (fun i _ => h (q^k) (pow_pos hq.pos k) i.val)
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast DucciTailCount.prime_power hq hF k) (by positivity)
  · apply cover
    intro p _ hp
    unfold Bad at hp
    have hu : IsUnit (p : ZMod (q^k)) := by
      have ht : (p : ZMod (q^k)) * p^(F-1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hF, hp]
      exact ⟨⟨_,_,ht,(mul_comm _ _).trans ht⟩,rfl⟩
    have hh : hu.unit ^ F = 1 := by apply Units.ext; simpa using hp
    exact ⟨⟨hu.unit, hh⟩, Finset.mem_univ _, rfl⟩

def omitted (n k p : ℕ) := ∃ q ∈ n.primeFactors, Bad n.totient (q^k) p

theorem global_bound (h : AP) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∃ (g : ℕ → ℝ) (r : ℝ), Tendsto g atTop (𝓝 r) ∧ r ≤ DucciTail.bound n k ∧
      ∀ X, freq (omitted n k) X ≤ g X := by
  have hh (q : ℕ) : ∃ (g : ℕ → ℝ) (r : ℝ), Tendsto g atTop (𝓝 r) ∧
      (q ∈ n.primeFactors → r ≤ 2*n.totient*(1 / ((q^k).totient : ℝ)) ∧
        ∀ X, freq (Bad n.totient (q^k)) X ≤ g X) := by
    by_cases hq : q ∈ n.primeFactors
    · obtain ⟨g,r,ht,hr⟩ := local_bound h (Nat.totient_pos.mpr hn)
        (Nat.prime_of_mem_primeFactors hq) k
      exact ⟨g,r,ht,fun _ => hr⟩
    · exact ⟨fun _ => 0,0,tendsto_const_nhds,fun h => (hq h).elim⟩
  choose g r ht hr using hh
  refine ⟨fun X => ∑ q ∈ n.primeFactors, g q X, ∑ q ∈ n.primeFactors, r q,
    tendsto_finsetSum _ (fun i _ => ht i), ?_, ?_⟩
  · rw [DucciTail.bound, Finset.mul_sum]
    exact Finset.sum_le_sum (fun q hq => (hr q hq).1)
  · intro X
    exact (cover n.primeFactors _ (fun q => Bad n.totient (q^k)) (fun _ _ hp => hp) X).trans
      (Finset.sum_le_sum (fun q hq => (hr q hq).2 X))

theorem density (h : AP) {n : ℕ} (hn : 0 < n) (P : ℕ → Prop) (Q : ℕ → ℕ → Prop)
    (δ : ℕ → ℝ) (hq : ∀ k, Has (Q k) (δ k)) (hs : ∀ k p, Q k p → P p)
    (ho : ∀ k p, p.Prime → P p → ¬ Q k p → omitted n (k+1) p) :
    ∃ L, Has P L ∧ ∀ k, 0 ≤ L - δ k ∧ L - δ k ≤ DucciTail.bound n (k+1) := by
  choose g r ht hb hg using fun k => global_bound h hn (k+1)
  apply truncation P Q δ (fun k => DucciTail.bound n (k+1)) (fun k X => g k X - r k) hq
  · intro k
    simpa only [sub_self] using (ht k).sub_const (r k)
  · exact (tendsto_add_atTop_iff_nat 1).mpr (DucciTail.vanishes n)
  intro k
  apply Eventually.of_forall
  intro X
  have aux (t : ℕ) : count (Q k) t ≤ count P t ∧
      count P t ≤ count (Q k) t + count (omitted n (k+1)) t := by
    induction t with
    | zero => simp [count]
    | succ t ih =>
      have hh := hs k t
      have g' := ho k t
      unfold count at *
      simp only [Nat.count_succ]
      split_ifs <;> first | omega | tauto
  obtain ⟨hl,hu⟩ := aux (X+1)
  have hlo : freq (Q k) X ≤ freq P X := div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity)
  have hhi : freq P X ≤ freq (Q k) X + freq (omitted n (k+1)) X := by
    rw [freq, freq, freq, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hu) (by positivity)
  exact ⟨sub_nonneg.mpr hlo, by linarith [hb k, hg k X]⟩

theorem classes (h : AP) {n : ℕ} (hn : 3 ≤ n)
    (cuts : ∀ c ≤ 2, ∀ k : ℕ, ∃ d, Has
      (fun p => DucciSmallDensity.classAt n c p ∧ ¬ omitted n (k+1) p) d) :
    ∀ c ≤ 2, ∃ L, Has (DucciSmallDensity.classAt n c) L := by
  intro c hc
  choose δ hd using cuts c hc
  let Q := fun k p => DucciSmallDensity.classAt n c p ∧ ¬ omitted n (k+1) p
  obtain ⟨L,hl,_⟩ := density h (by omega : 0 < n) _ Q δ hd
    (fun _ _ hp => hp.1) (fun _ _ _ hp hq => Classical.byContradiction fun hh => hq ⟨hp,hh⟩)
  exact ⟨L,hl⟩
end DucciTailCover
