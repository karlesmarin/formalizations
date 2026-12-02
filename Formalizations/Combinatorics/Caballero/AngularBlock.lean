/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, Claude (AI assistant)
-/
module

public import Formalizations.Combinatorics.Caballero.AngularGeneralA
public import Formalizations.Combinatorics.Caballero.AngularWindows
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The local block of the divisor Dyck word for a central point (Caballero, Part IV)

Lemma 11 of Part IV. For 0 < theta < 1/a and a central point (Lambda, theta) off the lines (4a+5 <=
J <= b - C_a, J = floor Lambda), with c its cell vector, the opening positions P = {i theta + j} are
listed in increasing order p_0 < ... < p_{K-1} (K = (a+1)(b+1), Finset.orderEmbOfFin), D(k) = #(P ∩
[p_k - Lambda, p_k)), Z_k = k - D(k), z_0 = #{k : D(k) = k} and delta(k) = Z_{k+1} - Z_k. With
delta_i = c_{a-i} - c_{-i-1} for i < a and delta_a = m - sum_{i<a} delta_i (m = a+1) the module
proves delta(k) = delta_{k mod m} for m(J+1) <= k <= K-2, m J <= z_0 <= m(J+1), and that all delta_i
= 1 holds iff c_h = floor((s+h)/m) for some integer s. The proof follows the paper: for a theta < 1
the openings are ordered by columns (p_{mj+i} = j + i theta), Z_{mj+i} = R_i(j) by
CaballeroGeneralA.R_eq, and for j >= J+1 the positive parts are inactive, so Z_{mj+i} = m j -
S_{a-i}(c). The converse is proved as stated in the paper; the direction delta_i = 1 for all i
implies the floor form is proved through the threshold of the first increment of c. Centrality is
read on the point (Lambda, theta) (IsCentral a b Lambda), not on the vector alone. The paper fixes a
>= 2 and b >= 1; here only a >= 1 is assumed (needed for 1/a). Vec, coord, cellVec, OffLines,
IsCentral are imported from the base module of Part IV.

## Main results

* `CaballeroBlock.block_structure`: Lemma 11: the periodic block delta(k) = delta_{k mod m}, the bounds m J <= z_0 <= m (J+1), and delta_i = 1 for all i iff c_h = floor((s+h)/m)
* `CaballeroBlock.Zk_eq`: Z_{mj+i} = m j - S_{a-i}(c) for J+1 <= j <= b at a central point
* `CaballeroBlock.pk_eq`: for a theta < 1 the sorted opening positions are p_k = floor(k/m) + (k mod m) theta
* `CaballeroBlock.block_iff`: all delta_i = 1 iff c_h = floor((s+h)/m) for some integer s
* `CaballeroBlock.z0_bounds`: m J <= z_0 <= m (J+1)

## References

* C. Marín, How Many Dyck Words Do the Divisors of an Integer Make? IV. The Primary Phase of the Ambiguity Profile for General a, draft (2 December 2026), unpublished.
* C. Marín, How Many Dyck Words Do the Divisors of an Integer Make? Exact Counts and Quasipolynomial Growth (Part I), Zenodo (2026), doi:10.5281/zenodo.24536372 (concept DOI).
-/

@[expose] public section

namespace CaballeroBlock

open Finset CaballeroGeneralA

/-- The set `P = {iθ + j : 0 ≤ i ≤ a, 0 ≤ j ≤ b}` of the opening brackets. -/
noncomputable def openPos (a b : ℕ) (θ : ℝ) : Finset ℝ :=
  (range (a + 1) ×ˢ range (b + 1)).image (opos θ)

/-- The `k`-th opening position `p_k` in increasing order (`k = 0, …, K-1`, `K = (a+1)(b+1)`);
`0` outside that range, where it is never used. -/
noncomputable def pk (a b : ℕ) (θ : ℝ) (k : ℕ) : ℝ :=
  if h : k < (openPos a b θ).card then (openPos a b θ).orderEmbOfFin rfl ⟨k, h⟩ else 0

/-- `D(k) = #(P ∩ [p_k - Λ, p_k))`. -/
noncomputable def Dk (a b : ℕ) (Λ θ : ℝ) (k : ℕ) : ℕ :=
  ((openPos a b θ).filter fun x => pk a b θ k - Λ ≤ x ∧ x < pk a b θ k).card

/-- `Z_k = k - D(k)`. -/
noncomputable def Zk (a b : ℕ) (Λ θ : ℝ) (k : ℕ) : ℤ := (k : ℤ) - Dk a b Λ θ k

/-- `z₀ = #{k : D(k) = k}`, `0 ≤ k < K`. -/
noncomputable def z0 (a b : ℕ) (Λ θ : ℝ) : ℕ :=
  ((range ((a + 1) * (b + 1))).filter fun k => Dk a b Λ θ k = k).card

/-- `δ(k) = Z_{k+1} - Z_k`. -/
noncomputable def deltaK (a b : ℕ) (Λ θ : ℝ) (k : ℕ) : ℤ := Zk a b Λ θ (k + 1) - Zk a b Λ θ k

/-- `δ_i = c_{a-i} - c_{-i-1}` for `0 ≤ i < a` and `δ_a = m - Σ_{i<a} δ_i`, `m = a + 1`. -/
def blockDelta (a : ℕ) (c : Vec a) (i : ℕ) : ℤ :=
  if i < a then coord c ((a : ℤ) - i) - coord c (-(i : ℤ) - 1)
  else ((a : ℤ) + 1) - ∑ l ∈ range a, (coord c ((a : ℤ) - l) - coord c (-(l : ℤ) - 1))

/-! ### The openings are ordered by columns -/

/-- The candidate position of the `k`-th opening: `⌊k/m⌋ + (k mod m) θ`. -/
noncomputable def colPos (a : ℕ) (θ : ℝ) (k : ℕ) : ℝ :=
  ((k / (a + 1) : ℕ) : ℝ) + ((k % (a + 1) : ℕ) : ℝ) * θ

theorem colPos_mul (a j i : ℕ) (θ : ℝ) (hi : i ≤ a) :
    colPos a θ ((a + 1) * j + i) = opos θ (i, j) := by
  have h1 : ((a + 1) * j + i) / (a + 1) = j := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; simp
  have h2 : ((a + 1) * j + i) % (a + 1) = i := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  unfold colPos opos
  rw [h1, h2]
  ring

theorem colPos_strictMono (a : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1) :
    StrictMono (colPos a θ) := by
  intro k k' hkk
  have hm : 0 < a + 1 := by omega
  have hq : k / (a + 1) ≤ k' / (a + 1) := Nat.div_le_div_right hkk.le
  have hk := Nat.div_add_mod k (a + 1)
  have hk' := Nat.div_add_mod k' (a + 1)
  have hr : k % (a + 1) < a + 1 := Nat.mod_lt _ hm
  have hr' : k' % (a + 1) < a + 1 := Nat.mod_lt _ hm
  unfold colPos
  rcases Nat.eq_or_lt_of_le hq with he | hlt
  · have : k % (a + 1) < k' % (a + 1) := by
      rw [← he] at hk'
      omega
    rw [← he]
    have : ((k % (a + 1) : ℕ) : ℝ) < ((k' % (a + 1) : ℕ) : ℝ) := by exact_mod_cast this
    nlinarith
  · have h1 : ((k % (a + 1) : ℕ) : ℝ) ≤ a := by exact_mod_cast (by omega : k % (a + 1) ≤ a)
    have h2 : ((k / (a + 1) : ℕ) : ℝ) + 1 ≤ ((k' / (a + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    have h3 : 0 ≤ ((k' % (a + 1) : ℕ) : ℝ) * θ := by positivity
    have h4 : ((k % (a + 1) : ℕ) : ℝ) * θ ≤ (a : ℝ) * θ := by
      exact mul_le_mul_of_nonneg_right h1 hθ0.le
    linarith

theorem openPos_eq (a b : ℕ) (θ : ℝ) :
    openPos a b θ = (range ((a + 1) * (b + 1))).image (colPos a θ) := by
  ext x
  simp only [openPos, mem_image, mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    refine ⟨(a + 1) * j + i, ?_, colPos_mul a j i θ (by omega)⟩
    nlinarith
  · rintro ⟨k, hk, rfl⟩
    have hm : 0 < a + 1 := by omega
    refine ⟨k % (a + 1), k / (a + 1), ⟨Nat.mod_lt _ hm, ?_⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hm]; nlinarith
    · have := colPos_mul a (k / (a + 1)) (k % (a + 1)) θ (by have := Nat.mod_lt k hm; omega)
      rw [← this, Nat.div_add_mod]

theorem card_openPos (a b : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1) :
    (openPos a b θ).card = (a + 1) * (b + 1) := by
  rw [openPos_eq, card_image_of_injective _ (colPos_strictMono a θ hθ0 haθ).injective, card_range]

theorem pk_eq (a b : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1) (k : ℕ)
    (hk : k < (a + 1) * (b + 1)) : pk a b θ k = colPos a θ k := by
  have hc := card_openPos a b θ hθ0 haθ
  have hu := orderEmbOfFin_unique (s := openPos a b θ) (k := (openPos a b θ).card) rfl
    (f := fun x : Fin (openPos a b θ).card => colPos a θ x) (by
      intro x
      have h : colPos a θ x ∈ (range ((a + 1) * (b + 1))).image (colPos a θ) :=
        mem_image_of_mem _ (mem_range.2 (by have := x.2; omega))
      rwa [← openPos_eq] at h) (by
      intro x y hxy
      exact colPos_strictMono a θ hθ0 haθ (by exact_mod_cast hxy))
  have hk' : k < (openPos a b θ).card := by omega
  simp only [pk, hk', ↓reduceDIte]
  exact (congrFun hu ⟨k, hk'⟩).symm

/-- The number of elements of `P` below `p_k` is `k`. -/
theorem card_lt_pk (a b : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1) (k : ℕ)
    (hk : k < (a + 1) * (b + 1)) :
    ((openPos a b θ).filter fun x => x < pk a b θ k).card = k := by
  have hmono := colPos_strictMono a θ hθ0 haθ
  rw [pk_eq a b θ hθ0 haθ k hk, openPos_eq, filter_image]
  have e : ((range ((a + 1) * (b + 1))).filter fun k' => colPos a θ k' < colPos a θ k) = range k := by
    ext k'
    simp only [mem_filter, mem_range, hmono.lt_iff_lt]
    omega
  rw [e, card_image_of_injective _ hmono.injective, card_range]

/-! ### `Z_k` is the number of closing brackets before the `k`-th opening one -/

theorem idx_div (a j i : ℕ) (hi : i ≤ a) : ((a + 1) * j + i) / (a + 1) = j := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; simp

theorem idx_mod (a j i : ℕ) (hi : i ≤ a) : ((a + 1) * j + i) % (a + 1) = i := by
  rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)

theorem Zk_eq_card (a b : ℕ) (Λ θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1) (hΛ : 0 < Λ)
    (k : ℕ) (hk : k < (a + 1) * (b + 1)) :
    Zk a b Λ θ k = (((openPos a b θ).filter fun x => x < pk a b θ k - Λ).card : ℤ) := by
  have h := card_lt_pk a b θ hθ0 haθ k hk
  have h2 := card_filter_add_card_filter_not
    (s := (openPos a b θ).filter fun x => x < pk a b θ k) (fun x => x < pk a b θ k - Λ)
  have e1 : ((openPos a b θ).filter (fun x => x < pk a b θ k)).filter
      (fun x => x < pk a b θ k - Λ) = (openPos a b θ).filter (fun x => x < pk a b θ k - Λ) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by linarith⟩, h3⟩
  have e2 : ((openPos a b θ).filter (fun x => x < pk a b θ k)).filter
      (fun x => ¬ x < pk a b θ k - Λ)
      = (openPos a b θ).filter fun x => pk a b θ k - Λ ≤ x ∧ x < pk a b θ k := by
    ext x
    simp only [mem_filter, not_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h3, h2⟩
    · rintro ⟨h1, h3, h2⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  rw [e1, e2] at h2
  unfold Zk Dk
  omega

theorem opos_injOn (a b : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1) :
    Set.InjOn (opos θ) ↑(range (a + 1) ×ˢ range (b + 1)) := by
  intro u hu v hv e
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hu hv
  have hu1 : u.1 ≤ a := by omega
  have hv1 : v.1 ≤ a := by omega
  rw [← colPos_mul a u.2 u.1 θ hu1, ← colPos_mul a v.2 v.1 θ hv1] at e
  have e' := (colPos_strictMono a θ hθ0 haθ).injective e
  have d1 := congrArg (· / (a + 1)) e'
  have d2 := congrArg (· % (a + 1)) e'
  simp only [idx_div a _ _ hu1, idx_div a _ _ hv1, idx_mod a _ _ hu1, idx_mod a _ _ hv1] at d1 d2
  exact Prod.ext d2 d1

theorem Zk_eq_R (a b : ℕ) (Λ θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1) (hΛ : 0 < Λ)
    (hoff : OffLines a Λ θ) (i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    Zk a b Λ θ ((a + 1) * j + i) = R a b (cellVec a b Λ θ) i j := by
  have hk : (a + 1) * j + i < (a + 1) * (b + 1) := by nlinarith
  rw [Zk_eq_card a b Λ θ hθ0 haθ hΛ _ hk, pk_eq a b θ hθ0 haθ _ hk, colPos_mul a j i θ hi,
    R_eq a b Λ θ hoff (i, j) hi hj]
  unfold before openPos
  rw [filter_image, card_image_of_injOn ((opos_injOn a b θ hθ0 haθ).mono (by
    intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx
    exact hx.1))]
  congr 2
  apply filter_congr
  intro u _
  unfold opos cpos
  constructor <;> intro h <;> linarith

/-! ### Window sums -/

/-- The window sum `S_k(F) = ∑_{h=k-a}^{k} F(h)`. -/
def win (a : ℕ) (F : ℤ → ℤ) (k : ℕ) : ℤ := ∑ h ∈ Icc ((k : ℤ) - a) (k : ℤ), F h

theorem card_window (a k : ℕ) : (((Icc ((k : ℤ) - a) (k : ℤ)).card : ℕ) : ℤ) = a + 1 := by
  rw [Int.card_Icc]
  omega

theorem win_sub (a : ℕ) (G : ℤ → ℤ) (j : ℤ) (k : ℕ) :
    win a (fun h => j - G h) k = ((a : ℤ) + 1) * j - win a G k := by
  unfold win
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_window]

theorem win_step (a : ℕ) (F : ℤ → ℤ) (k : ℕ) :
    win a F (k + 1) - win a F k = F ((k : ℤ) + 1) - F ((k : ℤ) - a) :=
  CaballeroWindows.window_step F a k

theorem win_down (a : ℕ) (F : ℤ → ℤ) (i : ℕ) (hi : i < a) :
    win a F (a - i) - win a F (a - (i + 1)) = F ((a : ℤ) - i) - F (-(i : ℤ) - 1) := by
  have h := win_step a F (a - i - 1)
  have e1 : a - i - 1 + 1 = a - i := by omega
  have e2 : a - i - 1 = a - (i + 1) := by omega
  have e3 : ((a - i - 1 : ℕ) : ℤ) + 1 = (a : ℤ) - i := by omega
  have e4 : ((a - i - 1 : ℕ) : ℤ) - a = -(i : ℤ) - 1 := by omega
  rw [e3, e4, e1, e2] at h
  exact h

theorem win_telescope (a : ℕ) (F : ℤ → ℤ) (n : ℕ) (hn : n ≤ a) :
    win a F a - win a F (a - n)
      = ∑ l ∈ range n, (F ((a : ℤ) - l) - F (-(l : ℤ) - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih (by omega), ← win_down a F n (by omega)]
    ring

/-! ### The central point: no clipping, positive parts inactive -/

theorem coord_floor (a b : ℕ) (Λ θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1)
    (hc : IsCentral a b Λ) (h : ℤ) (h1 : -(a : ℤ) ≤ h) (h2 : h ≤ a) :
    coord (cellVec a b Λ θ) h = ⌊Λ + (h : ℝ) * θ⌋ ∧
      ⌊Λ⌋ - 1 ≤ ⌊Λ + (h : ℝ) * θ⌋ ∧ ⌊Λ + (h : ℝ) * θ⌋ ≤ ⌊Λ⌋ + 1 := by
  have hCa : Ca a ≥ 54 := by unfold Ca; nlinarith [sq_nonneg (a : ℤ)]
  have hJ1 := hc.1
  have hJ2 := hc.2
  have hlo : ((-(a : ℤ) : ℤ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast h1
  have hhi : (h : ℝ) ≤ ((a : ℤ) : ℝ) := by exact_mod_cast h2
  have ha1 : (h : ℝ) * θ ≤ (a : ℝ) * θ := by
    have := mul_le_mul_of_nonneg_right hhi hθ0.le
    simpa using this
  have ha2 : -((a : ℝ) * θ) ≤ (h : ℝ) * θ := by
    have := mul_le_mul_of_nonneg_right hlo hθ0.le
    push_cast at this
    linarith
  have hf1 := Int.floor_le Λ
  have hf2 := Int.lt_floor_add_one Λ
  have hl : ⌊Λ⌋ - 1 ≤ ⌊Λ + (h : ℝ) * θ⌋ := by
    rw [Int.le_floor]
    push_cast
    linarith
  have hu : ⌊Λ + (h : ℝ) * θ⌋ ≤ ⌊Λ⌋ + 1 := by
    have : ⌊Λ + (h : ℝ) * θ⌋ < ⌊Λ⌋ + 2 := by
      rw [Int.floor_lt]
      push_cast
      linarith
    omega
  refine ⟨?_, hl, hu⟩
  rw [coord_cellVec a b Λ θ h h1 h2]
  unfold CaballeroPeaks.clip
  omega

theorem R_win (a b : ℕ) (Λ θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1)
    (hc : IsCentral a b Λ) (i j : ℕ) (hi : i ≤ a) (hj1 : ⌊Λ⌋ + 1 ≤ j) (hjb : j ≤ b) :
    R a b (cellVec a b Λ θ) i j
      = ((a : ℤ) + 1) * j - win a (coord (cellVec a b Λ θ)) (a - i) := by
  have hCa : Ca a ≥ 54 := by unfold Ca; nlinarith [sq_nonneg (a : ℤ)]
  have hJ1 := hc.1
  have hJ2 := hc.2
  rw [← win_sub a (coord (cellVec a b Λ θ)) (j : ℤ) (a - i)]
  unfold R win
  have e1 : ((a - i : ℕ) : ℤ) = (a : ℤ) - i := by omega
  rw [e1, show (a : ℤ) - i - a = -(i : ℤ) by ring]
  apply sum_congr rfl
  intro h hh
  rw [mem_Icc] at hh
  beta_reduce
  have := (coord_floor a b Λ θ hθ0 haθ hc h (by omega) (by omega)).2
  rw [(coord_floor a b Λ θ hθ0 haθ hc h (by omega) (by omega)).1]
  omega

/-- `Z_{mj+i} = mj - S_{a-i}(c)` for `J + 1 ≤ j ≤ b`. -/
theorem Zk_eq (a b : ℕ) (Λ θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1)
    (hoff : OffLines a Λ θ) (hc : IsCentral a b Λ) (i j : ℕ) (hi : i ≤ a)
    (hj1 : ⌊Λ⌋ + 1 ≤ j) (hjb : j ≤ b) :
    Zk a b Λ θ ((a + 1) * j + i)
      = ((a : ℤ) + 1) * j - win a (coord (cellVec a b Λ θ)) (a - i) := by
  have hΛ : 0 < Λ := by
    have := hc.1
    have h2 := Int.floor_le Λ
    have h3 : (4 * (a : ℤ) + 5 : ℤ) ≤ ⌊Λ⌋ := this
    have h4 : (0 : ℝ) < ((⌊Λ⌋ : ℤ) : ℝ) := by
      have : (0 : ℤ) < ⌊Λ⌋ := by omega
      exact_mod_cast this
    linarith
  rw [Zk_eq_R a b Λ θ hθ0 haθ hΛ hoff i j hi hjb, R_win a b Λ θ hθ0 haθ hc i j hi hj1 hjb]

/-! ### The periodic block -/

theorem Zk_step (a b : ℕ) (Λ θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1)
    (hoff : OffLines a Λ θ) (hc : IsCentral a b Λ) (i j : ℕ) (hi : i < a)
    (hj1 : ⌊Λ⌋ + 1 ≤ j) (hjb : j ≤ b) :
    Zk a b Λ θ ((a + 1) * j + (i + 1)) - Zk a b Λ θ ((a + 1) * j + i)
      = coord (cellVec a b Λ θ) ((a : ℤ) - i) - coord (cellVec a b Λ θ) (-(i : ℤ) - 1) := by
  rw [Zk_eq a b Λ θ hθ0 haθ hoff hc (i + 1) j (by omega) hj1 hjb,
    Zk_eq a b Λ θ hθ0 haθ hoff hc i j (by omega) hj1 hjb]
  have := win_down a (coord (cellVec a b Λ θ)) i hi
  linarith

theorem Zk_wrap (a b : ℕ) (Λ θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1)
    (hoff : OffLines a Λ θ) (hc : IsCentral a b Λ) (j : ℕ)
    (hj1 : ⌊Λ⌋ + 1 ≤ j) (hjb : j + 1 ≤ b) :
    Zk a b Λ θ ((a + 1) * (j + 1) + 0) - Zk a b Λ θ ((a + 1) * j + a)
      = ((a : ℤ) + 1) - ∑ l ∈ range a, (coord (cellVec a b Λ θ) ((a : ℤ) - l)
          - coord (cellVec a b Λ θ) (-(l : ℤ) - 1)) := by
  rw [Zk_eq a b Λ θ hθ0 haθ hoff hc 0 (j + 1) (by omega) (by push_cast; omega) hjb,
    Zk_eq a b Λ θ hθ0 haθ hoff hc a j le_rfl hj1 (by omega),
    ← win_telescope a (coord (cellVec a b Λ θ)) a le_rfl, Nat.sub_zero]
  push_cast
  ring

theorem deltaK_key (a b : ℕ) (Λ θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1)
    (hoff : OffLines a Λ θ) (hc : IsCentral a b Λ) (j i : ℕ) (hi : i ≤ a)
    (hj1 : ⌊Λ⌋ + 1 ≤ j) (hjb : (i < a → j ≤ b) ∧ (i = a → j + 1 ≤ b)) :
    deltaK a b Λ θ ((a + 1) * j + i) = blockDelta a (cellVec a b Λ θ) i := by
  unfold deltaK
  rcases Nat.lt_or_ge i a with hlt | hge
  · rw [Nat.add_assoc]
    simp only [blockDelta, hlt, ↓reduceIte]
    exact Zk_step a b Λ θ hθ0 haθ hoff hc i j hlt hj1 (hjb.1 hlt)
  · have hia : i = a := le_antisymm hi hge
    have e : (a + 1) * j + i + 1 = (a + 1) * (j + 1) + 0 := by rw [hia]; ring
    rw [e, hia]
    simp only [blockDelta, lt_irrefl, ↓reduceIte]
    exact Zk_wrap a b Λ θ hθ0 haθ hoff hc j hj1 (hjb.2 hia)

theorem deltaK_eq (a b : ℕ) (Λ θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1)
    (hoff : OffLines a Λ θ) (hc : IsCentral a b Λ) (k : ℕ)
    (hk1 : ((a : ℤ) + 1) * (⌊Λ⌋ + 1) ≤ k) (hk2 : k + 2 ≤ (a + 1) * (b + 1)) :
    deltaK a b Λ θ k = blockDelta a (cellVec a b Λ θ) (k % (a + 1)) := by
  have hm : 0 < a + 1 := by omega
  have hdm := Nat.div_add_mod k (a + 1)
  have hi : k % (a + 1) ≤ a := by have := Nat.mod_lt k hm; omega
  have hkz : (k : ℤ) = ((a : ℤ) + 1) * ((k / (a + 1) : ℕ) : ℤ) + ((k % (a + 1) : ℕ) : ℤ) := by
    exact_mod_cast hdm.symm
  have hj1 : ⌊Λ⌋ + 1 ≤ ((k / (a + 1) : ℕ) : ℤ) := by
    by_contra hlt
    push Not at hlt
    have h1 : ((k / (a + 1) : ℕ) : ℤ) + 1 ≤ ⌊Λ⌋ + 1 := by omega
    have h2 : ((a : ℤ) + 1) * (((k / (a + 1) : ℕ) : ℤ) + 1) ≤ ((a : ℤ) + 1) * (⌊Λ⌋ + 1) :=
      mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : ((k % (a + 1) : ℕ) : ℤ) ≤ a := by exact_mod_cast hi
    nlinarith
  have hjb1 : k / (a + 1) < b + 1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := a + 1)
    omega
  have hjb2 : k % (a + 1) = a → k / (a + 1) + 1 ≤ b := by
    intro h
    have : (a + 1) * (k / (a + 1) + 1) < (a + 1) * (b + 1) := by
      rw [Nat.mul_add]
      omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  have key := deltaK_key a b Λ θ hθ0 haθ hoff hc (k / (a + 1)) (k % (a + 1)) hi hj1
    ⟨fun _ => by omega, hjb2⟩
  rwa [Nat.div_add_mod] at key

/-! ### The number `z₀` -/

theorem colPos_nonneg (a : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (k : ℕ) : 0 ≤ colPos a θ k := by
  unfold colPos
  positivity

theorem colPos_lt (a : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1) (k : ℕ) :
    colPos a θ k < ((k / (a + 1) : ℕ) : ℝ) + 1 := by
  have hr : ((k % (a + 1) : ℕ) : ℝ) ≤ a := by
    exact_mod_cast (by have := Nat.mod_lt k (show 0 < a + 1 by omega); omega : k % (a + 1) ≤ a)
  have := mul_le_mul_of_nonneg_right hr hθ0.le
  unfold colPos
  linarith

theorem colPos_ge (a : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (k : ℕ) :
    ((k / (a + 1) : ℕ) : ℝ) ≤ colPos a θ k := by
  unfold colPos
  have : 0 ≤ ((k % (a + 1) : ℕ) : ℝ) * θ := by positivity
  linarith

theorem z0_bounds (a b : ℕ) (Λ θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1)
    (hc : IsCentral a b Λ) :
    ((a : ℤ) + 1) * ⌊Λ⌋ ≤ z0 a b Λ θ ∧ (z0 a b Λ θ : ℤ) ≤ ((a : ℤ) + 1) * (⌊Λ⌋ + 1) := by
  have hCa : Ca a ≥ 54 := by unfold Ca; nlinarith [sq_nonneg (a : ℤ)]
  have hJ1 := hc.1
  have hJ2 := hc.2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ⌊Λ⌋ := ⟨⌊Λ⌋.toNat, by omega⟩
  have hnb : n + 1 ≤ b := by omega
  have hfl1 : (n : ℝ) ≤ Λ := by
    have := Int.floor_le Λ
    rw [← hn] at this
    exact_mod_cast this
  have hfl2 : Λ < (n : ℝ) + 1 := by
    have := Int.lt_floor_add_one Λ
    rw [← hn] at this
    exact_mod_cast this
  have hΛ : 0 < Λ := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hm : 0 < a + 1 := by omega
  -- `D(k) = k` iff no opening lies below `p_k - Λ`
  have hD : ∀ k, k < (a + 1) * (b + 1) → (Dk a b Λ θ k = k ↔
      ((openPos a b θ).filter fun x => x < pk a b θ k - Λ) = ∅) := by
    intro k hk
    have := Zk_eq_card a b Λ θ hθ0 haθ hΛ k hk
    unfold Zk at this
    rw [← card_eq_zero]
    omega
  rw [← hn]
  constructor
  · have hsub : range ((a + 1) * n) ⊆ (range ((a + 1) * (b + 1))).filter fun k => Dk a b Λ θ k = k := by
      intro k hk
      rw [mem_range] at hk
      have hK : k < (a + 1) * (b + 1) := by nlinarith
      rw [mem_filter, mem_range]
      refine ⟨hK, (hD k hK).2 ?_⟩
      rw [filter_eq_empty_iff]
      intro x hx hlt
      have hq : k / (a + 1) < n := by
        rw [Nat.div_lt_iff_lt_mul hm]; linarith
      have hq' : ((k / (a + 1) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hq
      have hx0 : 0 ≤ x := by
        rw [openPos_eq, mem_image] at hx
        obtain ⟨k', _, rfl⟩ := hx
        exact colPos_nonneg a θ hθ0 k'
      rw [pk_eq a b θ hθ0 haθ k hK] at hlt
      have := colPos_lt a θ hθ0 haθ k
      linarith
    have := card_le_card hsub
    rw [card_range] at this
    unfold z0
    exact_mod_cast this
  · have hsub : ((range ((a + 1) * (b + 1))).filter fun k => Dk a b Λ θ k = k) ⊆
        range ((a + 1) * (n + 1)) := by
      intro k hk
      rw [mem_filter, mem_range] at hk
      rw [mem_range]
      by_contra hge
      push Not at hge
      have hq : n + 1 ≤ k / (a + 1) := by
        rw [Nat.le_div_iff_mul_le hm]; linarith
      have hq' : (n : ℝ) + 1 ≤ ((k / (a + 1) : ℕ) : ℝ) := by exact_mod_cast hq
      have h0 := (hD k hk.1).1 hk.2
      have hmem : (0 : ℝ) ∈ (openPos a b θ).filter fun x => x < pk a b θ k - Λ := by
        rw [mem_filter, openPos_eq, mem_image]
        refine ⟨⟨0, mem_range.2 (by positivity), ?_⟩, ?_⟩
        · simp [colPos]
        · rw [pk_eq a b θ hθ0 haθ k hk.1]
          have := colPos_ge a θ hθ0 k
          linarith
      rw [h0] at hmem
      simp at hmem
    have := card_le_card hsub
    rw [card_range] at this
    unfold z0
    have h2 : ((a + 1) * (n + 1) : ℕ) = (((a : ℤ) + 1) * ((n : ℤ) + 1) : ℤ) := by push_cast; ring
    exact_mod_cast this

/-! ### `δ_i = 1` for all `i` -/

theorem ediv_blk (M c0 t k : ℤ) (hM : 0 < M) (h1 : M * k ≤ t) (h2 : t < M * k + M) :
    (M * c0 + t) / M = c0 + k := by
  have := (Int.ediv_emod_unique hM (a := M * c0 + t) (q := c0 + k) (r := t - M * k)).2
    ⟨by ring, by linarith, by linarith⟩
  exact this.1

theorem floor_form (a : ℕ) (s h : ℤ) :
    ⌊((s + h : ℤ) : ℝ) / ((a + 1 : ℕ) : ℝ)⌋ = (s + h) / ((a : ℤ) + 1) := by
  rw [Int.floor_div_natCast, Int.floor_intCast]
  push_cast
  rfl

theorem block_iff (a b : ℕ) (ha : 1 ≤ a) (Λ θ : ℝ) (hθ0 : 0 < θ) (haθ : (a : ℝ) * θ < 1)
    (hc : IsCentral a b Λ) :
    (∀ i : ℕ, i ≤ a → blockDelta a (cellVec a b Λ θ) i = 1) ↔
      ∃ s : ℤ, ∀ h : ℤ, -(a : ℤ) ≤ h → h ≤ a →
        coord (cellVec a b Λ θ) h = ⌊((s + h : ℤ) : ℝ) / ((a + 1 : ℕ) : ℝ)⌋ := by
  set g := coord (cellVec a b Λ θ) with hg
  have hM : (0 : ℤ) < (a : ℤ) + 1 := by omega
  constructor
  · intro hd
    have hA : ∀ l : ℕ, l < a → g ((a : ℤ) - l) - g (-(l : ℤ) - 1) = 1 := by
      intro l hl
      have := hd l hl.le
      simpa [blockDelta, hl] using this
    have hper : ∀ h : ℤ, -(a : ℤ) ≤ h → h ≤ -1 → g (h + ((a : ℤ) + 1)) = g h + 1 := by
      intro h h1 h2
      have := hA (-h - 1).toNat (by omega)
      have e1 : ((a : ℤ) - (((-h - 1).toNat : ℕ) : ℤ)) = h + ((a : ℤ) + 1) := by omega
      have e2 : (-(((-h - 1).toNat : ℕ) : ℤ) - 1) = h := by omega
      rw [e1, e2] at this
      linarith
    have hmono : ∀ h h' : ℤ, -(a : ℤ) ≤ h → h ≤ h' → h' ≤ a → g h ≤ g h' := by
      intro h h' h1 h2 h3
      show coord (cellVec a b Λ θ) h ≤ coord (cellVec a b Λ θ) h'
      rw [(coord_floor a b Λ θ hθ0 haθ hc h h1 (by omega)).1,
        (coord_floor a b Λ θ hθ0 haθ hc h' (by omega) h3).1]
      apply Int.floor_mono
      have : (h : ℝ) ≤ h' := by exact_mod_cast h2
      nlinarith
    set c0 := g (-(a : ℤ)) with hc0
    have hg1 : g 1 = c0 + 1 := by
      have := hper (-(a : ℤ)) le_rfl (by omega)
      rw [show -(a : ℤ) + ((a : ℤ) + 1) = 1 by ring] at this
      exact this
    have hP : ∃ z : ℤ, (-(a : ℤ) ≤ z ∧ z ≤ 1 ∧ g z = c0 + 1) := ⟨1, by omega, le_rfl, hg1⟩
    classical
    obtain ⟨τ, ⟨hτ1, hτ2, hτ3⟩, hτmin⟩ := Int.exists_least_of_bdd
      (P := fun z : ℤ => -(a : ℤ) ≤ z ∧ z ≤ 1 ∧ g z = c0 + 1) ⟨-(a : ℤ), fun z hz => hz.1⟩ hP
    have hτa : τ ≠ -(a : ℤ) := by
      intro e
      rw [e] at hτ3
      omega
    have claim1 : ∀ h : ℤ, -(a : ℤ) ≤ h → h < τ → g h = c0 := by
      intro h h1 h2
      have l1 := hmono (-(a : ℤ)) h le_rfl h1 (by omega)
      have l2 := hmono h 1 h1 (by omega) (by omega)
      by_contra hne
      have : g h = c0 + 1 := by omega
      have := hτmin h ⟨h1, by omega, this⟩
      omega
    have claim2 : ∀ h : ℤ, τ ≤ h → h ≤ 0 → g h = c0 + 1 := by
      intro h h1 h2
      have l1 := hmono τ h hτ1 h1 (by omega)
      have l2 := hmono h 1 (by omega) (by omega) (by omega)
      omega
    refine ⟨((a : ℤ) + 1) * c0 + (a + 1 - τ), ?_⟩
    intro h h1 h2
    rw [floor_form]
    have es : ((a : ℤ) + 1) * c0 + (a + 1 - τ) + h
        = ((a : ℤ) + 1) * c0 + (h + a + 1 - τ) := by ring
    rw [es]
    by_cases hlt : h < τ
    · rw [claim1 h h1 hlt, ediv_blk _ _ _ 0 hM (by linarith) (by linarith)]
      ring
    · push Not at hlt
      by_cases hle : h ≤ 0
      · rw [claim2 h hlt hle, ediv_blk _ _ _ 1 hM (by linarith) (by linarith)]
      · push Not at hle
        have hp := hper (h - ((a : ℤ) + 1)) (by omega) (by omega)
        rw [sub_add_cancel] at hp
        by_cases hlt2 : h - ((a : ℤ) + 1) < τ
        · rw [hp, claim1 _ (by omega) hlt2, ediv_blk _ _ _ 1 hM (by linarith) (by linarith)]
        · push Not at hlt2
          rw [hp, claim2 _ hlt2 (by omega), ediv_blk _ _ _ 2 hM (by linarith) (by linarith)]
          ring
  · rintro ⟨s, hs⟩ i hi
    have hterm : ∀ l : ℕ, l < a → g ((a : ℤ) - l) - g (-(l : ℤ) - 1) = 1 := by
      intro l hl
      rw [hs _ (by omega) (by omega), hs _ (by omega) (by omega), floor_form, floor_form]
      have e : s + ((a : ℤ) - l) = (s + (-(l : ℤ) - 1)) + 1 * ((a : ℤ) + 1) := by ring
      rw [e, Int.add_mul_ediv_right _ _ (by omega)]
      ring
    by_cases hlt : i < a
    · simp only [blockDelta, hlt, ↓reduceIte]
      exact hterm i hlt
    · have hia : i = a := by omega
      subst hia
      simp only [blockDelta, lt_irrefl, ↓reduceIte]
      rw [sum_congr rfl (fun l hl => hterm l (mem_range.1 hl))]
      simp

/-- Lemma 11, for `0 < θ < 1/a` and a central point `(Λ, θ)` off the lines (`c` is its
vector `cellVec a b Λ θ`, `J = ⌊Λ⌋`, `m = a + 1`, `K = (a+1)(b+1)`):
`δ(k) = δ_{k mod m}` for `m(J+1) ≤ k ≤ K-2`, `mJ ≤ z₀ ≤ m(J+1)`, and all `δ_i = 1` iff
`c_h = ⌊(s+h)/m⌋` for some integer `s`. -/
theorem block_structure (a b : ℕ) (ha : 1 ≤ a) (Λ θ : ℝ) (hθ0 : 0 < θ) (hθ : θ < 1 / (a : ℝ))
    (hoff : OffLines a Λ θ) (hc : IsCentral a b Λ) :
    (∀ k : ℕ, ((a : ℤ) + 1) * (⌊Λ⌋ + 1) ≤ k → k + 2 ≤ (a + 1) * (b + 1) →
        deltaK a b Λ θ k = blockDelta a (cellVec a b Λ θ) (k % (a + 1))) ∧
    ((a : ℤ) + 1) * ⌊Λ⌋ ≤ z0 a b Λ θ ∧
    (z0 a b Λ θ : ℤ) ≤ ((a : ℤ) + 1) * (⌊Λ⌋ + 1) ∧
    ((∀ i : ℕ, i ≤ a → blockDelta a (cellVec a b Λ θ) i = 1) ↔
      ∃ s : ℤ, ∀ h : ℤ, -(a : ℤ) ≤ h → h ≤ a →
        coord (cellVec a b Λ θ) h = ⌊((s + h : ℤ) : ℝ) / ((a + 1 : ℕ) : ℝ)⌋) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have haθ : (a : ℝ) * θ < 1 := by
    have := (lt_div_iff₀ ha').1 hθ
    linarith
  exact ⟨fun k hk1 hk2 => deltaK_eq a b Λ θ hθ0 haθ hoff hc k hk1 hk2,
    (z0_bounds a b Λ θ hθ0 haθ hc).1, (z0_bounds a b Λ θ hθ0 haθ hc).2,
    block_iff a b ha Λ θ hθ0 haθ hc⟩

end CaballeroBlock
