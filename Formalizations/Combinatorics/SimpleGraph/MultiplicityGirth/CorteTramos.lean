/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Init

/-!
# Certificado entero de cintura al incorporar caminos de la misma longitud

Una relación está certificada si en toda subrelación simétrica no vacía
hay una arista sobre la que algún potencial natural salta al menos g−1
y en las demás varía a lo sumo uno. Se demuestra estabilidad al añadir una
familia de caminos de longitud n con interiores identificados de forma
unívoca y ajenos a la relación anterior y a los extremos. Para cada camino
hace falta un potencial previo acotado por n, de salto al menos g−n entre
sus extremos. La conexión con la cintura de un grafo se hace aparte.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Formalización del criterio de corte del borrador 0079. No presupone conectividad ni finitud.

## Main results

* `Paths.cut_at`: Potencial explícito al cortar un paso de un camino nuevo.
* `Paths.safe_add`: Conservación del certificado al incorporar la familia de caminos.
-/

@[expose] public section

namespace Multiplicidad.Corte

variable {I V : Type}

def UnitGap (a b : Nat) : Prop := a ≤ b + 1 ∧ b ≤ a + 1

theorem UnitGap.flip {a b : Nat} (h : UnitGap a b) : UnitGap b a := ⟨h.2,h.1⟩

def Across (x y u v : V) : Prop := (u = x ∧ v = y) ∨ (u = y ∧ v = x)

def CutAt (g : Nat) (E : V → V → Prop) (x y : V) : Prop :=
  ∃ f : V → Nat, f x + g ≤ f y + 1 ∧
    ∀ u v, E u v → Across x y u v ∨ UnitGap (f u) (f v)

def Safe (g : Nat) (E : V → V → Prop) : Prop :=
  ∀ S : V → V → Prop, (∀ {x y}, S x y → S y x) → (∀ {x y}, S x y → E x y) →
    (∃ x y, S x y) → ∃ x y, S x y ∧ CutAt g S x y

structure Paths (I V : Type) where
  ok : I → Prop
  len : Nat
  path : I → Nat → V
  owner : V → Option (I × Nat)

variable (P : Paths I V)

def Paths.add (E : V → V → Prop) (x y : V) : Prop :=
  E x y ∨ ∃ i j, P.ok i ∧ j < P.len ∧ Across (P.path i j) (P.path i (j+1)) x y

theorem Paths.sym {E : V → V → Prop} (prev : ∀ {x y}, E x y → E y x)
    {x y : V} (h : P.add E x y) : P.add E y x := by
  rcases h with old | ⟨i,j,hk,hj,step⟩
  · exact Or.inl (prev old)
  · refine Or.inr ⟨i,j,hk,hj,?_⟩
    rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩

theorem Paths.step (E : V → V → Prop) {i : I} (hk : P.ok i) {j : Nat} (hj : j < P.len) :
    P.add E (P.path i j) (P.path i (j+1)) :=
  Or.inr ⟨i,j,hk,hj,Or.inl ⟨rfl,rfl⟩⟩

/-- El propietario de un punto interno identifica su camino y su posición. -/
structure Paths.Fresh (E : V → V → Prop) : Prop where
  before : ∀ {x y}, E x y → P.owner x = none ∧ P.owner y = none
  ends : ∀ i, P.ok i → P.owner (P.path i 0) = none ∧ P.owner (P.path i P.len) = none
  inside : ∀ i, P.ok i → ∀ j, 0 < j → j < P.len → P.owner (P.path i j) = some (i,j)

def Paths.Far (g : Nat) (E : V → V → Prop) (i : I) : Prop :=
  ∃ f : V → Nat, (∀ x, f x ≤ P.len) ∧ (∀ {x y}, E x y → UnitGap (f x) (f y)) ∧
    f (P.path i 0) = 0 ∧ g ≤ P.len + f (P.path i P.len)

/-- Interpolación con pasos de módulo a lo sumo uno en los caminos no cortados. -/
def ramp (n a b j : Nat) : Nat := n + max (a-j) (b+j-n)

theorem ramp_step (n a b j : Nat) : UnitGap (ramp n a b j) (ramp n a b (j+1)) := by
  unfold UnitGap ramp
  omega

/-- En el camino cortado se desciende hacia el corte a izquierda y se desciende
desde un nivel mayor en el fragmento derecho. Los dos extremos se conservan. -/
def broken (n b c j : Nat) : Nat := if j ≤ c then n-j else 2*n+b-j

theorem broken_jump {n b c g : Nat} (hc : c < n) (hg : g ≤ n + b) :
    broken n b c c + g ≤ broken n b c (c+1) + 1 := by
  unfold broken
  split <;> split <;> omega

theorem broken_step (n b c j : Nat) (hne : j ≠ c) :
    UnitGap (broken n b c j) (broken n b c (j+1)) := by
  unfold UnitGap broken
  split <;> split <;> omega

noncomputable def Paths.level (f : V → Nat) (i : I) (c : Nat) (x : V) : Nat := by
  classical
  exact match P.owner x with
    | none => P.len + f x
    | some (k,j) => if k = i then broken P.len (f (P.path i P.len)) c j
      else ramp P.len (f (P.path k 0)) (f (P.path k P.len)) j

variable {P : Paths I V} {E : V → V → Prop} {g : Nat}

theorem Paths.Fresh.selected (h : P.Fresh E) {i : I} (hi : P.ok i)
    {c : Nat} (hc : c < P.len) {f : V → Nat} (zero : f (P.path i 0) = 0)
    (j : Nat) (hj : j ≤ P.len) :
    P.level f i c (P.path i j) = broken P.len (f (P.path i P.len)) c j := by
  by_cases z : j = 0
  · subst j
    simp [Paths.level, (h.ends i hi).1, broken, zero]
  by_cases top : j = P.len
  · subst j
    simp [Paths.level, (h.ends i hi).2, broken, Nat.not_le.mpr hc]
    omega
  simp [Paths.level, h.inside i hi j (by omega) (by omega)]

theorem Paths.Fresh.unselected (h : P.Fresh E) {i k : I} (hk : P.ok k) (ne : k ≠ i)
    (c : Nat) {f : V → Nat} (hf : ∀ x, f x ≤ P.len) (j : Nat) (hj : j ≤ P.len) :
    P.level f i c (P.path k j) = ramp P.len (f (P.path k 0)) (f (P.path k P.len)) j := by
  by_cases z : j = 0
  · subst j
    simp [Paths.level, (h.ends k hk).1, ramp, Nat.sub_eq_zero_of_le (hf _)]
  by_cases top : j = P.len
  · subst j
    simp [Paths.level, (h.ends k hk).2, ramp, Nat.sub_eq_zero_of_le (hf _)]
  simp [Paths.level, h.inside k hk j (by omega) (by omega), ne]

theorem Paths.cut_at (h : P.Fresh E) {i : I} (hi : P.ok i) {c : Nat} (hc : c < P.len)
    (far : P.Far g E i) :
    CutAt g (P.add E) (P.path i c) (P.path i (c+1)) := by
  obtain ⟨f, bound, lip, zero, last⟩ := far
  refine ⟨P.level f i c, ?_, ?_⟩
  · rw [h.selected hi hc zero c (by omega), h.selected hi hc zero (c+1) hc]
    exact broken_jump hc last
  · intro x y he
    rcases he with old | ⟨k,j,hk,hj,pair⟩
    · obtain ⟨ox,oy⟩ := h.before old
      have hh := lip old
      right
      simp only [Paths.level, ox, oy]
      unfold UnitGap at *
      omega
    · by_cases eq : k = i
      · subst k
        by_cases hit : j = c
        · subst j
          exact Or.inl pair
        have d := broken_step P.len (f (P.path i P.len)) c j hit
        rw [← h.selected hi hc zero j (by omega), ← h.selected hi hc zero (j+1) hj] at d
        rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr d
        · exact Or.inr d.flip
      · have d := ramp_step P.len (f (P.path k 0)) (f (P.path k P.len)) j
        rw [← h.unselected hk eq c bound j (by omega), ← h.unselected hk eq c bound (j+1) hj] at d
        rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr d
        · exact Or.inr d.flip

theorem Paths.safe_add (prev : Safe g E) (h : P.Fresh E)
    (far : ∀ i, P.ok i → P.Far g E i) : Safe g (P.add E) := by
  intro S sym sub nonempty
  by_cases already : ∀ x y, S x y → E x y
  · exact prev S sym (fun {x y} => already x y) nonempty
  obtain ⟨x,hx⟩ := Classical.not_forall.mp already
  obtain ⟨y,hy⟩ := Classical.not_forall.mp hx
  obtain ⟨s,e⟩ := Classical.not_imp.mp hy
  obtain ⟨i,j,hi,hj,pair⟩ := (sub s).resolve_left e
  have act : S (P.path i j) (P.path i (j+1)) := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact s
    · exact sym s
  obtain ⟨f,gap,others⟩ := Paths.cut_at h hi hj (far i hi)
  exact ⟨_,_,act,f,gap,fun u v hs => others u v (sub hs)⟩

end Multiplicidad.Corte
