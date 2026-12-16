/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CorteTramos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Etiquetas18

/-!
# Los seis brazos disjuntos y los conectores del testigo

Con 6t+2 pares L,R en cada brazo, sus 2(6t+2) interiores reciben
posiciones unívocas. Se tienen en cuenta las doce etiquetas antiguas que
identifican los dos últimos sitios derechos de cada brazo. A partir de
los dos conectores, los seis brazos conservan el certificado de cintura g
si g no supera dos veces la longitud de un brazo. Los demás caminos
comunes se tratan en las capas siguientes.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Primer nivel de la demostración por cortes de la cota superior del Teorema 9.

## Main results

* `arm_fresh`: Corrección de los interiores propios de cada brazo.
* `arm_far`: Separación de los dos extremos tras identificar los conectores.
* `arms_safe`: Certificado de la unión de brazos y conectores.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Corte Multiplicidad.Pares Point Site

abbrev ArmID := Fin 3 × Bool

def span (t : Nat) := 2 * (6*t+2) + 1

def joins (x y : Point) : Prop :=
  Across (old 0) (old 2) x y ∨ Across (old 1) (old 3) x y

theorem joins_sym {x y : Point} (h : joins x y) : joins y x := by
  unfold joins Across at *
  grind

theorem joins_safe (g : Nat) : Safe g joins := by
  intro S _ sub nonempty
  obtain ⟨x,y,h⟩ := nonempty
  refine ⟨x,y,h,fun u => if u = y then g else 0,?_,?_⟩
  · have ne : x ≠ y := by
      have hh := sub h
      unfold joins Across at hh
      grind
    simp [ne]
  · intro u v huv
    have hh := sub h
    have hu := sub huv
    unfold joins Across at *
    rcases hh with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      rcases hu with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [UnitGap]

def along (t : Nat) (a : ArmID) (j : Nat) : Point :=
  if j = 0 then old (pole a.2) else if j = span t then old (farPole a.2)
  else if j % 2 = 1 then label a.1 t (.left a.2 (j/2))
  else label a.1 t (.right a.2 ((j-1)/2))

/-- La última coordenada distingue w de z en la numeración de la semilla. -/
def oldArm : Nat → Option (ArmID × Bool)
  | 4 => some ((0,false),false)
  | 5 => some ((0,false),true)
  | 6 => some ((1,false),false)
  | 7 => some ((1,false),true)
  | 8 => some ((2,false),false)
  | 9 => some ((2,false),true)
  | 10 => some ((0,true),true)
  | 11 => some ((0,true),false)
  | 12 => some ((1,true),true)
  | 13 => some ((1,true),false)
  | 14 => some ((2,true),true)
  | 15 => some ((2,true),false)
  | _ => none

def armSlot (t : Nat) : Point → Option (ArmID × Nat)
  | old n => (oldArm n).map (fun q => (q.1, if q.2 then 2*(6*t+1)+2 else 2*(6*t)+2))
  | aux k (.left i j) => some ((k,i), 2*j+1)
  | aux k (.right i j) => some ((k,i), 2*j+2)
  | _ => none

def arms (t : Nat) : Paths ArmID Point := ⟨fun _ => True, span t, along t, armSlot t⟩

def armGraph (t : Nat) := (arms t).add joins

theorem along_first (t : Nat) (a : ArmID) : along t a 0 = old (pole a.2) := rfl

theorem along_last (t : Nat) (a : ArmID) : along t a (span t) = old (farPole a.2) := by
  simp [along, span]

theorem along_left (t : Nat) (a : ArmID) {j : Nat} (hj : j < 6*t+2) :
    along t a (2*j+1) = label a.1 t (.left a.2 j) := by
  have ne : 2*j+1 ≠ span t := by unfold span; omega
  simp only [along, Nat.add_one_ne_zero, ↓reduceIte, ne, show (2*j+1)%2=1 by omega,
    show (2*j+1)/2=j by omega]

theorem along_right (t : Nat) (a : ArmID) (j : Nat) :
    along t a (2*j+2) = label a.1 t (.right a.2 j) := by
  have ne : 2*j+2 ≠ span t := by unfold span; omega
  simp only [along, show 2*j+2 ≠ 0 by omega, ↓reduceIte, ne, show (2*j+2)%2≠1 by omega,
    show (2*j+2-1)/2=j by omega]

theorem slot_right (t : Nat) (a : ArmID) (j : Nat) :
    armSlot t (label a.1 t (.right a.2 j)) = some (a,2*j+2) := by
  have num : ∀ k : Fin 3, ∀ i : Bool, oldArm (oldW k i) = some ((k,i),false) ∧
      oldArm (oldZ k i) = some ((k,i),true) := by decide +kernel
  obtain ⟨w,z⟩ := num a.1 a.2
  simp only [label]
  split
  · next e => simp only [armSlot, w, e, Option.map]; rfl
  · split
    · next e => simp only [armSlot, z, e, Option.map, ↓reduceIte]
    · rfl

theorem arm_fresh (t : Nat) : (arms t).Fresh joins := by
  constructor
  · intro x y he
    rcases he with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact ⟨rfl,rfl⟩
  · rintro ⟨k,i⟩ _
    change armSlot t (along t (k,i) 0) = none ∧ armSlot t (along t (k,i) (span t)) = none
    rw [along_last]
    cases i <;> exact ⟨rfl,rfl⟩
  · intro a _ j hz hj
    change j < span t at hj
    change armSlot t (along t a j) = some (a,j)
    unfold span at hj
    by_cases odd : j % 2 = 1
    · obtain ⟨n,hn,rfl⟩ : ∃ n, n < 6*t+2 ∧ j = 2*n+1 := ⟨j/2, by omega, by omega⟩
      rw [along_left t a hn]
      rfl
    · obtain ⟨n,hn,rfl⟩ : ∃ n, n < 6*t+2 ∧ j = 2*n+2 := ⟨(j-1)/2, by omega, by omega⟩
      rw [along_right t a n, slot_right]

theorem arm_far {g t : Nat} (hg : g ≤ 2*span t) (a : ArmID) :
    (arms t).Far g joins a := by
  let f : Point → Nat := fun v =>
    if v = old (pole a.2) ∨ v = old (farPole (!a.2)) then 0 else span t
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x
    change f x ≤ span t
    unfold f
    split <;> omega
  · intro x y he
    rcases he with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      cases e : a.2 <;> simp [UnitGap, f, pole, farPole, e]
  · change f (along t a 0) = 0
    simp [f, along_first]
  · change g ≤ span t + f (along t a (span t))
    rw [along_last]
    cases e : a.2 <;> simp [f, pole, farPole, e] <;> omega

theorem arms_safe {g t : Nat} (hg : g ≤ 2*span t) : Safe g (armGraph t) :=
  Paths.safe_add (joins_safe g) (arm_fresh t) (fun a _ => arm_far hg a)

end Multiplicidad.Montaje
