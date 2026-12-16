/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuentaMascaras

/-!
# Validez de la búsqueda finita de coberturas

Cada celda contiene una máscara de puntos y una máscara de alternativas
permitidas cuando la primera contiene todos los puntos observados.
Si el conjunto observado tiene al menos dieciséis puntos y se acepta
la búsqueda de profundidad acotada, una alternativa satisface las
restricciones de todas las celdas aplicables. La poda solo descarta
intersecciones pequeñas o restricciones ya satisfechas. La corrección
no necesita suponer que la búsqueda acepte todos los casos verdaderos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Verificador por indicadores de los 32 puntos del cubo. Se separa la corrección del cálculo de cada tabla.

## Main results

* `narrow_sound`: Validez de la poda por tamaño y por inclusión.
* `choices_sound`: Corrección de la distinción por primera celda aplicable.
* `search_sound`: Una respuesta positiva certifica una alternativa común.
-/

@[expose] public section

namespace Multiplicidad.Mascaras

abbrev Cell := Nat × Nat

def common : List Cell → Nat
 | [] => 4294967295
 | e::tail => e.2 &&& common tail

def choices (P : Cell → List Cell → Bool) : List Cell → Bool
 | [] => true
 | e::tail => P e tail && choices P tail

def narrow (H W : Nat) (C : List Cell) : List Cell :=
 C.filter fun e => (W &&& e.2) != W && decide (16 ≤ population (H &&& e.1))

def search : Nat → Nat → Nat → List Cell → Bool
 | 0, _,W,C => (W &&& common C) != 0
 | fuel+1,H,W,C =>
   ((W &&& common C) != 0) || (W != 0 &&
     choices (fun e T =>
       let h := H &&& e.1
       let w := W &&& e.2
       search fuel h w (narrow h w T)) C)

def Certifies (S : Finset (Fin 32)) (W : Nat) (C : List Cell) : Prop :=
  ∃ i : Nat, W.testBit i = true ∧ ∀ e ∈ C, Inside S e.1 → e.2.testBit i = true

variable {S : Finset (Fin 32)} {C : List Cell} {H W : Nat}

theorem bit_exists (ne : W ≠ 0) : ∃ i, W.testBit i = true := by
  by_contra neg
  apply ne
  apply Nat.eq_of_testBit_eq
  intro i
  have off : W.testBit i ≠ true := fun hi => neg ⟨i,hi⟩
  simpa using off

theorem common_sound (h : W &&& common C ≠ 0) : Certifies S W C := by
  obtain ⟨i,hi⟩ := bit_exists h
  rw [Nat.testBit_and,Bool.and_eq_true] at hi
  refine ⟨i,hi.1,?_⟩
  have good := hi.2
  clear h hi
  induction C with
  | nil => simp
  | cons e tail ih =>
    rw [common,Nat.testBit_and,Bool.and_eq_true] at good
    intro x hx a
    rcases List.mem_cons.mp hx with rfl|b
    · exact good.1
    · exact ih good.2 x b a

theorem inside_and (h : Inside S H) (w : Inside S W) : Inside S (H &&& W) := by
  intro x hx
  rw [Nat.testBit_and,Bool.and_eq_true]
  exact ⟨h x hx,w x hx⟩

theorem narrow_sound (card : 16 ≤ S.card) (h : Inside S H)
    (ok : Certifies S W (narrow H W C)) : Certifies S W C := by
  obtain ⟨i,hi,rest⟩ := ok
  refine ⟨i,hi,fun e he used => ?_⟩
  by_cases eq : W &&& e.2 = W
  · have z := congrArg (fun m => Nat.testBit m i) eq
    simpa [hi] using z
  · apply rest e _ used
    have big := card.trans (population_bound (inside_and h used))
    exact List.mem_filter.mpr ⟨he,by simp [eq,big]⟩

theorem choices_sound (P : Cell → List Cell → Bool) (ne : W ≠ 0)
    (branch : ∀ e T, P e T = true → Inside S e.1 → Certifies S (W &&& e.2) T)
    (ok : choices P C = true) : Certifies S W C := by
  induction C with
  | nil =>
    obtain ⟨i,hi⟩ := bit_exists ne
    exact ⟨i,hi,by simp⟩
  | cons e tail ih =>
    rw [choices,Bool.and_eq_true] at ok
    by_cases h : Inside S e.1
    · obtain ⟨i,hi,rest⟩ := branch e tail ok.1 h
      rw [Nat.testBit_and,Bool.and_eq_true] at hi
      refine ⟨i,hi.1,?_⟩
      intro x hx used
      rcases List.mem_cons.mp hx with rfl|b
      · exact hi.2
      · exact rest x b used
    · obtain ⟨i,hi,rest⟩ := ih ok.2
      refine ⟨i,hi,?_⟩
      intro x hx used
      rcases List.mem_cons.mp hx with rfl|b
      · exact False.elim (h used)
      · exact rest x b used

theorem search_sound {fuel : Nat} (card : 16 ≤ S.card) (h : Inside S H)
    (ok : search fuel H W C = true) : Certifies S W C := by
  induction fuel generalizing H W C with
  | zero =>
    rw [search,bne_iff_ne] at ok
    exact common_sound ok
  | succ fuel ih =>
    rw [search,Bool.or_eq_true] at ok
    rcases ok with yes|yes
    · exact common_sound (bne_iff_ne.mp yes)
    rw [Bool.and_eq_true,bne_iff_ne] at yes
    refine choices_sound _ yes.1 ?_ yes.2
    intro e T pass used
    exact narrow_sound card (inside_and h used) (ih (inside_and h used) pass)

end Multiplicidad.Mascaras
