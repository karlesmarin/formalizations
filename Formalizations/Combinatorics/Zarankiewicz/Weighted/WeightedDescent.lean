/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, Claude (AI assistant)
-/
module


/-!
# Descent: deleting squares from an irreducible sum

An abstract form of the descent step: a list of forms is evaluated additively through `square`, and
it is irreducible when no list with the same evaluation is shorter. Removing the first square, or
any prefix of squares, from an irreducible list leaves an irreducible list. In the application the
forms are weighted bilinear forms and `square f` is the square of `f`; the combinatorial conditions
on the display (the deleted two-edges keep the one-edges and the star-forest condition) are not
formalised here.

## Main results

* `WeightedDescent.irreducible_tail`: removing the first square of an irreducible list leaves it irreducible
* `WeightedDescent.irreducible_drop_many`: removing any prefix of squares from an irreducible list leaves it irreducible

## References

* C. Marín, *Weighted displays in the 5×4 second-order Zarankiewicz problem*, Zenodo (2026), doi:10.5281/zenodo.24889243.
-/

@[expose] public section

namespace WeightedDescent

variable {Form Poly : Type}

/-- Additive evaluation of a list of forms; in the application, `square f` is the square of a weighted
bilinear form. -/
def displayed (plus : Poly → Poly → Poly) (zero : Poly)
    (square : Form → Poly) : List Form → Poly
  | [] => zero
  | f :: fs => plus (square f) (displayed plus zero square fs)

/-- A display is irreducible when it has minimal length among all lists of forms with the same
evaluation. -/
def Irreducible (plus : Poly → Poly → Poly) (zero : Poly)
    (square : Form → Poly) (fs : List Form) : Prop :=
  ∀ gs : List Form,
    displayed plus zero square gs = displayed plus zero square fs →
    fs.length ≤ gs.length

/-- Removing the first square of an irreducible display leaves an irreducible display. -/
theorem irreducible_tail (plus : Poly → Poly → Poly) (zero : Poly)
    (square : Form → Poly) (f : Form) (fs : List Form)
    (h : Irreducible plus zero square (f :: fs)) :
    Irreducible plus zero square fs := by
  intro gs hgs
  have heq : displayed plus zero square (f :: gs) =
      displayed plus zero square (f :: fs) := by
    simp only [displayed]
    exact congrArg (plus (square f)) hgs
  have hlen := h (f :: gs) heq
  simpa using hlen

/-- Deleting complete squares from an irreducible display leaves an irreducible display. -/
theorem irreducible_drop_many (plus : Poly → Poly → Poly) (zero : Poly)
    (square : Form → Poly) (pre suffix : List Form)
    (h : Irreducible plus zero square (pre ++ suffix)) :
    Irreducible plus zero square suffix := by
  induction pre with
  | nil => simpa using h
  | cons f rest ih =>
      apply ih
      simpa only [List.cons_append] using
        (irreducible_tail plus zero square f (rest ++ suffix) h)

-- Control: without minimality the descent would be false (a single zero square is not irreducible).
example : ¬ Irreducible Nat.add 0 (fun _ : Unit => 0) [()] := by
  intro h
  have hlen := h [] (by decide)
  simp at hlen

end WeightedDescent
