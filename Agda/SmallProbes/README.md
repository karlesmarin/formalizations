# Small probes: no chosen logical codes for predicates on a universe

Agda formalization accompanying the paper *The predicates on a universe have no small copy without resizing:
small probes and chosen logical codes* (Carles Marín, 2027).

## The question

Bezem, Coquand, Dybjer and Escardó, *There are more groups in the next universe* (arXiv:2612.44753v1),
ask in Question 10.5 whether the type `U → Ω U` of predicates on a universe has a copy in `U`. Their
Proposition 4.17 answers no, assuming propositional truncations and propositional resizing, and they write
that they do not know whether resizing can be removed. In the Agda companion of their paper
(TypeTopology, `Groups.MoreGroupsArticle`) the question is the type

    Question-10-5 𝓤 = (𝓤 ̇ → Ω 𝓤) is 𝓤 small

## The answer

No, without resizing, without truncations and without univalence. In Martin-Löf type theory with W-types and
function extensionality for small dependent functions, there is no `A : U` with maps
`dec : A → (U → Ω U)` and `enc : (U → Ω U) → A` such that `dec (enc F) X` and `F X` are logically
equivalent for all `F` and `X` (`Probes.no-logical-copy`). A copy gives such maps, so this negates
`Question-10-5` under function extensionality (`ProbeConsequences.no-retract`, `no-copy`).

## The idea

It is the argument of Burali-Forti and of Coquand's paradox of trees, run on codes: every code that names a
small type is accessible; the sum `total` of the ranks of all accessible codes is small, so it has an
accessible name; but the rank of that name lies below `total`. The difficulty is that "the code `a` names
`Y`" quantifies over the whole universe, so accessibility would not be small. Three devices fix this:

* **probes**: a W-type in `U` whose denotations are all the types the recursion inspects; naming is only
  tested on probes, and becomes a small type (`Probes.Proof.Probe`, `Names`);
* **labels**: codes of constant predicates give small labels for the one relation used
  (`Proof.no-codes`);
* **squash**: the impredicative encoding of truncation with targets restricted to accessibility, which is a
  proposition by small function extensionality (`Proof.Squash`, `Trees.Access.acc-prop`).

The paper explains each step; every numbered statement names its Agda declaration and line.

## Files

| File | Content |
|---|---|
| `Base.agda` | vocabulary: propositions, `Ω`, `Pred`, small function extensionality |
| `Probes.agda` | trees, accessibility, the diagonal (`Trees.Argument`), the probes, `no-logical-copy` |
| `SmallTests.agda` | two small families fixed before any code (Theorem 2 of the paper) |
| `ProbeConsequences.agda` | copy and retract forms; double-negation shift; diagonal collision |
| `DNSProducts.agda` | double-negation shift over `A` and over `A × A` |
| `Surjective.agda`, `FromResizing.agda`, `Coverage.agda`, `EffectiveNames.agda`, `LocalWISC.agda`, `EdgeResizing.agda` | decoders that are only (double-negation or merely) surjective, under further hypotheses |
| `MoreStructures.agda` | no small magma with a copy of the meet of predicates |
| `Lawvere.agda`, `RelationalLawvere.agda` | relational Lawvere fixed point theorems, with and without a reader |
| `Enunciados.agda` | a selection of the statements of Sections 2, 3 and 5 restated in full |
| `PredSet.agda` | the predicates form a set with no copy in `U` (function extensionality at `U` and at the next universe, propositional extensionality). That they form a set, and that `Ω` is a retract of them, is reproved here and is already in TypeTopology |

Only `Agda.Primitive`, `Agda.Builtin.Equality` and `Agda.Builtin.Sigma` are imported. Every file starts with
`{-# OPTIONS --safe --without-K #-}`; there are no postulates.

## How to check

With Docker, from this directory:

    docker build -t agda:2.6.4.3 .
    docker run --rm --network none -v "$PWD:/src:ro" agda:2.6.4.3 sh /src/comprobar.sh

The script checks the Agda version, rejects postulates, other pragmas and other imports, type-checks the 16
files in a clean copy, and then type-checks 21 sabotaged copies, each of which must fail with code 42, with
the error located in the sabotaged copy and with an expected message. The last line must be
`=== fallos: 0`.

Without Docker, with Agda 2.6.4.3, these five files import all 16:

    for f in Enunciados SmallTests DNSProducts RelationalLawvere PredSet
    do
      agda --safe --without-K "$f.agda" || exit 1
    done

This checks the 16 files; the 21 sabotaged copies need `comprobar.sh`.

## Acknowledgement

I worked with an AI assistant.
