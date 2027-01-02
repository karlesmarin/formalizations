# Essays on observation: what finite tests can settle

Lean 4 / Mathlib formalization of the results of essays I and II on observation (Carles Marín).

Module and declaration names are partly in Spanish, as cited by the essays.

## Essay results and declarations

| Essay | Statement | Declarations |
|---|---|---|
| I, testing horizon | machines with `n` and `m` states agree on all tests if they agree up to length `n + m - 2`; every pair of sizes has a tight example | `Horizonte.test_iff`, `HorizonteGeneral.sharp_general` (sizes `n + 1`, `m + 1`) |
| I, smallest design | in dimension `r` the fewest two-bit tasks is `2 ^ r - 1 - r` | `Reconstruccion.minimum` (in [`AccionesFinitas`](../AccionesFinitas)) |
| I, four of seven | of the 35 choices, the 7 that miss a point admit 16 rules each, the other 28 exactly the 8 translations | `Siete.four_of_seven`, `Siete.lines_complete`, `Siete.missed_not_reconstructs` |
| II, reset | `n - c` additional trials suffice; some boxes need them all | `OrigenMoore.reinicios`, `OrigenMoore.ajustada`, `OrigenMoore.ajustada_adaptativa` |
| II, criterion | with `k` halvings, equal responses exactly for equal residues modulo `2 ^ (k + 1)` | `Mitades.experiment` |
| II, memory | `2 ^ (k + 1)` states are needed and suffice, and their square with reset | `MemoriaMitades.exact_memory` |
| II, kinds of questions | finite, decidable, affirmable and measurable questions form a strict chain; a strategy exists exactly for locally constant questions | `Observaciones.strict_chain`, `Observaciones.policy_iff` |
| II, guarantee and possibility | finite guarantees give the interior and finite possibilities the closure; the complete profile determines the number | `Garantias.finite_guarantee`, `Garantias.every_prefix`, `Garantias.singleton_gap` |
| II, programs that stop | a computable policy exists exactly for computable questions with a computable modulus | `PoliticasEfectivas.characterization`, `PoliticasEfectivas.no_extra` |
| II, the two conditions | they are independent, and questions of different computability can need the same prefixes | `ModuloLocal.first_example`, `ModuloLocal.second_example`, `ModuloLocal.same_requirements` |

The count of the four-of-seven design is also checked in Isabelle/HOL, theorem `seven` of
[`Isabelle/Fano_Seven`](../../Isabelle/Fano_Seven).

## Check

From the repository root:

    lake exe cache get
    lake build

No `sorry`, no `native_decide`. The axioms of the results are printed by `FormalizationsTest/Axioms.lean`; they are
among `propext`, `Classical.choice` and `Quot.sound`.

## Acknowledgement

I worked with an AI assistant.
