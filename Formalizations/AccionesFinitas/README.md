# Finite actions: recovering term operations

Lean 4 / Mathlib formalization accompanying the paper *Recovering the term operations of actions of elementary abelian groups needs 2p added points for odd p and five for p = 2. Lower bounds and classifications checked in Lean* (Carles Marín).

Module and declaration names are in Spanish, as cited by the paper.

## Paper results and declarations

| Paper | What Lean checks | Declarations |
|---|---|---|
| Theorem 3 | bijection with ker M, rank criterion, exact minimum | `Rango.unary`, `Rango.reconstructs_iff_rank`, `Reconstruccion.naturalEquiv`, `Reconstruccion.minimum` |
| Corollary 4 | discrepancies and count after deleting planes | `Independencia.any_discrepancies`, `Independencia.after_count` |
| Proposition 6 | equal frequencies, 16 and 32 natural rules | `Emparejados.matched`, `Emparejados.card_A`, `Emparejados.card_B`, `Emparejados.same_frequency` |
| Theorem 7 | classification of natural operations, uniqueness | `Aridades.natural_iff`, `Aridades.unique` |
| Proposition 8 | two copies and three copies | `Aridades.two_copies`, `Aridades.three_copies` |
| Theorem 9 | both minima (5; maximum 4 and total 7) | `CuatroEstados.minimum_five`, `CuatroYTres.minimum_seven` |
| Lemma 10 | upper bound, and the two projections and the erasing map suffice | `CuatroYTres.three_maps_suffice`, `CuatroYTres.upper`, `CuatroYTres.erase_needed` |
| Lemma 11 | the five-point action | `CincoEstados.five_states` |
| Lemma 12 | lower bound | `CuatroYTres.six`, `CuatroYTres.two_required` |
| Theorem 13 | classification and count | `Parejas.optimal_iff`, `TiposOptimos.classification` |
| Theorem 14 | classification of the five-point actions | `CincoOptimos.forced_fold`, `CincoOptimos.single_classification` |
| Theorem 15 | surjective arrows only: sizes 4, 7 and 6, one arrow never suffices, two suffice on six points, three are needed on the pair four and three | `Sobreyecciones.four_needed`, `Sobreyecciones.seven_needed`, `Sobreyecciones.six_points`, `Sobreyecciones.six_attained`, `Sobreyecciones.one_arrow_never`, `Sobreyecciones.two_arrows`, `Sobreyecciones.one_charged_arrow`, `SobreyeccionesCuatroTres.two_never`, `SobreyeccionesCuatroTres.three_attained` |
| After Theorem 15 | which of the eighteen arrows that touch the pair recover the terms, and the 128 minimal sets | `SobreyeccionesCuatroTres.recovers_iff`, `SobreyeccionesCuatroTres.minimal_iff`, `SobreyeccionesCuatroTres.count_three` |
| Theorem 16 | all equivariant arrows or only the surjective ones: the minimum is two, and three with added objects of at most four points | `FlechasLibres.one_never`, `FlechasLibres.two_never_small`, `FlechasLibres.minimum_arrows`, `FlechasLibres.minimum_small` |
| Proposition 17 | minimum number of planes, for every prime | `UnarioPrimo.minimum_number`, `UnarioPrimo.card_points` |
| Theorem 18 | odd prime: affine sums, two copies recover the terms, and the minimum 2p | `UnarioPrimo.base_iff`, `UnarioPrimo.recovers_two`, `UnarioPrimo.not_recovers`, `UnarioPrimo.minimum_single`, `UnarioPrimo.minimum_max`, `UnarioPrimo.minimum_total` |
| Theorem 19 | one added action of 2p points, on a complete base: it must be two copies of one action, and different characters give different classes | `UnarioPrimo.single_classification`, `UnarioPrimo.two_iso` |
| Theorem 20 | odd prime: two arrows recover the terms on two copies, one arrow never does | `UnarioPrimoFlechas.two_arrows`, `UnarioPrimoFlechas.one_arrow_never`, `UnarioPrimoFlechas.minimum_arrows` |
| Theorem 21 | the cyclic group of order four: eight points, and the classification of the actions of eight points | `CuatroCiclico.exists_large_four`, `CuatroCiclico.recovers_W`, `CuatroCiclico.classification_four` |
| Theorem 22 | cyclic group of order n at least three: two regular orbits recover the terms, and 2n is the least size of one added action exactly when n is a prime power | `CopiasPotenciaPrima.recovers_regular`, `CopiasPotenciaPrima.exists_large`, `CopiasPotenciaPrima.classification`, `CopiasPotenciaPrima.exists_smaller`, `CopiasPotenciaPrima.least_iff` |
| Theorem 23 | a fixed point and two copies of each quotient, for quotients of an abelian group that separate its points; 2a + 2b + 1 points for coprime a, b, and eleven for order six (the minimum for order six is not claimed) | `CopiasYPunto.recovers_fold`, `CopiasYPunto.card_fold`, `CopiasYPunto.recovers_coprime`, `CopiasYPunto.card_mix`, `CopiasYPunto.mix_lt`, `CopiasYPunto.recovers_six` |
| Proposition 24 | the sequent in every object of the catalogue and of both optimal extensions, and the size of the smallest countermodel | `Externo.every_object`, `Externo.smallest_countermodel`, `Externo.two_buttons_fails` |
| Lemma 25 | commutation with injections and six failures | `Terna.injection`, `Terna.six_failures` |
| Proposition 26 | in set models with the fifteen axioms (syntactic derivability is not claimed) | `Continuar.continue_iff_null`, `Reflejar.continuation_iff` |
| Proposition 27 | certificates, uniqueness and transport | `RespuestaLLM.certificate_or_two_solutions`, `RespuestaLLM.binary_split`, `RespuestaLLM.transport` |
| Definition 1 | natural operations and injections | `Naturalidad.allEquiv`, `Naturalidad.embeddingsEquiv` |

Proposition 5 (the Fano plane count) is not part of the Lean code. It is checked in Isabelle/HOL, theorem
`seven` of [`Isabelle/Fano_Seven`](../../Isabelle/Fano_Seven).

## Modules

| Module | Content |
|---|---|
| `Terna` | A ternary operation and its six failures |
| `Naturalidad` | Operations that survive a change of states in a finite action |
| `Reconstruccion` | How many two-bit quotients reconstruct an action from the one-bit readings |
| `Independencia` | What can be violated when one test is removed |
| `Aridades` | Unary reconstruction, odd sums and copies |
| `PanelMinimo` | Separating operations from common laws |
| `CincoEstados` | Two copies of a reading and a fixed state |
| `CuatroEstados` | The minimum size of an object excluding the ternary sum |
| `CuatroYTres` | Four states and three, with all maps between objects |
| `Externo` | The sequent accepted by the devices and failing on the regular action |
| `Parejas` | Classification of the extensions by four and three states |
| `TiposOptimos` | Number of classes of minimum extensions for binary actions |
| `CincoOptimos` | Classification of the optimal five-state additions |
| `SegmentosCerrados` | What the endpoints of an oriented segment forget |
| `Sierpinski` | One chain connecting Jost p. 267 and Caramello pp. 75, 126 and 131 |
| `Continuar` | The question that separates one turn from rest |
| `Reflejar` | Which information is preserved when segments are translated |
| `RespuestaLLM` | When an answer admits a certificate |
| `Rango` | The reconstruction criterion through the rank of the incidence matrix |
| `Emparejados` | Two designs of eleven rows with the same frequencies |
| `Sobreyecciones` | Surjective arrows only: sizes and number of arrows |
| `SobreyeccionesCuatroTres` | Which surjective arrows of the pair four and three recover the terms |
| `UnarioPrimo` | The minimum number of two-dimensional quotients, for every prime |
| `UnarioPrimoAridad` | Higher arity for odd primes: one more object of 2p points, and nothing smaller |
| `UnarioPrimoMinimos` | Odd primes: the two minima and the classification of the additions of 2p points |
| `CuatroCiclico` | The cyclic group of order four needs eight added points |
| `CopiasYPunto` | Two copies of each quotient and a fixed point: eleven points suffice for the cyclic group of order six |
| `CopiasPotenciaPrima` | Two regular orbits are the least addition exactly when the order is a prime power |
| `UnarioPrimoFlechas` | Odd primes: two arrows recover the terms and one does not |
| `FlechasLibres` | The least number of arrows when non-surjective arrows are admitted |

`SegmentosCerrados` and `Sierpinski` are the segment and Heyting-algebra controls used by the circle modules.

## Check

From the repository root:

    lake exe cache get
    lake build

No `sorry`, no `native_decide`. The axioms of the results are printed by `FormalizationsTest/Axioms.lean`; they are
among `propext`, `Classical.choice` and `Quot.sound`.

## Acknowledgement

I worked with an AI assistant.
