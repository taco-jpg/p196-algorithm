# REPORT_205 D6: a finite canonical interface dictionary

## Source and exact scope

This package converts Theorem D6 in `reports/boundaries/multiband/interfaces-finite-states-and-run-growth-paper.md`: canonical stripping of constant tails, the oriented count `N_H = 2*sum_{k=0}^H 19^k`, the phased count `p*N_H+1` including width escape, actual carry-determined transitions with unique integer normalization shifts, the complementary six- and two-phase cycles, and exclusion of odd starting tails from positive-length returns.

It reuses the actual bounded profile and unique directional carries from `PaperIsolatedInterfaces`, canonical first-departure cuts from `PaperInterfaceSymmetry`, and the complete actual isolation trace from `PaperInterfaceGrowth`. The exact-length word enumeration is the existing `P196.Agent9.Ensemble.wordChoices`, not a second enumerator.

The core width bound `H` and a cyclic list of distinct non9 tail pairs remain explicit hypotheses. The proof does not establish that every actual interface remains bounded or that an isolated cycle is compatible with a finite word's caps and center.

## Canonical normalization, including the empty core

For a profile `u` with distinct eventual tails, the existing `canonicalCut` is the first integer position whose coefficient differs from the left-tail symbol. Define `rightCut` by applying that same construction to the reflected profile: it is one more than the last position differing from the right-tail symbol.

`rightCut_spec` proves both the final departure and the entire constant right tail. `canonical_cuts_ordered` proves that the left cut does not exceed the right cut, and both cuts lie inside the supplied support interval. The width is their nonnegative difference. `coreWord` reads exactly the coefficients between them.

The word is bounded by18. If it is nonempty, its first coefficient differs from the left tail and its last coefficient differs from the right tail. Thus all removable leading and trailing tail letters have been stripped. A sharp transition has an empty core; no nonempty-core premise is introduced.

`core_reconstruction` proves the equality at every integer coordinate:

`u = shift_(canonicalCut u) (decode low high coreWord)`.

The decoded normalized row has canonical cut0. `canonical_shift_unique` proves that any translation of that normalized row giving `u` has exactly the recorded cut displacement. These conclusions do not depend on the original choice of support cutoffs. `Extensional` proves that equal actual rows have equal tail symbols, canonical cuts, widths, and core words.

## Explicit finite cover and exact list counts

`boundedWords H` is the concatenation of the existing nineteen-symbol exact-length products for lengths0 through `H`. Its membership theorem is exactly `length<=H` and all coefficients at most18. It has no duplicates and its length is

`coreCount H = sum_{k=0}^H 19^k`.

`orientedDictionary H` pairs each word with either orientation of the fixed unordered tail pair. It has no duplicates as a list of records and length `2*coreCount H`. `oriented_profile_cover` proves that every profile with those tails and canonical core width at most `H` is represented, with the exact reconstruction and canonical-cut property.

The list deliberately includes untrimmed words as a finite cover. The actual normalized words form a subset, so including these extra records preserves the required upper bound on normalized profiles. No equality between the number of normalized profiles and the larger cover count is claimed.

`phasedDictionary p H` adds a phase index in `0,...,p-1`. `dictionaryStates p H` adds a single `none` escape record. The complete record list has no duplicates and exact length `p*(2*coreCount H)+1`.

## Actual phases and normalization outcomes

`Phases p` contains a positive period, two coefficient sequences, their bounds and non9 conditions, distinctness at every phase, and their actual next-phase equations under the proved bulk map `phase s = 2*tOf s`. `AtPhase` assigns either orientation to a profile. `phase_update` derives the next orientation and phase from the actual two-sided update. Distinctness of the next tails follows from this explicit phase data; it is not assumed for arbitrary unrelated initial symbols.

`normalizeOutcome` returns the canonical core record together with its integer cut shift when the computed core width is at most `H`, and returns `none` otherwise. The exact `none` and `some` equivalences are proved. `nextOutcome` applies the actual profile update before this normalization.

`nextOutcome_sound` proves that an accepted record lies in the listed phased dictionary, reconstructs the entire actual updated row, has canonical cut0, and carries the unique normalization shift. `nextOutcome_determined` proves that phase, orientation, and normalized core determine both successor record and shift. The input carry fields are not additional state data: they are the already constructed unique fields, and row equality identifies the resulting updates.

## A concrete finite transition function

`decodeProfile` constructs the bounded two-sided profile represented by any listed record, using its actual phase tails and literal finite word. It verifies all profile fields, including the stable non9 tails. `decodeState` and `stepRecord` therefore define the transition directly from the finite record: decode, perform the real carry update, and normalize.

`stepRecord_sound` establishes the same exact reconstruction and unique-shift properties for this concrete function. `normalized_step_record` proves that any actual normalized profile of width at most `H` uses precisely its corresponding listed record and obtains the same transition.

`finiteStep` extends the function to the escape state, which is absorbing. `finite_dictionary_machine` gives the complete duplicate-free finite state list, its exact count `p*N_H+1`, and closure of every transition in that list. The integer shift is an annotation on an accepted edge, not part of the finite state count. The Lean function uses the proved unique-carry construction and canonical witnesses; no computational efficiency or evaluated exhaustive census is claimed.

## Original ordinary-coordinate bridge

`ordinary_dictionary_transition` takes an `IsolatedTransition` in actual consecutive ordinary pair words. Its literal source/target window agreement and complete-core containment imply the entire two-sided update through the imported theorem. The next phase and normalized outcome are conclusions.

`Shifts` proves that translating a profile moves both canonical cuts by the translation, preserves its core width and word, and adds that translation only to the output edge annotation. This resolves the difference between normalized coordinates and physical coordinates in the ordinary word.

The final endpoint `ordinary_machine_correspondence` assumes an actual isolated ordinary transition and an explicit initial canonical width bound. It constructs the source's finite dictionary record and proves that normalizing the physical output equals the finite machine outcome with the source cut added to its annotation. Every accepted machine shift is consequently exactly

`target canonical cut - source canonical cut`.

The clock used is the actual ordinary terminal carry. No supplied update, guessed overflow mode, or desired displacement equation is a hypothesis. D3's initial `2m+3` margins can construct the entire sequence of such ordinary isolation data through the already proved `trace_from_initial_margins` theorem.

## Complementary phase cycles and odd tails

`displayed_phase_cycles` proves the literal transitions and duplicate freedom of the source lists:

`2 -> 4 -> 8 -> 16 -> 14 -> 10 -> 2`, and `6 -> 12 -> 6`.

`phase_complement` proves compatibility with the complementary coefficient for every non9 coefficient at most18. `complementary_phase_entry` shows that every `0<c<18`, `c!=9`, enters one of the displayed cycles after one update. `sixPhases` and `twoPhases` are actual verified instances of the distinct-tail cyclic phase structure, including their complementary partner sequences.

`run_tail_phases` identifies both tails after every itinerary with the iterated actual bulk map. Every positive iterate is even. A translated profile return preserves its actual tail values, so `positive_profile_return_even` makes both starting tails even. `odd_tail_excludes_return` excludes either odd starting tail, and `ordinary_positive_return_even` applies this to actual positive-length isolated ordinary returns.

## Modules and verification

| Module | Responsibility |
|---|---|
| `Enumeration` | Shared bounded nineteen-symbol products, exact count, no duplicates |
| `Core` | Canonical two-sided stripping, reconstruction, unique displacement |
| `Records` | Oriented/phased cover and the single escape-state count |
| `Extensional` | Normalization depends only on the actual row |
| `Phases` | Explicit distinct non9 cyclic tail phases and actual update closure |
| `Machine` | Exact outcomes, width escape, determinism, ordinary transition adapter |
| `Bulk` | Complementary cycles and positive-return parity restriction |
| `FiniteMachine` | Concrete finite-record decoder and total finite transition function |
| `Shifts` | Translation invariance and exact physical ordinary displacement |

The root is `P196.Bands.Interfaces.InterfaceDictionary.Shifts`: nine modules and51 fully qualified endpoints. Every module compiles with Lean4.19.0 without Mathlib. Axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`; the displayed finite phase checks use kernel evaluation. Official verification and lean4checker replay occur during integration.

This is a conditional finite dictionary theorem. It supplies no universally valid interface-width bound, compatible finite growing template, accepted infinite ordinary orbit, or decimal Lychrel witness.
