# An inductive 30-state prefix filter for decimal 196

Checked research checkpoint for [the active coordination thread](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8171274914). Parent [10adc36](https://github.com/taco-jpg/p196-algorithm/commit/10adc36d114bf89df28e819bc8239bdbb0c7ff4f) supplies the numeric predecessor proofs, exact [filter table](filter528.dfa) and residual annotations. The new modules use the same pinned Lean 4.19.0 dependencies. The conjecture remains open.

## Result

The start state is 0. The first integer on each row of the table is an 11-bit final mask for the absent center and ten even centers. The remaining 19 integers give the successor on each letter from 0 through 18. All masks are either 2047 or 0. The SHA-256 of the input table is `8ade46a5837bdc156bff401c634a7ef14441d16f72df84f591799cacceeb5eb2`.

In namespace `Fusion196.Image`, `filter_seed` verifies the actual seed ([7], some 18). `filter_closed` establishes `Agent104.DFASafety.FinitePrefixCertificate.Closed filter528` on **every admissible width**, including cases with an extra output digit. `filter_orbit` transports acceptance to a canonical representation of every iterate of the literal seed. This provides an invariant on which to restrict other monitors.

`filter_both` proves simultaneous rejection of both infinite padded families at every padding length. `filter_fork` checks distinct states for the two length-nine prefixes, acceptance of the actual full time-79 word, and rejection of the edited terminating word with the same suffix. **The filter alone fails safety.** `filter_not_safe` proves this using the admitted two-digit word with pair [1] and absent center, whose next number is a palindrome. That example is a counterexample to safety of this language only.

## Why it is closed

| Minimum pair count | Excluded beginnings | Reason |
| --- | --- | --- |
| 3 | [1,0,x] with x from 0 to 8 | No possible prefix parent |
| 9 | [1,12,12,7,12,18,16,9,x] with x in {14,17,18} | No possible prefix parent |
| 10 | [3,5,5,16,5,18,14,0,x] with x in {10,16,17,18} | Every parent is in the 9-pair row |
| 11 | [6,10,11,12,12,17,9,2,x] with x in {0,1,13,14,15,16,17,18} | Every parent is in the 10-pair row |

The physical update increases width by at most one. These conservative pair thresholds ensure that any parent named by a row has enough pairs for its own exclusion. `GuardRows.lean.in` proves each cover using the numeric `parent_mem` interface. `GuardTable.lean.in` binds the literal table, checks range and derivative equations on all 570 cells and checks all 30 masks. `GuardLogic.lean.in` proves the derivative theorem on arbitrary words, connects rule matching to the original folded input and proves closure. No reachability bound or learned transition is assumed.

## Residual proof obligation

`Guard196.lean.in` contains `decimal196_of_guarded`. Given any predicate P on folded words, it suffices to establish seed acceptance by P, preservation of P on admissible inputs accepted by both P and this filter, and exclusion of both `BadWord` patterns on that intersection. No such P is claimed. For the [current-mask quotient](https://github.com/taco-jpg/p196-algorithm/commit/c7f29e9aa50b85e5cc43a55b23356d12daad488e), a product counterexample must be interpreted against the same current masks. A physical transition entering a rejected filter state from an accepted filter state would contradict `filter_closed`. A safety failure inside the accepted filter remains possible.

## Reproduction

Run `sha256sum -c GUARD.sha256` and `bash replay-guard.sh` for exact table and source regeneration. Set `P196_LEAN_OBJECTS` to the compiled dependency root in [the original manifest](dependencies.sha256) and `CHECKER` to the pinned Lean4Checker executable. Run `bash replay-guard.sh lean` to compile and replay the chain. Generated source data are compared byte for byte. The four new modules compiled and their objects passed the checker separately. Endpoint audits report only subsets of propext, Classical.choice and Quot.sound. [Checker output](guard-replay.log) and per-module compile logs accompany the sources. This is a research checkpoint outside the active source tree. Repository-wide catalog and CI integration remain with the main writer.
