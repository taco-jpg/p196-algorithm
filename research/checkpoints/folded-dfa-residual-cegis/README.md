# Learning terminal tests from failed decimal 196 tables

**Open.** No passing original DFA has been found. This checkpoint contains two reproducible searches, their decimal counterexamples and conditional proof modules. The searches do not quantify over arbitrary transition tables. They give no new general state lower bound or verdict about the trajectory of 196.

The [original checker](../../../lean/P196/FoldedDFAMonitor/Actual196Certificate.lean) still requires a deterministic one-hot table, safety rows, all closure rows and the literal seed. All work here is separate from the active registry. The input baseline is `2243e27cd9d8ec477c9c900cb7fc1a2daecdb008`.

## What failed

| Construction | Saved outcomes | Scope |
| --- | ---: | --- |
| [Unrestricted completion](traces.txt) | 1,023 failures at sizes 2 through 1,024 | 11,344 physical edges in cell paths with at most 39 substituted words. Initial actual times range through 109. |
| [Long inputs](late.txt) | 191 failures at sizes 2 through 192 | 402 physical edges, each with [explicit repeatable segments](pumps.txt). Each substituted source has at least 15 pairs. |
| Reverse search on the long-input tables | 193,490 table and terminal-cell pairs, 12,262 immediately forbidden | Every four-pair destination is covered. Covered states are closed under all 19 letters. Each selected route reaches a forbidden cell in at most five physical edges. |
| Exact length on the same 191 tables | 193,490 cells again | Single-letter loops suffice for a representative at every requested pair count from 11 onward. The rank therefore also handles arbitrary pair-count-dependent terminal masks on these tables. |
| [Synchronous products](products.json) | Two further failures at nominal sizes 8,640 and 46,080 | Each combines one final learned table with the archived [45-state transition function](../folded-dfa-196-fusion/shortest-terminal-paths/models/k45p72/000.json). No reachable-state minimization is assumed. |

Counts in different rows can refer to the same table. The first two searches both start with the same two-state table. Only a true orbit input at the recorded time is forced by seed acceptance and closure. Substituted inputs are legal witnesses at the same terminal cell. A terminating substituted input need not lie on the actual orbit.

## Discrimination tree

The alphabet is `a` through `s` for pair sums 0 through 18 read from the exterior. Final slot `A` means no center. Slots `B` through `K` denote center coefficients 0,2,…,18. The seed is `hK`.

Each [trace](traces.txt) line gives an actual time and a nonempty list of substitutions, followed by `| q x target tail h`. The input of the first substitution is the actual word at that time. At each subsequent substitution it is the folded successor of the preceding substitute. Both sides must have identical state and center. The last substituted word has a palindromic next sum. A path rules out every mask for that transition table. The same format is used for [late traces](late.txt).

State zero is reserved for the empty prefix. Letter zero loops there, which is irrelevant to legal nonempty pair inputs. All other initial letters and all transitions from the initial nonempty leaf lead to leaf 1 with representative `b`. At any later step the probe asks whether a palindrome is reached in the next h additions on the representative followed by the indicated tail. At the selected switch h equals the remaining number of substituted words including that switch. This changing horizon permits telescoping across a real edge even when the two neighboring switches need different tests.

On one side of the disagreement, replacing the extended representative of q on x by the representative of its target changes the answer. Split the target leaf by this probe. Keep the old label on its original answer and use the next new state on the other answer. Assign each transition by classifying its source representative extended by that letter. Each file's last line describes the failure of the last tested table and the split for the next query. Probes guide synthesis. Any eventual positive result must still pass the original checker.

## Reachability and pumping

[The search](search.cjs) reconstructs the original carry graph, including both initial overflow states, absent centers and the extra pair on odd growth. Its 46 states, 872 edges and 251 terminals are compared entry by entry with [the literal Lean rows](../../../lean/P196/Agent107FoldedTransducer/Agent107TransducerTablesData.lean). The ordinary pass starts at actual indices 0 through 126, reuses concrete edges, then expands at most 30,000 synchronized product nodes per table. The node count recorded in a successful negative search includes newly discovered nodes waiting to be expanded.

The late pass starts at indices 64 through 190. It computes the accessible product with at most 4,096 vertices, repeatedly removes indegree-zero vertices and traces backwards to a cycle. A surviving vertex supplies a prefix, nonempty loop and suffix. Each [pump](pumps.txt) is recorded as `prefix.loop.suffix`. A truncated graph can supply valid negative witnesses. It cannot establish complete closure. In the full reverse replay 142 of the 191 product graphs were truncated. The cap for the reverse checks is 4,096 through table 145 and 12,288 thereafter. All declared coverage is checked separately.

[The verifier](verify.cjs) reconstructs transitions using a list of split rules per old leaf. It realizes each word by a decimal integer, performs reverse-and-add with BigInt and compares the resulting pair sums. The reverse audit checks a witness for every counted cell. On an edge it compares both input and output state and the full physical carry context at both cuts. At the final witness it checks the forbidden pattern and the literal next palindrome. Every nonterminal edge must descend to a previously checked cell of rank one less. A separate traversal checks four-pair entry and closure of the covered state set.

The exact-length check retains only vertices downstream of one-letter self-loops. A base witness `p x s` then extends to `p x^r s` for every r ≥ 1, retaining the same terminal cell and physical output cell, or the same forbidden pattern. The decimal digit width cannot decrease. Starting at any requested length above the largest base length, these routes permit a switch of exactly that length at every rank. The algorithm-to-proof connection for the bulk data is external. The Lean modules below verify the mathematical implications with explicit hypotheses.

## The 46,080-state example

The numbering is `45 * learnedState + archiveState`. One exact-length failure has two switches.

| Actual or updated input | Substitute | Pairs | Common state |
| --- | --- | ---: | ---: |
| `qqglbdjendnjnjeK` at time 64 | `llllllllllllmgaK` | 15 | 10,499 |
| `ceeeeeeeeeeefjgjA` | `bbbbbbbbbbbbbegfA` | 16 | 10,799 |

The last substitute produces the palindrome `11111111111114655641111111111111`. The intermediate input is the true update of the first substitute. The [product replayer](products.cjs) compares the 37 required transition entries and the four words with the [proof input](drafts/01/ProductCut.lean.txt). The two-switch contradiction uses only these entries. Behavior on every other transition can vary.

The unrestricted product pass used indices 0 through 190 and up to 16,000 expanded vertices. The wide pass used at least 15 pairs and indices 64 through 190. At 46,080 states the latter was inconclusive under 16,000 and 65,536 discovered vertices. Prioritizing the 18 constant-letter rays from both initial carries before the remaining breadth-first expansion found a failure at 16,000. Separate exact-length trials used a repeated positive first letter and every three-letter tail, checking a possible low alias on the next step. The 8,640-state product had no witness in that screen through time 190 or in the reverse-indexed four-letter screen through time 94. These runs remain in the data with their bounds. The 46,080-state product failed at time 64 on the 73,037th three-tail test.

## Additional arithmetic registers

The [arithmetic search](charged.cjs) gives the outside-in pair word two more registers. The first adds each letter modulo 9. The second alternates addition and subtraction modulo 11, starting with addition. One parity bit suffices to update the second register. The nominal state space of the larger product is now 46,080 × 9 × 11 × 2 = 9,123,840. Only the needed transitions are evaluated.

| Input | Substitute | Length in pairs | Sums | Alternating sums | Base state |
| --- | --- | ---: | ---: | ---: | ---: |
| `qqglbdjendnjnjeK` | `mmmmmmmmmmkjmpaK` | 15 | 130 and 166 | 20 and −2 | 10,499 |
| `dgggggggggebdjgjA` | `bbbbbbbbbbbcfedbA` | 16 | 89 and 26 | −9 and 2 | 46,034 |

The second input follows from the first substitute by one addition. The second substitute produces `11111111111254311345211111111111`. Both registers agree at both switches. The [proof input](drafts/01/ChargedCut.lean.txt) names only 45 base transitions and reuses the actual time-64 result. A mask may also use the exact pair count.

For each positive first letter the source screen repeats it and tries a five-letter tail. It filters the last two letters by solving both residue conditions through a finite lookup of their 361 possibilities. Matching terminal states are followed by one real update. The low screen tests repeated heads from 1 through 9 followed by all five-letter tails in 0 through 9, at the same or next pair count. For the larger product at time 64 the search examined 450,142 residue-compatible sources, retaining 13,207 at the required state. The first matching low input was number 925,432. For the smaller product the same five-tail screen at times 64 through 70 and a six-tail screen at time 64 found no witness. These incomplete searches are kept in [the records](charged.json).

### An extra switch for the smaller product

A three-switch search closes the screen left unresolved by the direct two-switch trials. The base table has 8,640 states. Its product with the two registers and parity has nominal size 1,710,720. As above, each substitution preserves exact length, center, state and both residues.

| Input | Substitute | Sums | Alternating sums | Base state |
| --- | --- | ---: | ---: | ---: |
| `qqglbdjendnjnjeK` | `llllllllllrcasbK` | 130 and 148 | 20 and −2 | 284 |
| `ceeeeeeeeekkcjkkA` | `ddddddddddddklnkA` | 89 and 80 | −9 and 2 | 102 |
| `ggggggggggghbeicA` | `bbbbbbbbbbbaaeciA` | 88 and 25 | 2 and −9 | 1,240 |

The search reused the five-tail test at time 64, with 450,142 candidate sources and 19,522 matching the state. After one addition it kept a representative for each of 355 retained length, state and residue combinations. The center was read from that representative. It interpolated a 16-pair word with a repeated positive first letter followed by all four-letter tails. There were 19,006 matches, giving 1,546 retained combinations after the second addition. The 429th tested low prefix completed the contradiction. The palindrome is `11111111111004288240011111111111`. The [sparse proof input](drafts/01/LateChargedCut.lean.txt) lists 63 base transitions.

## Replay and continuation

Run from this directory in the repository using a recent Node.js with BigInt. No package installation is needed.

```sh
node verify.cjs
node verify.cjs --cover
node verify.cjs --exact-length
node verify.cjs --regenerate
node products.cjs
node products.cjs --regenerate
node charged.cjs
node charged.cjs --regenerate
```

The first command independently replays the saved paths and checks the literal graph. The next two audit all selected reverse witnesses. Regeneration runs the discovery procedures again and compares to the saved files. [Execution records](evidence/computation.json) report the actual hosted V8 calls, which invoked the same exported entry points with repository contents in memory.

To resume the unrestricted search at the next table use `node verify.cjs --resume full 1025 30000`. For the long-input family use `node verify.cjs --resume late 193 4096`. The last argument caps the product. The command emits new traces without editing saved data. If a product is incomplete, the transition rows are returned with that status. A prospective completion prints its rows and masks. For the late variant the layer at 15 pairs and the literal earlier prefix still have to be assembled. Neither an incomplete product nor a prospective completion is an accepted Boolean certificate.

## Verification scope

[ResidualSplit](drafts/ResidualSplit.lean.txt) verifies that a failed trace rules out acceptance and yields either a bounded real hit or a right-residual discrepancy on one of its own switches. [CofinalCover](drafts/01/CofinalCover.lean.txt) excludes unbounded acceptance for a covered table with arbitrary finite prefix exceptions. [ExactLength](drafts/01/ExactLength.lean.txt) supplies the minimum-rank escape condition and a conditional exclusion for arbitrary exact-length masks. These are helper results.

The exact source pins are the intake lines in the logs. The [initial shared run](evidence/162231992304.log) stopped before this work on a dependency memory limit. [The second](evidence/162233171834.log) compiled and replayed ResidualSplit. [The third](evidence/162235544327.log) compiled, independently replayed and audited ResidualSplit and CofinalCover, with 3 and 5 endpoints. [The fourth](evidence/162237612400.log) did the same for all 4 ExactLength endpoints. Shared job failures on other inputs are separate. Each passing module used Lean 4.19.0, the original imports at the baseline above, and lean4checker at `e11f65c651edd58d68ba260015d2bfde5102cd7f`. Every reported axiom belongs to `propext`, `Classical.choice`, `Quot.sound`. The source inputs keep the .lean.txt suffix for isolation from the active build.

[The fifth run](evidence/162240824442.log) checked all six ProductCut endpoints. The sparse 37-entry contradiction needs only `propext`. The link from the archived product program to these 37 entries is a separate arithmetic replay.

[The sixth run](evidence/162243251090.log) repeated ProductCut and checked all four ChargedCut endpoints. Both modules need at most `propext`. All 22 distinct audited endpoints so far passed. The 45-edge register check is an exact sparse implication, and its table extraction remains separately reproducible.

LateChargedCut awaits its separate compilation, replay and audit. No active-source catalog update, full build or main publication is claimed.
