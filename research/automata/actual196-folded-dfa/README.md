# Searching for a Boolean certificate for decimal 196

**UNDECIDED.** No automaton reported here passes the [original checker](../../../lean/P196/Automata/Actual196/FoldedDFA/Actual196Certificate.lean). That checker requires deterministic one-hot transitions, the safety rows, the closure rows and acceptance of the literal seed. A construction that passes would imply the all-time decimal 196 conjecture.

## Further searches
* [Three-factor precedence and short seed guards](precedence-refinement/README.md) extends the recency search with an ordered register and a capped-length product.
* [Euler exchanges and recency memory](euler-refinement/README.md) proves complete projected bigram count obstructions with position periods 2, 3 and 4 and checks new recency-product tables.
* [Factor histograms and ordered prefix splits](factor-refinement/README.md) rules out projected bigram counts, including parity-separated counts, and refines 35 new transition tables.
* [Interior substitutions](interior-refinement/README.md) excludes full projected-edge histogram observers over the depth-six filter and checks persistent and order-sensitive transition tables.
* [Bounded memory and global safety](monitor-refinement/README.md) excludes entire projected-edge window families over the depth-six filter, replays 20 new edge-suffix tables, and checks three further 50-state tables.
* [Trace refinements](trace-refinements/README.md) replays new large transition tables with residue, prefix, and length coordinates and continues all five groups of open 50-state cases.
* [Sparse products](sparse-products/README.md) tests larger four- and five-step filter refinements and records further exact exclusions at the 50-state frontier.
* [Shared prefix runs](congruence-search/README.md) establishes a computational 50-state lower bound, records 71 new full-product refutations and starts the 50-state case replay.

* [State bounds and new transition searches](sixth-state/README.md) gives the Lean bound of 46 states, a computational bound of 49 and 490 new table refutations. A refinement of the particular table `k45p72/000` now requires at least 152 states.

* [Anchoring by arithmetic witnesses](anchored-covers/README.md) excludes every refinement through 72 states over the fixed 45-state quotient and checks new fiber capacities for six quotients.

* [Learning transition rows](row-covers/README.md) extends the observed-prefix search with shared row constraints and records 25 new exact table refutations.

* [Observed-prefix completion](prefix-covers/README.md) proves when observed prefixes extend to a deterministic refinement and records a checked 72-state requirement over the fixed 45-state quotient.

* [Total-state budgets](budget-covers/README.md) gives checked bounds of 71 and 66 states for refinements onto two fixed bases, with 49 new arithmetic table refutations.

* [Binary fiber obstructions](color-covers/README.md) gives a checked three-prefix triangle, unrestricted binary-edge exclusions for two fixed bases, and witnessed fiber capacities for all 24 base tables.

* [Letter-uniform tag maps](letter-covers/README.md) gives two checked exclusions of complete three-tag permutation families and replays 71 new transition-table refutations.

* [Three-tag refinements](fiber-covers/README.md) tests mixed permutations and tag-merging maps, and replays 92 distinct transition-table exclusions.

* [Parity covers](parity-covers/README.md) splits earlier transition tables into tagged copies, replays the resulting refutations, and exhausts one binary cover family.

* [Bounded terminal paths](shortest-terminal-paths/README.md) gives a Lean cutoff of 11N minus one successor edges for fixed transitions and archives the arithmetic replay of the new table search.

* [Terminal completion](terminal-saturation/README.md) characterizes when any accepting mask works for a fixed transition table and records 48 independent model refutations.
* [Short word actions](short-transformations/README.md) records 990 arithmetic witnesses distinguishing 45 actions.

* [Transition image bounds](transition-images/README.md) verify a lower bound for each of the 19 letter transitions, with new exact synthesis at the 45-state frontier.

* [45-state lower bound](fifth-state/README.md) exhausts the remaining cases for a 44-state machine in Lean and records 365 reusable synthesis inequalities.

* [Power refinement](power-refinement/README.md) gives 119 additional Lean inequalities and preserves 13 new fixed-size synthesis failures.

* [Distinct letter actions](actions/README.md) prove that all 19 transition functions differ and none is idempotent. The companion bounded-stack search refuted 442 configurations.

* [Adjacent swaps](ordered/README.md) give 43 Lean-checked noncommuting transition pairs. The companion search refutes 1,632 affine transition products.

* [Joint safety monitors](lookahead/README.md) reproduce 32 forced errors at time 4,381 for a particular construction keeping all 18 tested levels at once.
* [Adjacent pair counts](adjacent/README.md) give two further Lean exclusions with exact length, end blocks, modular information and lookahead. Both apply to arbitrary predicates satisfying the invariant conditions.

## Three necessary conditions checked in Lean 4.19.0

* [At least 44 states](../../../lean/P196/Automata/Actual196/FoldedDFA/FortyFourStateLowerBound/Boolean44.lean) are necessary. The proof rules out every smaller machine, including every choice of safety and closure rows. The later [45-state proof](fifth-state/README.md) excludes size 44 and the [46-state proof](sixth-state/README.md) excludes size 45. The proof uses forced paths from the seed, prefix substitutions under hypothesized state equalities, and explicit contradictions with safety.
* [Every letter from 0 to 17 must merge states](../../../lean/P196/Automata/Actual196/FoldedDFA/ForcedTransitionCollisions/Letters.lean). A letter is a sum of two opposite digits. For each of these 18 letters there must be two distinct states with identical images under that letter. This is independent of the size bound. The argument leaves letter 18 open.
* [The folded inputs at time 62 and at the number 8409 must reach different states](../../../lean/P196/Automata/Actual196/FoldedDFA/ForcedTransitionCollisions/Separation.lean). Time zero denotes 196. The former is forced by closure. The latter reaches the palindrome 8836886388 after twelve additions. Both have even length. The palindrome belongs to the trajectory of 8409.

### Why the letter result holds for every finite size

For each letter x in the stated range a short prefix of a forced input determines a state q. Inserting a block of x at that position produces an input that must be rejected for every block length above a fixed threshold. A transducer path factors into a fixed prefix, one loop repeated any number of times and a fixed suffix. The [loop proof](../../../lean/P196/Automata/Actual196/FoldedDFA/ForcedTransitionCollisions/Loops.lean) checks each successive transformation against the original Horn relation. Its last step uses the original safety rows to reject every length in the family. If x acted injectively on the finite state set, [arbitrarily long repetitions would return to q](../../../lean/P196/Automata/Actual196/FoldedDFA/ForcedTransitionCollisions/NoReturn.lean). The unchanged suffix would force acceptance, a contradiction.

The 18 selected witnesses use orbit positions 0 through 9, with at most four forward transformations after insertion. The finite scan suggested witnesses. The theorem quantifies over all sufficiently large repetition counts through a separate induction. Insertions describe a hypothetical automaton accepting an extra input. They do not alter the definition of the decimal orbit.

## Computational record

| Experiment | Outcome |
| --- | --- |
| Initial constrained synthesis | 268 failed tables. Full trace archive below. |
| Round 2 | 1,182 learner trials and six finite safety filters. 945 additional feature configurations. None yielded a certificate. |
| Round 3 learner | 259 distinct transition arrays. A total of 31,092 failed closure implications, including repeated examples. The largest array used 116,628 states. |
| Neighborhoods | 1,116 configurations using a fixed prefix and a moving window of projected pair sums. All have a direct forced collision. |
| Clipped counters | 523 completed configurations using ordered increments, decrements, resets and preimage products. All failed. Another 199 construction attempts exceeded the 260,000-state limit and remain undecided. |
| Seven steps | The unminimized product has 7,157,272 reachable states. The inputs of the separation theorem reach the same state. The minimized table has 5,973,958 states and also confuses 8409 with the input at time 17. Neither table can be rescued by changing accepting slots alone. |

These are trial counts. Overlap is possible. There is no general exclusion of machines through the maximum size tested. The preceding table of computations is separate from the three formally checked necessary conditions.

### What was checked

The first archive contains the original Lean sources, generators, counterexamples, SAT search scripts and arithmetic replay. The active modules qualify local imports under the repository namespace. The second archive includes the raw tables, search code, arithmetic audits, structural and boundary experiments, including the computer-assisted restriction on rules that ignore the middle. Its 15 parts in ascending numeric order reconstruct the exact original ZIP. The replay script checks the full archive digest before extraction.

Round 3 uses the round 2 definitions. For each learner output the two compressed bases retain every transition before the common safety filter. Expansion uses the same reachable product and minimization order. The two resulting ASCII table streams are checked by SHA-256 against the originals. All recorded failures in those streams are replayed by decimal arithmetic. A separate Python implementation rebuilds the labeled context graphs and checks all 1,116 equal-state substitutions.

A single-substitution refutation consists of an orbit index, a distance and an encoded word. Lowercase letters a through s encode opposite-pair sums 0 through 18 from outside to inside. A final A denotes no center. Final B through K denote center digits 0 through 9. Distance zero means that the next integer is a palindrome. In general the witness hits a palindrome after distance plus one additions. No acceptance assignment can both include the orbit word and exclude its substitute if they share the same state and center.

* The learner logs and hit files use the round 2 format. The two trainings use 193 and 290 initial examples, 64 and 195 updates, batches of 108 and 124, and lookaheads of 200 and 240.
* Each context log gives the final training index, prefix size, window width, projection, safety depth, graph size, product size, matched sample length and the refutation. The windows have widths 1 through 9 across six settings.
* Counter logs give the safety depth, update rule, saturation value, future depth, product size, propagation rounds, two counts of surviving unbounded cells and the refutation. Failed constructions have a LIMIT record. After a construction limit, later depths for the same parameters were skipped.
* The insertion scan tests times 0 through 155 at every legal insertion position. It probes length 64 through 28 further transformations and checks lengths 1 through 63 on hits. Only the separately proved loop witnesses justify infinite families.
* The exploratory block-swap scan tries triples of equal contexts of length 0 through 4 in the first 200 folded inputs. It records improving witnesses with search horizon 20. Its output is exploratory.
* The seven-step monitor uses the previous six-step table. The independent replay computes both possible carry responses for the two folded words directly. Both have the same immediate safety state, zero low carry, responses (165,4) and (165,5), and no center. This particular identification is computational.

## Reproduction

Run from this directory on Linux with Bash, Python 3.12, NumPy, xz and GCC 14.2. Keep assertions enabled. The default replay uses a fresh directory, verifies both archives, reconstructs the learner tables, checks the arithmetic, and regenerates the new Lean witness data. The full option also repeats the searches. Allow several GB of free disk space. The seven-step search was run on a machine with 9.7 GiB of memory.

```bash
bash replay.sh
bash replay.sh full
```

The original two archives contain their own full replay instructions. The [verification records](evidence/) bind the base commit and exact source hashes for the successive changed-source checks. The original three rounds cover 53 Lean modules and 12 endpoints. The later adjacent-count proofs have a separate changed-source check. The checks were performed before publication, so the recorded checkout commit is the common base. Kernel replay of unchanged modules is reused across checks. For the published tree run the following at the repository root with the pinned toolchain and official checker available.

```bash
python3 tools/verify.py --changed 0ae6850990d02357db94db86282372b9fbede8d1
```

A passing changed-source run covers the selected modules and endpoints. Full-repository compilation and the computational searches have separate scopes.

The records in `evidence/` preserve the original published module identities and are historical verification evidence. The canonical paths in this directory belong to the physical repository migration; their fresh compilation, official kernel replay and axiom audit are pending in this draft. The mathematical statements and all original search artifacts are preserved. The full migration gate is `python3 tools/verify.py` from the repository root.

## Archived guarded-word and width results

[Guarded words, reset obstructions and physical width](source-history/guarded-word-and-width-results/README.md) preserves compact terminal computations, equal-length reset obstructions, mixed-word guards, seed-eighteen entry results, a finite-horizon insertion obstruction and fixed-state width bounds. Every original success, failure and explicit hypothesis remains tied to its archived source and receipts. The archive adds no active Lean module, current kernel-replay credit or positive global certificate.
