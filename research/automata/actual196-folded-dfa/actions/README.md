# Distinct and non-idempotent letter actions

**Canonical verification pending.** The stored records preserve verification of the original published module identities. The relocated identities require fresh Lean compilation, official kernel replay and axiom audit. These are necessary conditions on a passing automaton; no passing decimal 196 certificate is supplied.

The [Lean results](../../../../lean/P196/Automata/Actual196/FoldedDFA/TransitionActions/All.lean) prove that the 19 letter transition functions of any passing decimal 196 Boolean automaton must be pairwise distinct. Each must also be non-idempotent. In other words, for each letter there is a state where reading it twice yields a different state than reading it once. These conditions apply even to letter 18. The decimal 196 conjecture remains undecided.

## The certificate paths

Each letter is the sum of two opposite digits. Assume two words induce the same action at every machine state. Inside a known accepted word, reading either subword after the same prefix and before the same suffix forces an identical final decision. Each proof interleaves these exchanges with exact reverse-add steps. The start is a literal input on the actual 196 trajectory. The end is a forbidden folded word. The proof applies the original safety and closure requirements to contradict that word's acceptance.

There are 190 action comparisons. The 171 unordered distinct-letter comparisons cover all two-element subsets of the 19 letters. The other 19 compare a letter to two copies of itself. A single exchange suffices for 189 comparisons. For the last one, replace letter 0 by 5 in the actual folded word at time 12, take four exact steps, and perform another replacement of 0 by 5. This substitute reaches the palindrome 1249636369421 after ten additions. The path after the first exchange is a hypothetical path forced by equality of the two transition functions.

The arithmetic scanner [identities.cpp](identities.cpp) tried 725 single-letter replacements and 86 duplications on actual inputs through index 240, starting at 196 at index zero. It searched forbidden offsets zero through 60 and skipped already witnessed relations. All saved witnesses begin by time 95. [zero-five.cpp](zero-five.cpp) searched successive exchanges for the remaining comparison, retaining up to 4,000 distinct successors per index and testing through actual index 95 with offsets zero through 64. The first successful path used only three tested substitutions across the search.

The Lean checker uses the canonical folded-word step for every arithmetic transition. Its generic proof checks the exact scope of each word exchange. The aggregate theorem checks coverage of all 171 pairs and all 19 letters. Distinct transition functions can still share values at some states. Non-idempotence of letter 18 leaves its injectivity unresolved.

## Bounded stacks

The separate [stack search](stack.cpp) builds a deterministic transition table from a bounded stack of categories of pair sums. Each input letter either pops the top entry according to a stated comparison or pushes its category. On overflow the oldest entry is discarded. Unlike a window on the most recent letters, cancellation can bring earlier labels back into use. The masks of accepting centers are free for each transition state. The tests cover capacities 1 through 7, four category partitions, four rules for popping and four filter depths (zero through three), for 448 parameter configurations. Sizes refer to particular tables. Configurations can coincide.

The solver initializes with actual times zero through 800 and tests terminating substitutes with up to three pairs and a forbidden offset of at most 96. If that test is insufficient, the same solver can query the synchronized carry product with a cap of 400,000 vertices per call. All 442 completed configurations were refuted by single substitutions. The replay checks equality of the final stack, optional filter state and center, then evaluates the substitute by ordinary decimal arithmetic. Six products exceeded the 550,000-state construction cap and remain inconclusive. The largest completed table contains 291,810 reachable states.

A stack log line gives the capacity, category partition, rule index, safety filter depth and either a limit or the state count followed by time index, forbidden offset and substitute. In the identity logs lowercase a through s encode pair sums 0 through 18, while the terminal A denotes no center and B through K encode center digits 0 through 9. A forbidden offset of (d) denotes the first palindrome on addition (d+1). The two-exchange log gives the trial count, final exchange index and forbidden offset, followed by each exchange's index and input and output words.

## Reproduction

Run with Bash, Python 3.12, NumPy and GCC with C++20.

```bash
bash run.sh
bash run.sh full
```

The quick replay checks the observed decimal histories and regenerates the Lean certificates. The full replay also rebuilds all three search executables and compares their output byte for byte with the logs. The archive in the parent directory supplies the shared search helpers and saved safety-filter tables. At the repository root, verify the affected proofs with pinned Lean 4.19.0 and the official checker.

```bash
python3 tools/verify.py --changed bd943faf4285f1fc6fcde86f73bac78e20696bfe
```

The 190 inequalities can be used as necessary constraints in a joint synthesis search. There is also room to test adaptive memory rules that do not use a fixed partition of the letters. The construction-limited stack configurations have no computed verdict. Any resulting witness still requires the literal seed, universal safety and universal closure.
