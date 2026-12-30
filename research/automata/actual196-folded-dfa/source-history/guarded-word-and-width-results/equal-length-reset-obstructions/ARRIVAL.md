# Why every marker after first arrival can miss the decisive letter

This continues [the original 196 strip result](README.md) at `0986ad7390cf083c1535c7f327483c1b56a94e84`. Decimal 196 remains open. The new tests distinguish cases that no choice of downstream markers can repair on its own.

## A forced branch inside time 79

At time 79, the actual folded word has nineteen pairs, no center, and begins with
`[6,10,11,12,12,17,9,2,10]`. Changing only the last displayed coefficient from 10 to 15 leaves the entire remaining ten-letter suffix unchanged. Both choices take the fixed depth-six filter from state 16175 into state 165 for the first time. They also agree modulo 5. The two words have the same state at **every** position, the same first eight and last ten coefficients, and the same list of letters modulo 5. The changed word has a palindrome after fifteen additions.

The Lean theorem `Fusion196.Arrival.fork79` directly forces the original candidate DFA to distinguish these two nine-letter prefixes for every possible size. This conclusion has no external filter hypothesis. A differing transition can be achieved by remembering information before or on arrival. No subsequent marker can undo equality in a deterministic run with an identical remaining input.

## General obstruction

In [ArrivalCore](ArrivalCore.lean.in), `Blind A f m k d` imposes a single implication on the word membership predicate. On inputs with at least m pairs and at least k letters before first arrival at 165, changing the entering letter without altering the destination or its value modulo d must preserve acceptance. The predicate keeps every other letter, the complete prefix and suffix, the exact position, the optional center, and therefore the full sequence of states. Shorter words can have arbitrary exceptions. The three obstructions in [ArrivalCases](ArrivalCases.lean.in) apply separately.

| Theorem | Actual start | Minimum pairs | Protected prefix | Entering letter modulus | Substitutions |
| --- | ---: | ---: | ---: | ---: | ---: |
| `detects79` | 79 | 19 | 8 | 5 | 1 |
| `detects64` | 64 | 15 | 9 | 1 | 4 |
| `detects33` | 33 | 8 | 3 | 9 | 7 |

For each row the theorem says that no DFA passing the original checker is blind in that sense, for any function agreeing with the finite projection fragment in the theorem. Each probe replaces one letter only. Between probes, valid Horn transfers force acceptance of the true successor of the substituted word. The last input is checked to be admissible and forbidden. Only the input before the first substitution is asserted to be forced by the ordinary seed path. The residue-9 case preserves the residue of every letter individually.

The proof verifies table fragments internally. Relating them to the complete external `filter6.dfa` uses the checked SHA-256 and explicit executable extraction. The [full substitutions](arrival-witnesses.json) and [search transcript](arrival-search.log) include negative outcomes. Search ranges are enumerated by [the replay script](replay-arrival.sh) with a 120000-node threshold and a 32-step low-word lookahead. The search discards branches that first enter too early or do not enter the sink. Failure of that heuristic proves no impossibility. This search did not establish a protection bound of twelve. Changing the observer to record the entering coefficient is not proved sufficient.

## Evidence

Lean 4.19.0 compiled both new modules with `lean -j2 -o MODULE.olean MODULE.lean`. The actual reports in `ArrivalCore.log` and `ArrivalCases.log` use only propext and Quot.sound. Kernel replay via `lean4checker -v ArrivalCore ArrivalCases` exited 0. The first parse failure from a reserved identifier and the subsequent bind simplification error are retained with their exact repair patches. The rejected versions can be recovered by reversing the patches in reverse order. Neither failed run contributes any proof premise.

```sh
FILTER6=/absolute/path/to/filter6.dfa bash replay-arrival.sh search
P196_LEAN_OBJECTS=/absolute/path/to/compiled/project CHECKER=/absolute/path/to/lean4checker bash replay-arrival.sh lean
```

The dependency list, pinned checker and compiler are unchanged from the first checkpoint. Use NumPy for the projection reader. The faster `quick` option regenerates the Lean cases from the transcript. The separate direct scan in `arrival.py` covers times 0 through 180 and at most sixty additions per substitution. Only the three displayed cases and the prefix inequality are claimed here as formal results. This is an independent research checkpoint with no change to the main build.
