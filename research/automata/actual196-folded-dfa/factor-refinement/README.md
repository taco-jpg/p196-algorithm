# Factor histograms and ordered prefix splits for decimal 196

**UNDECIDED.** The target remains the
[Boolean checker for the actual decimal seed](../../../../lean/P196/Automata/Actual196/FoldedDFA/Actual196Certificate.lean).
This checkpoint extends the [interior-substitution search](../interior-refinement/README.md).

## Obstructions to counting consecutive projected edges

A projected edge token is the source state times 19 plus the pair-letter
index in the fixed depth-six filter. For a window length (k), lift
each projected state by the preceding (k-1) edge tokens. Two
disjoint subpaths with the same lifted start and end states can be
exchanged. In the lift, an edge records the next length-(k) block,
so the exchange preserves every block count. It also preserves the
end state and the unchanged exterior windows. Adding position parity
to the lift preserves the counts of blocks ending at even and odd
positions separately. The replay checks the actual prefix, suffix,
length, center slot and full factor histograms directly.

The wider search uses the exact reverse-and-add successor after each
substitution. The real 196 orbit forces acceptance at the start.
Every equal observer value transports acceptance to its substitute,
then successor closure forces the next word. A palindrome reached
from the last substitute contradicts safety.

| Observer of the fixed depth-six filter | Orbit index | Links | Common exterior edge windows | Steps from final substitute to a palindrome |
| --- | ---: | ---: | --- | ---: |
| Complete overlapping bigram counts | 53 | 6 | First 3 and last 1 | 20 |
| Complete overlapping bigram counts split by the parity of their ending position | 61 | 14 | First 6 and last 1 | 31 |

Both rows include the final projected state, exact folded length,
center slot and single-edge counts. The first row counts directed
consecutive edge pairs. The second counts these pairs separately at
even and odd positions. An observer with the listed inputs has the
same value across each verified alias, regardless of how it uses the
counts. This excludes the corresponding families over the fixed
depth-six filter.

The [literal chain](results/closure-wide2-6.json) from orbit index 53
ends at the palindrome `11144474026854879866897845862047444111`.
The [parity-specific chain](results/closure-parity2-6.json) from
index 61 ends at `6848865332128788387236986896327838878212335688486`.
The witness files contain all substitute values and their exact
successors. The [Lean proof source](FactorObstruction.lean.in) supplies
digit-bounded decimal-step certificates and the conditional
acceptance-transport argument. Pinned Lean 4.19.0 subsequently checked both endpoints using the
foundation object matched to its repository source. The reported
axioms were `propext` and `Quot.sound`. The independent executable
replay verified every decimal step, both palindrome endpoints and
the projected equalities that justify transport in the two families.

The direct exchange scans and bounded longer-context searches are
also recorded. The depth-six 3-gram closure search reached 18,000
expanded words and checked 8,751 substitutions without finding a
contradiction. The depth-five 3-gram scan exhausted its finite
substitution search within 32 folded pairs and its stated horizon.
These outcomes leave longer observer contexts open.

## Adaptive ordered products

The new transition tables record progress through two ordered
projected edge landmarks. The landmarks are ranked by their ability
to distinguish earlier exact substitutions. Each verified refutation
adds literal pair prefixes to a trie coordinate. A trie state can
only be reached by its exact prefix, so those cells separate every
substitution in the recorded path. Later products keep the earlier
trie prefixes even when their landmarks change. Replay checks every
prior substitution remains separated and checks each new rejection
from the actual seed.

The depth-five run refuted 16 fresh tables. The depth-six run refuted
19 fresh tables, including seven tables with batches of 96 short
palindrome-reaching inputs. The native terminal search was killed
on the first of these seven. A separate finite scan recovered an
exact refutation for that same table. The in-process streaming emitter
then continued the identical construction. A later resource stop
left the next depth-six table unevaluated after round 18. The
[next isolated prefixes](results/next-prefixes6.txt), exact recipes
and canonical matrix hashes preserve that position. The previous
depth-five and depth-six tables were screened by their archived
canonical identities before native evaluation.

The short scan tries valid folded words of up to four pairs in the
acceptance cells of actual orbit terms 0 through 125. It checks a
palindrome within 61 exact reverse-and-add steps and retains one proof
per short prefix up to a batch of 96. Its negative results are
finite refutations. The native engine tests safety and full successor
closure using a 3,000,000-node product cap and a 100-second wall limit
per table. An incomplete search leaves open the existence of a
certificate. The prior 50-state cases remain open.

## Reproduce

```sh
bash run.sh quick
bash run.sh tables
bash run.sh native
LEAN=/path/to/lean P196_LEAN_OBJECTS=/path/to/checked/objects bash run.sh lean
```

Quick replay verifies the exact observer equalities, decimal paths,
ordered product cells and retained prefixes. Table replay also
regenerates canonical transition matrices and repeats the finite
short scans. Native replay repeats the bounded context searches and
uses the terminal engine where it supplied a rejection. Lean replay
generates the proof source from the checked integer data and checks
it in Lean 4.19.0.

Continue the depth-six product search by extending
`results/order6.log` under the same recipes and the short scan
starting at round 12. Another factor experiment can build exchanges
in the 3-gram lift with a larger width budget. Any proposed positive
completion still needs the original Boolean check, its soundness
application, pinned Lean and the repository verifier.


## Canonical placement and verification boundary

The mathematical statements, algorithms, resource flags, results and original verification claims above are preserved from the fixed original publication. This migration changes only the checker Markdown link in this README and adds this boundary. The adjacent scripts and inactive `.lean.in` templates retain their complete bytes; factor/euler sibling imports, monitor dependencies and the fifteen archive parts retain their original layout. Their canonical dependencies are recorded in the [intake origin map](../source-history/factor-euler-refinement/ORIGIN_MAP.json). No replay, search, native proof or canonical admission is performed by this intake. The [literal original README](../source-history/factor-euler-refinement/factor-README-original.md) retains the original path spelling. The sole global backlog is [docs/OPEN_PROBLEMS.md](../../../../docs/OPEN_PROBLEMS.md#authoritative-obligation-table).
