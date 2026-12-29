# Three-factor precedence and short seed guards

**UNDECIDED.** This continues the [Euler and recency checkpoint](../euler-refinement/README.md)
on the [literal decimal-196 Boolean target](../../../../lean/P196/Automata/Actual196/FoldedDFA/Actual196Certificate.lean).

## Transition construction

The register stores a permutation of three marked equal-length projected factors.
When a marker ends, move it to the front and preserve the relative order of the
other two. This operation retains the two earlier markers' order after a common
final marker. The automaton also retains the longest suffix that starts a
marked factor, the underlying depth-five or depth-six filter state, and the
exact prefix guard when one still matches. It uses the original center-slot
acceptance interface.

Triples come from the leading twelve factor pairs for each of lengths two,
three and four. They are ranked first by how often they separate an earlier
witness pair with the same top marker, then by the total separation count,
then lexicographically. The witness inputs are the two factor-refinement
chains and the three Euler chains. The trial order cycles through the three
factor lengths. It starts from the previous recency checkpoint's final
prefixes, skips known hashes and previously guarded sizes, and adds the
newly refuted pair prefixes between trials. The table cap is 2,500,000 states.

The first nine depth-five and six depth-six recipes gave 15 new refutations.
Each saved 768 exact short arithmetic paths. The next three depth-six
recipes coupled the permutation with a length coordinate saturated at six
pairs. All three were refuted, with another 2,304 paths. The short screen
examines words of at most five pairs in cells of actual orbit indices
0 through 125, checks up to 66 applications of reverse-and-add, and saves
one witness per pair prefix.

## Isolating the short positive cells

With saturation at six, a word matching the state of a seed-forced word
of at most five pairs has the same length. An exact prefix guard at that
seed word's pair prefix forces equality of the pair word. The final cell
also checks the center. Consequently, guarding the short positive words
removes every distinct short alias to the sampled seed-forced cells.
This is a finite statement about the short screen. The unrestricted
successor-closure and safety products remain the positive obligations.

An initial diagnostic counted 1,155,750 potentially matching short
prefixes on the other side of this separation. An attempt to retain all
of them was interrupted by the host resource limit. The short positive
guards give the same separation with a much smaller prefix set.

The first guarded table added 21 exact positive prefixes. The five-pair
screen checked 21 words and found no refutation. The terminal procedure
then refuted the 920,336-state table at actual orbit index 109 via the
six-pair alias `baaefoC`, representing 1004591500000. Ten reverse-and-add
steps reach the palindrome 2378459999548732.

Raising the cutoff to seven, the next two triples produce tables of
1,262,896 and 1,262,920 states. Both clear the same finite screen and
reach the 3,000,000-state terminal product cap without a refutation or
a saturation certificate. These two exact matrix hashes are retained
in the continuation data. The first table also exhausted a 6,500,000-state cap on exact replay.

## Euler search with fixed last positions

An anchored variant cuts the lifted Euler graph at the last occurrence
of each symbol. Each open interval keeps its own lifted edge multiset
and boundary context. Reordering within these intervals preserves the
earlier period-specific factor profiles and every last symbol position.
Independent checking of a witness also compares those positions directly.
The search may compose substitutions in separate intervals, since their
crossing contexts are unchanged.

Over the depth-six filter, the anchored period-two trial fixes the last
position of each of the 19 literal pair-sum symbols, with the first three
and last two projected edges fixed. It reached 42,000 expanded words
after testing 25,906 substitutions. The larger unanchored period-six
and period-eight trials reached 52,000 and 48,000 expanded words,
respectively. The three bounds yielded no contradiction. The reports
retain every numerical parameter. Search histories share parent records
so the larger runs retain exact paths with lower memory use.

## Reproduction and continuation

```sh
bash run.sh quick
bash run.sh native
LEAN=/path/to/lean P196_LEAN_OBJECTS=/path/to/checked/objects bash run.sh lean
```

Quick replay checks observer equality and decimal arithmetic independently
of the emitted transition matrices. Native replay reconstructs and hashes
the matrices, runs the exact short screens or terminal products, and
repeats the seeded Euler searches. Lean replay compiles the representative
arithmetic contradictions in Lean 4.19.0. Acceptance transport is explicit
in those theorem hypotheses and is checked separately on the table data.

The next prefix files carry the exact guards, and the logs preserve every
checked refutation. The next depth-six construction can combine these
guards with the short seed isolation at the next unseen ranked triple.
If a terminal search returns a completion, materialize the safety and
Horn rows and check the original Boolean checker and its soundness
application with pinned Lean and the repository verifier.
