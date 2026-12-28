# Edge-suffix refinements and global safety for the actual 196 folded DFA

**UNDECIDED.** This checkpoint continues the
[trace refinements](../trace-refinements/README.md). The target is a
literal [Boolean certificate](../../../../lean/P196/Automata/Actual196/FoldedDFA/Actual196Certificate.lean)
for the decimal 196 seed. The previous 50-state computational lower
bound and its eight open histories retain their earlier scope.

## Refining by projected edge suffixes

Read a folded pair-sum word in the depth-five or depth-six safety filter.
While reading letter `x` at projected state `q`, emit the token `19*q+x`.
A token suffix also specifies the projected states traversed by its
letters. Compile a set of marked token words into a
prefix trie with failure links. The refinement keeps the longest suffix
of the token stream that is a prefix in this trie. The projected filter
transition is preserved on each letter.

The empty trie coordinate can occur at any projected state. Every
nonempty trie coordinate ends with a token specifying a unique projected
edge and therefore a unique destination. Consequently a filter with
`N` states and a trie with `M` nonempty nodes need at most `N + M`
states in the refinement. Only reachable states are emitted. The
failure chain of the retained suffix identifies all shorter trie suffixes
that also match. In particular, distinct values of any marked suffix
test imply distinct refined states.

Consider distinct folded prefixes that were identified by a trial
table. Form their projected token words and strip their longest common
suffix. At least one token word has another token before that suffix.
Marking the suffix including this extra token matches one prefix and
fails on the other. If desired, both asymmetric suffixes can be marked
when both exist. All subsequent tries retain the added suffixes, so
the exact witnessed substitution stays excluded. This construction
allows the same marker at different input offsets and uses the projected
edge as context.

The two experiments refuted 20 transition tables and recorded 22,255
arithmetic witnesses counted per table. They initialize the markers from the named earlier
witness families and use the exact configuration files. The finite
scan checks all valid folded words of at most three or four pairs that
hit a palindrome in at most 33 steps. This scan only produces negative
evidence. When it clears, search the successor product and the unsafe
acceptance cells using the existing terminal engine. Every recorded
refutation starts with the real orbit, replays equal-state and equal-center
substitutions, and terminates at an actual decimal palindrome. An
exhausted safe, successor-closed product would be a candidate for the
original checker. The product cap is 3,000,000. The terminal search
can return an incomplete status or time out.

## Excluding whole bounded-memory families

Fix the depth-six projected filter. Allow any classifier of its final
projected state, at most the last `k` projected edge tokens, and the
center slot. This includes every subset of marked edge words of lengths
at most `k`: every trie prefix also has length at most `k`, so the
entire trie coordinate is determined by the retained token window.
If one actual orbit word and one palindrome-reaching word share these
three inputs, they must have the same acceptance bit. The real seed and
successor closure force that bit to be true for the actual orbit word.
Safety and the exact successor chain from the substituted word force
it to be false. This proves an obstruction for the entire family, with
the stated classifier inputs.

* **23 projected edges.** Actual orbit index 168 and the folded substitute
  `cgsfabddffikgncfedkpmmggoqA` agree in those inputs. The substitute
  reaches `11398456775784454774202378542224587320247745448757765489311`
  after 18 steps. Every window of size at most 23 is excluded over this filter.
* **12 projected edges with exact length.** Actual orbit index 78 and
  `baabdrjmqsoegkkrjkG` also share the same folded pair count.
  The substitute reaches `35752216940475201675999957610257404961225753`
  after 20 steps. Remembering the exact length in addition to a window of
  size at most 12 still leaves this collision.

The [Lean proof template](WindowObstruction.lean.in) checks the two
palindrome endpoints against the original decimal orbit definition and
formalizes the closure/safety contradiction given acceptance transport
across each alias. The separate executable checks establish each
projected-state, edge-window, length when applicable, and center equality.

To generate replacements, cut an actual folded word before its retained
suffix. For the state reached at the cut, enumerate alternative prefixes
using a shortest valid positive prefix to the source of each incoming edge
and the letter of that edge. Append the untouched suffix. Determinism
preserves every suffix edge and the final state. The checker independently
recomputes those equalities, the center slot, and the complete decimal
path of each negative word to its palindrome. The finite search caps
the number of incoming-edge representatives per projected state and
the number of actual terms and arithmetic steps. These caps affect
discovery only. A single verified obstruction suffices for its whole
bounded-memory family. A scan of 175,047 substitutions from 200 actual
terms found 8,731 witnesses, including the 23-edge obstruction. The
uncapped representative pass was interrupted without a transcript. A
separate 512-term scan found no new 24-edge obstruction among 406,211
substitutions. For the exact-length search, representatives are built
one length at a time up to 12 pairs. Each representative has the same
length as its actual prefix. That campaign found two 12-edge witnesses
among 78,229 trials. A separate campaign changing two adjacent pair
letters at the start found no witness at its twelve-edge threshold
among 151,826 evaluations.

## Global safety in two groups of 50-state cases

Start with the exact next CNFs of trace-refinement groups 0 and 1,
which cover five of the eight remaining histories. Keep their existing
prefix relations, joint arithmetic cuts when present, and learned
closure paths. Add the full 36-state two-step safety monitor from
[the existing encoding](../congruence-search/README.md). Reachability
in the candidate/monitor product is expressed as a set closed under
every transition, so each accepting state/center pair must be allowed
at every reachable monitor state. The initial treatment enforces the
nonzero first pair-sum convention and the valid center slots for words
with no pairs.

For each new SAT model, traverse its product with the archived four-step
monitor. For each accepting candidate cell forbidden by that monitor,
take one shortest input word. Independently calculate its reverse-and-add
orbit and require a palindrome within four steps before learning its
negative membership clause. The full quotient checker separately checks
whether the proposed transition table admits any mask meeting seed,
safety, and successor closure. All replay reports give the product bounds
and outcomes. An arithmetic closure refutation applies to every accepting
mask for that table. A four-step cut restricts one word's membership in
future models.

The eager group 0 implementation was interrupted by memory pressure after
saving its first checked model. Packed clauses and a streaming DIMACS
writer recovered the exact formula and a second checked model. The
third solver invocation was terminated by signal 9. Its exact CNF is
recoverable and its outcome is unknown. Group 1 factors the monitor
propagation through an auxiliary variable for each candidate state,
input letter, and distinct monitor destination. Each reached monitor
state implies the corresponding destination variable, and a chosen
candidate edge then implies the joined product destination. The
canonical model of these auxiliary variables is the disjunction of
their reachable sources. This gives the same requirement on candidate
transitions and masks as the unfactored product constraints. The
replay checks each previous state and its digests before continuing.
Previously evaluated tables are excluded from new product searches. Both
groups remain open. The search refuted three new 50-state transition
tables and learned 175 additional four-step membership exclusions
counted per model.

## Replay and continuation

```sh
bash run.sh quick
bash run.sh native
LEAN=/path/to/lean bash run.sh lean
CADICAL=/path/to/cadical bash run.sh resume 1 10 140 32017
```

The quick replay regenerates the transition tables and proves every
logged arithmetic rejection. It also verifies each SAT assignment,
the previously learned arithmetic cuts, and the exact next CNF digests.
The native replay repeats the window searches and runs the quotient and
terminal engines again. The Lean replay checks the two proof endpoints
in Lean 4.19.0. It can use `P196_LEAN_OBJECTS` to point to a directory
of objects built from the same repository sources with that toolchain.
Both endpoints passed without axioms using the existing pinned
foundations object and an exact source comparison. The attempted fresh
foundations build was terminated by signal 9 before it produced an object. It
needs Python 3.11 or later and GNU C++20. The two SAT campaigns use
CaDiCaL with initial seeds 26789 and 27089 and per-query budgets of
65 and 80 seconds, respectively. The reverse-and-add quotient cap
is 1,500,000, and it starts from actual orbit terms 0 through 125.

The final marker lists are saved as `next.patterns` in their recipe
directories. The next large-table experiment can start with those
markers and test selected longer suffix patterns with the exact-length coordinate. The next
50-state experiment can restart the tight safety search from an
exact saved CNF or introduce the four-step cuts selectively in the
remaining groups. Confirm any future claimed UNSAT with a proof for
that exact CNF. A putative positive result still needs the original
Boolean checker, its soundness application, pinned Lean, and the
repository verifier.

## Publication and canonical placement

The reported Lean and computational checks above describe the exact original publication, including the failed fresh-foundation build and unresolved solver outcomes. `WindowObstruction.lean.in` remains a reproduction template outside the active Lean module and registry population; this placement does not promote either endpoint or grant current native acceptance. Its external reproduction check is distinct from the frozen canonical FULL inventory. Exact original identities and literal README bytes are retained in [the provenance record](../source-history/trace-and-monitor-refinements/README.md).
