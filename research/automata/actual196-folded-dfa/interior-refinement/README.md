# Interior substitutions and ordered edge memory for decimal 196

## Preservation and verification scope

This is the subject placement of the original interior-refinement publication `62a385681bfd8ec51ce99f0c28be8c199e4d15d3`. The [literal original report](../source-history/interior-refinement/interior-README-original.md) and [origin map](../source-history/interior-refinement/ORIGIN_MAP.json) preserve its exact bytes and provenance. The report below retains its original execution claims.

Both contradiction statements in `InteriorObstruction.lean.in` explicitly assume `sameCell` acceptance transport. Projected state and histogram equality are separate computational checks. The original publication CI built zero active Lean modules and audited zero projects, so that CI does not establish compilation of this template. This migration performs no Lean compilation, kernel replay or original Actions acquisition and promotes no template into the active module tree. The reported 28 fresh table refutations do not supply a positive certificate or a global decimal-196 closure.

The sole global obligation ledger remains [docs/OPEN_PROBLEMS.md](../../../../docs/OPEN_PROBLEMS.md#authoritative-obligation-table).

## Original report

**UNDECIDED.** The target remains a
[Boolean certificate for the literal 196 seed](../../../../lean/P196/Automata/Actual196/FoldedDFA/Actual196Certificate.lean).
This checkpoint continues the [edge-window search](../monitor-refinement/README.md).

## Obstructions that preserve every projected edge count

Read each folded pair-sum letter through the fixed depth-six safety
filter. Its projected edge token is the source state times 19 plus the
letter index. Whenever the projected run visits a state three times,
the intervening two paths are loops based at that state. Exchanging
those loops preserves the exact multiset of projected edges, the final
projected state, the outer prefix and suffix beyond the exchange, and
the folded length and center slot. The terminal integer is reconstructed
from the substituted folded word, and ordinary decimal arithmetic
checks its path to a palindrome.

The actual seed and closure force each actual orbit word to be accepted.
Consequently any substitute with the same observations has the same
membership. A palindrome reached from an accepted substitute contradicts
safety. The witnesses exclude the following families over the fixed
depth-six filter.

| Observer inputs in addition to final state, folded length and center | Actual orbit index | Substitute | Steps to a palindrome |
| --- | ---: | --- | ---: |
| All projected edge counts, first 6 edge tokens, last 12 edge tokens | 85 | `qsimmkdpaaecbnjdlprhA` | 9 |
| Projected edge counts separately at even and odd positions, first 8 edge tokens, last 6 edge tokens | 82 | `iklbgfmmcmmcppbinjnJ` | 23 |

The first row comes from exchanging closed paths. The second comes
from swapping two pair letters and checking the complete parity-specific
projected edge histograms. The table gives two points on the
[prefix/suffix tradeoff](results/summary.json). Reducing either window
preserves the corresponding obstruction. The first row applies to
arbitrary functions of the full projected edge histogram. In particular
it excludes any number of occurrence flags or count residues and any
system of commuting edge actions from a fixed initial memory state.
The second row extends that conclusion to separate counts by parity.

The checked campaigns are in `results`. They cover valid same-length
substitutions inside the actual folded word. The search records one
representative for each observed prefix/suffix length and parity flag.
The summary checks the original decimal orbit, all recorded equalities
and all negative endpoints. The orbit bounds, move bounds and lookahead
depths are in the transcript headers. The longer 660-term loop scan was
attempted with span 42 and depth 75 and interrupted before it emitted a
transcript. The complete 240-term run supplies the checked loop evidence.

The [Lean proof source](InteriorObstruction.lean.in) checks the two
palindrome endpoints using the original decimal orbit definition and
derives a contradiction from acceptance transport across each alias.
The arithmetic replay separately verifies the full state, edge and
histogram equalities that give acceptance transport for these families.
Both Lean endpoints passed without axioms using the pinned foundations
object and an exact match to its repository source.

## Searching with persistent and order-sensitive state

The new transition tables add one or more persistent coordinates to the
depth-five or depth-six safety filter. The first recipes record edge
presence or count parity, with markers ranked by their ability to separate
earlier arithmetic witnesses. An additional depth-five pass changes
the marker ranking using the previous pass's exact refutations. The
order-sensitive recipes record the first or last of two marked edges.
They choose marks by the visit-order inversions in the loop witnesses
and can distinguish inputs with identical edge counts.

The breadth-first numbering emits a complete one-hot transition table.
A state count check and canonical table digest exclude earlier tables
before testing. The terminal engine decides full safety and successor
closure when its product exploration exhausts. It can also reject
a table using a single verified chain from the actual 196 seed to a
palindrome through equal acceptance cells. Every recorded rejection
uses this latter standard and applies to every accepting mask of the
specified table. The campaign checked and refuted 28 fresh tables.
Six recipes that duplicated earlier tables were skipped. The build
caps are 1,500,000 states for presence and parity and 2,300,000 for
order-sensitive tables. The terminal search uses actual orbit terms
0 through 125 as forced cells, a 3,000,000-node product cap, and a
110-second per-table wall limit.

The next order experiment can combine multiple ordered blocks or use
later inversion ranks after accounting for the exact early negative
paths in the new logs. The refutations do not cover every choice of
order-sensitive memory. The prior 50-state searches remain open.
Any successful terminal completion still needs the original Boolean
check, its soundness application, pinned Lean and the repository verifier.

## Reproduce

```sh
bash run.sh quick
bash run.sh native
LEAN=/path/to/lean P196_LEAN_OBJECTS=/path/to/checked/objects bash run.sh lean
```

Quick replay recomputes the histogram and integer checks, reconstructs
every table, and checks the recorded terminal refutations. Native
replay repeats the finite mutation campaigns and terminal engine runs.
The Lean replay can compile the foundations from source or use their
objects from the same source and pinned Lean 4.19.0. It checks both
arithmetic contradiction endpoints. Reconstructing the tables requires
GNU C++20 and Python 3.11 or later.
