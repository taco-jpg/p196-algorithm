# Compact closure product and reset registers for decimal 196

**UNDECIDED.** This checkpoint continues the [three-factor precedence
search](../precedence-refinement/README.md). The target remains
[the literal actual-196 Boolean checker](../../../../lean/P196/FoldedDFAMonitor/Actual196Certificate.lean).

## Exact terminal procedure

The predecessor index uses contiguous storage and collapses duplicate
arcs with the same source and target. The product queue stores a packed
state key and a packed predecessor and input letter. The hash slots
reference queue entries, and collisions compare the complete queued keys. The safety
search stores one predecessor per state and safety mode. The original
arithmetic, carry transitions, terminal mask iteration, and literal
seed are used from the previous archive.

For each current acceptance mask, reverse reachability marks the states
from which some suffix can reach an accepting center slot. The input
product can skip states outside this set. In the output coordinate all
states outside the set have the empty right language. The new product
collapses them to one sink. This preserves acceptance of every output
word, including when the center adds a final pair transition. The
quotient is rebuilt logically whenever the terminal mask changes.
[The Lean proof](DeadOutput.lean.in) establishes preservation of accepted
and rejected output words for any alphabet and center type.
The differential replay checks the packed product against the archive,
and checks existence of closure violations with the output quotient on
small complete products, including automata with dead states.

The 12,000,000-node quotient search refuted both previously incomplete
cutoff-seven tables. The replay reconstructs each table from the earlier
exact guards and recency register and checks its immutable matrix hash
before running the closure engine. Separate replay checks the folded
cell identities and decimal arithmetic.

| Previous recipe | Actual 196 orbit index | Folded alias | Value | Applications to palindrome | Palindrome |
| ---: | ---: | --- | ---: | ---: | ---: |
| 10 | 59 | `baaafsnE` | 100059934900000 | 11 | 446508559955805644 |
| 11 | 109 | `baaaefoC` | 100045915000000 | 10 | 222873599995378222 |

The unpruned first compact attempts hit the host resource limit at the
same requested cap. These interruptions do not supply proof paths.
The cap of 12,000,000 applies to each successor product. The terminal
driver still checks safety and repeats successor closure after any
newly forced acceptance cell.

## Reset-register construction

The new tables couple the previous three-factor recency order with a
counter that resets on the first marker and increments on the third.
The second marker leaves this counter unchanged. The counter is either
modulo two or saturated at two. It distinguishes histories with the
same final recency permutation but different behavior since reset.
The remaining state contains the capped length, the projected depth-six
filter state, the longest matching marked-factor prefix, and the exact
prefix guard. Seed guards below the length cutoff eliminate short
aliases to the tested actual orbit cells. The recipes use fresh ranked
triples, retaining the earlier hash exclusions.

The emitter uses a sparse packed key for each reached unguarded state,
with a dense lookup for the much smaller guarded and marked-prefix
coordinates. Its breadth-first naming and 19-symbol column order are
the same as in the earlier emitter. Initial dense-memory and
file-backed attempts were interrupted by the host memory and storage
limits. The sparse emitter preserves the exact matrix hash obtained
for the first recipe in the dense attempt.

Six distinct reset-register tables were emitted and passed the five-pair
screen. The cutoff-eight parity recipe reached the 8,000,000-node cap.
The other five native attempts at that cap hit host resource limits.
Two cutoff-seven recipes were incomplete on a 4,000,000-node retry.
Feeding the earlier verified seven-pair aliases back into those two
tables refuted both. The alias `baaaefoC` is forced at actual index 118
in the parity recipe and at index 109 in the saturated-count recipe.
This leaves the four cutoff-eight and cutoff-nine tables open.
In particular, the cutoff-eight parity recipe hit the resource limit
on its separate 12,000,000-node retry.

## Reproduction and continuation

```sh
bash run.sh quick
bash run.sh native
LEAN=/path/to/lean P196_LEAN_OBJECTS=/path/to/checked/objects bash run.sh lean
```

The native replay reruns both decisive predecessor-table refutations and
rebuilds the reset matrices, including the exact short screens. The reset
terminal receipts record their individual resource or product limits.
The Lean replay checks the output-quotient theorem and the independently
replayed refutation endpoints with the pinned toolchain.

The table and product limits, seed-guard updates, and exact refutation
paths are part of the replay data. The refined prefix list includes both
seven-pair aliases. The open cutoff-eight parity recipe is an exact
continuation point for a larger product budget. Fresh recipes can use
the refined prefixes and the two known aliases as terminal hints. A positive outcome still
requires a concrete Boolean certificate and its soundness application
for decimal 196 in pinned Lean and the repository verifier.
