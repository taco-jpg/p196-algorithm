# Arbitrary-gap B regular inverse prototype

Status: COMPUTATIONAL ONLY. The new generic Lean semantic sources are complete
but uncompiled. The numerical automata have not received a Lean kernel
certificate. No ordinary ancestry or P196 conclusion is claimed.

## Scope and exact seed

The input is cap_return's full second-inverse language for
[11,11] ++ 0^m ++ [11,11], with every natural m represented.
The source pin is ZeroGapBSecond blob
b4087714ae73dab16dc2ccabca151780de2453e0. Its supplied four-state grammar was
read directly and confirmed with the author before execution. No second-inverse
classification or individual gap query was repeated.

The transformer recognizes existential preimages under precisely
SevenColumn.LongCompatible. In particular, NoOverflow has unrestricted terminal
carries; OverflowTail checks its final existential high-inlet witness. Both
branches preserve positive source head and coefficient bounds. Full-word
centre agreement and short complete-word crossings are separate obligations.
CONTRACT.md records the prior-art audit, formulas, ownership and source pins.

## Bounded result

| Inverse depth relative to B | Complete reachable product states | Labelled edges | Minimal DFA states | Shortest accepted source |
|---:|---:|---:|---:|---|
| 2, supplied seed | 11-state seed NFA | 16 | 10 | [2,17,17,2] |
| 3 | 32 | 56 | 28 | [1,8,18,10] |
| 4 | 79 | 123 | 22 | [10,7,9,14,9,3,7] |
| 5 | 126 | 277 | 84 | [5,3,9,17,4,1,13] |
| 6 | 685 | 1756 | 386 | [2,11,14,8,2,0,16] |
| 7 | 5549 | 18129 | 2498 | [1,5,17,3,12,4,15] |
| 8 | 7223 | 21680 | 3212 | [1,4,12,10,7,16,1,9] |

These words are witnesses of nonempty projected languages. They are not
ordinary integer trajectories. No gap length was imposed on any automaton.
The six authorized new layers are nonempty; no minimized language repeats.
Consequently this bounded experiment neither establishes nor refutes a
uniform long-prefix ancestry bound. In particular, a spatial loop accepting
arbitrary word lengths is not a temporal ancestry cycle.

## Exact resource-cap recovery

The original run completed the depth-eight product and its exact trimming:
4103 states,12369 labelled edges,51 final states. Subset construction then
reached the declared4096-state cap before processing state3971, letter9.
The full4096 subsets, partly filled transition table, original product,
trimmed automaton and exact cursor remain unchanged in out_b.

The recovery performed no inverse transition computation and no deeper layer.
It took a strong-bisimulation quotient of that same saved NFA, checking
final-state uniformity and every successor-class set. Five refinement rounds
reduced4103 states to3094 with9922 labelled edges. Determinization then completed
with3215 states; ordinary DFA minimization yielded3212 states.

Every original cap remained fixed:20000 NFA states,200000 labelled edges,
4096 deterministic subsets,30 seconds per layer,120 seconds total.
Total charged execution was15.554 seconds; the conservatively charged
depth-eight total was9.698 seconds. The original capped receipt and the
separate recovery receipt are retained rather than overwritten.

## Lean counterparts

RegularInverse.lean, source Git blob b222da8869fd89265b732ef8b031c432944b2ad7,
proves the symbolic existential-language contract through:

- Direct196Overflow.RegularInverse.noAccept_iff
- Direct196Overflow.RegularInverse.overflowAccept_iff
- Direct196Overflow.RegularInverse.preAccept_iff

Source-semantic review PASS is recorded in cap_return review blob
f3508b520a073b02860371d331516c21ecd30432. Compilation remains pending.

RegularQuotient.lean supplies
Direct196Overflow.RegularQuotient.accepts_iff. Its hypotheses are the exact
edge-projection, edge-lifting and final-state equivalence properties checked
by nfa_quotient.py. Its source is complete; compilation and independent
source review remain pending.

Neither generic theorem claims that the Python-produced finite tables have
already been formally checked. The unresolved certificate obligation is to
bind those specific transition, subset and quotient tables to the generic
contracts. The supplied complete intermediate files preserve that obligation
without requiring a new inverse computation.

## Reusable API and reproduction

longcompatible_nfa.py has no top-level computation. Public entries include:
DFA, NFA, Budget, Limits, preimage_nfa, determinize, minimize, run_layers and
prefix_star_suffix. Its partition refinement follows the existing N02 utility
at blob07e10df0b026cf33616f8d167396de72df3b1cf4; the carry/terminal contract is
adapted to the exact prefix relation.

nfa_quotient.py exposes bisimulation_quotient. The separately owned A-family
work may reuse both utilities; no A inverse layer was run by this task.

From this directory:

    python run_b.py --layers 6
    python resume_depth8_quotient.py

Both accept output-directory overrides. The second command verifies and reads
the saved depth-eight input digest. It preserves the original interrupted
subset construction. All automaton JSON is stored in deterministic gzip files
with SHA256 receipts. Inputs contain the exact second-inverse Lean source.

No compiler, official replay, repository ref operation, new issue/comment,
or ordinary-orbit census was invoked during this prototype.
