# Complete incoming V-word grammar: source-only checkpoint

Researcher607 has made no native call for either new module. Manager599 owns
any first compile/replay/literal-audit sequence. All mathematical statements
below describe the proposed Lean contracts, not accepted results.
VIncomingParity607 is a separate pending draft dependency, not a silently
accepted theorem. No accepted provider is modified or rebuilt.

## The complete growing carry language

The source relation is the existing SevenColumn.OverflowTail. A state records
the previous source coefficient, low incoming carry, and reflected high
outgoing carry. Ten states suffice for an emitted tail over{3,12}:

| State | Previous coefficient | Low | High |
| --- | ---: | ---: | ---: |
| one0 | 1 | 0 | 0 |
| one1 | 10 | 1 | 1 |
| two0 | 2 | 0 | 0 |
| two1 | 11 | 1 | 1 |
| four0 | 4 | 0 | 0 |
| four1 | 13 | 1 | 1 |
| eight0 | 8 | 0 | 0 |
| eight1 | 17 | 1 | 1 |
| nine10 | 9 | 1 | 0 |
| nine01 | 9 | 0 | 1 |

The two coefficient9 states must not be identified. They have different
allowed next emissions and different source continuations.

| Current state | Emission | Next states |
| --- | ---: | --- |
| eight0/eight1 | 12 | four0/four1 |
| four0/four1 | 12 | eight0/eight1 |
| four1 | 3 | nine10 |
| two0/two1 | 3 | one0/one1 |
| two0 | 12 | nine01 |
| one0/one1 | 3 | two0/two1 |
| nine10 | 12 | two0 |
| nine01 | 3 | four1 |

All omitted transitions are excluded by the exact local equations, coefficient
bound, and the NEXT reflected outer-carry condition from the existing tail.
The source coefficient appended by an edge is the previous coefficient of
its next state. The TailPath relation preserves every source coefficient
and the ending state; it is not a mere set-of-letters approximation.

The finite transition proof splits only the ten states, the two emitted
letters, and two actual bit ports. It does not enumerate words, reconstruct
the old inverse graph, or use a new provider computation.

## Genuine center and full physical source

For a growing transition to V=([9,17]++xs,none), the source head is18 and
its second coefficient is8 or17. Thus the tail begins in eight0 or eight1.
The exact source width is2*length(xs)+3, with an odd center at length(xs)+1.

The original physical OverflowTail segment starts at index2 and has
length(xs), so it INCLUDES that genuine center as its final source entry.
The full source word is
([18,previous(start)]++body, some c),
where length(body)+1=length(xs), and the full tail path consumes body++[c].
Admissibility forces c even. The ending state therefore is exactly one of
one1,two0,four0,eight0, with center values10,2,4,8 respectively.
The theorem retains c=previous(finish), rather than silently dropping the
center from the language.

The new whole_V_predecessor_cover has five literal inputs:
xs,w,all-xs-entries3/12,nonempty-xs,the ORIGINAL full Step w V.
It covers both possible growth cases:
1. the entire nongrowing word computed by flatSource, center none, with even
   countThree(xs), using the separate parity draft;
2. the entire growing word and its center-aware path described above.

This is a complete necessary cover: every physical predecessor is covered.
A converse realization theorem for every syntactic path is not asserted.
In particular this is not a chosen G-family construction.

## Public endpoints and audit

VGrowingLanguage607:
- overflow_source_language: five literal inputs.
- overflow_centered_language: seven literal inputs, explicit center parity.
- prefix_V_predecessors: two literal inputs; existing pred2 soundness with one
  new closed two-column leaf, giving [4,18], [18,8], or [18,17].

VIncomingPhysical607:
- whole_V_predecessor_cover: five literal inputs, complete source Word.

The full literal audits print all imported types, proof terms, and axioms.

## Remaining mathematical gap

The exact predecessor operator is now represented in Lean source for both
V branches, including arbitrary tails and center joins. It does not yet
bound incoming history height, prove a global descent, show U_n absent from
actual196, or resolve P196. The remaining question is how repeated complete
pullbacks interact with the existing actual196 cuts and the forced age.
No finite graph was regenerated; the saved C_n projection is unchanged.
