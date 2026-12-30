# Actual predecessor restrictions for X07 returns

**LEAN-VERIFIED · decimal reverse-and-add · all widths in the stated ranges.**

This package formalizes the remaining predecessor and length arguments in
[`AgentY13X07Renewal.md`](repunit-quotient-eleven-step-exponent-doubling.md), Sections 6–7. It uses the already
verified universal three-addition classification, exact next-exit chain, and
eleven-addition doubling construction. The finite prefix calculations are
connected to actual canonical decimal complements and ordinary integer orbits.

## Results and exact scope

| Source claim | Actual-orbit endpoint |
|---|---|
| Literal predecessor subtraction and possible length growth | `actual_step_precedes` |
| Doubling prefix `(7,-5,-2,7)` has one predecessor `(-1,-7,-6,9)`, with no predecessor one level earlier | `precedes_doubling_iff`, `no_two_predecessors_doubling` |
| Every actual three-addition return at width at least eight has prefix `(5,0,-5,0)`, `(5,0,0,-5)`, or `(5,0,0,0)` | `three_return_prefix` |
| Their backward union is empty after thirteen levels | `exact_layer_sizes`, `layers_thirteen_empty`, `no_thirteen_prefix_sequence` |
| A three-addition return at exponent at least 21 has at most twelve previous guarded steps | `short_return_history_bound` |
| The actual doubling source has at most one previous guarded step | `doubling_source_history_bound` |
| A previous return from exponent `h` to `k` in `t` additions, followed by `c` guarded steps, obeys `2(k-h)<=t+c` | `preceding_return_length_bound` |
| Constants one and twelve apply to the corresponding next-return types | `preceding_doubling_return_bound`, `preceding_short_return_bound` |
| The next exit after every actual three-addition return starts neither return mechanism | `three_return_next_exit_exclusions` |
| Every doubled output at exponent at least 28 has a genuine next exit, delayed at least 23 guarded steps, which starts neither mechanism | `doubling_output_nonrestart` |
| These conclusions follow the actual canonical eleven-addition source through its next exit | `constructed_returns_do_not_restart`, `every_even_width_nonrestart` |

All names are in namespace `PaperX07Predecessors`. “Neither mechanism” means a
three-addition guarded return, or a source with the doubling family's necessary
signed prefix. It excludes the concrete verified doubling sources as a direct
corollary. It does not exclude different eleven-addition families, other return
lengths, or a return after a later unguarded segment.

## Actual predecessor semantics

For a quotient `q`, let `m` be its actual decimal length and
`A=10^m-q`. The signed outer prefix consists of the four low digits of `A`
minus their reflected high partners. The definitions use actual remainder
and quotient operations on `A`, not an independently supplied digit word.

`actual_step_precedes` assumes only positive `q`, residue two modulo nine,
and actual length at least four. It derives the genuine next quotient from
`X07GuardBridge.quotientStep`, proves that its length changes by zero or one,
and proves the complement equation

`A' + R_m(A) + 1 = A + 9*g*10^m`, with `g` the actual growth bit.

At the cut before the high four-digit block, Euclidean division extracts an
actual Boolean borrow. When growth occurs, the proved complement bounds are
`8*10^m <= A' < 9*10^m`; the leading digit eight and shifted high block follow
by division. Thus the finite `WindowStep` relation includes every real
predecessor. Forgetting the unobserved middle only enlarges the allowed set.
The width-four bridge remains a sound necessary relaxation even when the
outer windows overlap; the paper's use of disjoint pairs at width eight and
above is fully included.

`Inverse` proves completeness of the inverse enumerator symbolically. It
recovers the four low borrows, the four high borrows, and every emitted digit
before constructing membership in the finite search. A finite computation
is not supplied as an assumption of this bridge.

## Necessary shortest-return prefixes

The public `three_return_prefix` theorem starts from an actual guarded input,
its actual nonpalindromic exit, and its actual ordinary three-addition return
to a larger guarded exponent. No prefix, borrow, inner-word identity, or
palindrome is assumed independently.

The universal rigidity theorem supplies the actual difference
`delta=R_h(10^h-q)-(10^h-q)`, its units digit five, and a canonical ordinary
palindrome `x` of width `h-1`, satisfying

`x + R_(h-1)(delta/10) = 10^(h-1) + delta/10`.

`ShortBlocks` extracts the two real interior borrows from these integer
identities. The canonical palindrome supplies nonzero units and equality of
its reversed outer triples. The remaining bounded signed triples are checked
in nineteen separate rows of 361 possibilities each. This yields exactly the
three prefixes above. The separate small-row certificates avoid a large
monolithic kernel reduction.

The backward layer cardinalities are verified as

`3, 7, 12, 26, 8, 8, 12, 4, 6, 15, 8, 5, 4, 0`.

Each layer is reduced separately by the Lean kernel. The symbolic inverse
completeness theorem and a general path induction turn the final empty set
into a statement about every actual thirteen-step quotient history.

## Consecutive returns and actual time

After an arbitrary shortest return from exponent `h`, the existing next-exit
theorem supplies exactly four intervening guarded steps at exponent `h+1`.
Its actual mirror difference ends in three, which excludes another shortest
return. The last two guarded predecessors exclude the doubling prefix.
`three_return_next_exit_exclusions` combines those two conclusions and
identifies the actual integer at the start of that next exit.

After a doubling return, the quotient is the fixed five-digit integer 17039.
At its new exponent `k>=28`, an actual exit requires a full-width quotient.
The proved one-digit-per-step bound forces at least `k-5>=23` guarded steps.
The last two exclude the doubling pattern; the last thirteen exclude an
actual nonpalindromic three-addition return. If the next exit is already a
palindrome, a palindrome-free return mechanism has already stopped.

The package proves that a next exit exists, rather than requiring an unproved
guarded-run witness. It also proves equality of the base-generic decimal orbit
used by the frozen renewal construction and the `Lychrel196` orbit used by
the guard analysis. Consequently `constructed_returns_do_not_restart` begins
at the literal canonical source, follows its eleven additions, and identifies
its ordinary integer at time `11+c` before the next exit.

## Verification and remaining source coverage

The registry contains 23 modules and 28 endpoints, rooted at
`P196.Dynamics.RepunitQuotients.Predecessors.Main`. The complete root builds under Lean 4.19.0.
All printed public axiom reports contain only the permitted Lean axioms.
Independent semantic review checked the actual quotient-window bridge and the
necessary shortest-return prefix bridge against the paper.

The separate [PaperX07PalindromicSources](palindromic-count-source-construction.md)
package now completes the arbitrary nonempty palindromic counter-list
parametrization in Section 2, including every alternative guarded realization
of its literal signed word. Its actual prefix bridge applies the unrestricted
predecessor obstructions here to that whole family. This frozen package's
explicit source corollaries retain the subclass consisting of `u` zeroes,
then `v`, then `u` zeroes; the all-even-width existence theorem and actual
nonrestart corollary were already fully covered by that subclass.
No infinite decimal orbit or decimal Lychrel number is established.
