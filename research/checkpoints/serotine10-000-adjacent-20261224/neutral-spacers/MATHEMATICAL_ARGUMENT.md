# Two coherent obstructions beyond separate flank tests

Status: complete Lean source with native verification pending. The accepted
imports retain their original verification; this note claims no new kernel
acceptance before the new module passes. The frozen formal version is
NeutralSmallSpacers.lean.txt, source54617eb4ccc29c89d793130dc5696a1ce3376222ff9f52c7dbc052460495316c.

## Arbitrary neutral spacers around4 or14

In the accepted coefficient-nine relation, every nonstationary edge has first
carry state3 at both ends. State3 has low=high=1. Consequently, an incoming
first low carry0 or outgoing first high carry0 forces equality of the ENTIRE
product state, including the second temporal carry.

If an original coefficient x<9 precedes the run, its ordinary low quotient
(x+carry)/10 is0, since the carry is at most1. If z<9 follows the run, the
ordinary reflected high quotient is0. The accepted positive-run contraction
therefore identifies the exact endpoint states of either run; empty runs have
identical endpoints directly.

Delete only those stationary spacers 和 apply researcher29's original
small_flanks_four_or_fourteen_impossible to the SAME remaining three edges.
This excludes x,9^a,y,9^b,z for x,z<9, y in {4,14}, 和 a,b>=0.

Both lengths are independent 和 may be zero. The word0,9,14,9,0 passes the
two separate accepted NineFlanks tests, so the composed restriction detects
the missing simultaneous carry constraint. The Lean source gives both the
general theorem 和 the explicit coherent-path contradiction.

## The literal middle triple9,12,9

This is a distinct obstruction; it needs no low outer flank. The accepted
nine-edge description gives these supports, using product encoding
first+4*second:

- A nine edge can end at3,5,6,7,9,10,13,14.
- A nine edge can start at3,5,6,9,10,11,13,14.

The Lean certificate checks all64 possible middle twelve-edges between these
supports against the unchanged original edgeB arithmetic. Every one fails.
The same conclusion has a short arithmetic explanation. The first-layer
quotients at coefficient12 force its left first state to be1 or3, 和 its
right first state to be2 or3. The first output is respectively4,5,5,6.
All are below9, so the second-layer quotient equations force left second-high
carry0 和 right second-low carry0. The neighboring nine-edge supports then
determine the other two inlet bits:

| First states, left/right | First output | Second low/high inlets | Second output |
| --- | ---: | --- | ---: |
| 1 / 2 | 4 | 1 / 1 | 10 |
| 1 / 3 | 5 | 1 / 0 | 11 |
| 3 / 2 | 5 | 0 / 1 | 11 |
| 3 / 3 | 6 | 0 / 0 | 12 |

Each second output exceeds9, contradicting the same middle edge's guard.
This explains the finite certificate rather than replacing its required
kernel check. A single targeted filter of the saved166-edge product confirmed
the empty middle-bridge set; nine_twelve_nine_saved_check.json preserves that
computation. No new graph or complete triple census was generated.

The longer word4,9,12,9,4 passes NineFlanks(4,12) 和 NineFlanks(12,4), while
the new literal triple excludes its shared path. This new obstruction is
independent of the4/14 middle-coefficient spacer theorem.

## Original ordinary196 consumers

Both restrictions are transported through profile_edgeB, using the original
full coefficient row 和 its two actual nextColumns updates. Adjacent edges
share the same profileState; odd centre columns remain included. The spacer
consumer's last state is at i+a+b+3<=L, so its total state extension never uses
an artificial fallback on a relevant edge.

The actual196 endpoints retain a canonical word for orbit196(t), all three
original zero terminal carries, 和 the actual target orbit196(t+3). The checked
canonical_three_nongrowth_small dependency supplies the all-column final<=9
condition from a proposed third-output palindrome. Either source pattern then
contradicts that proposal. These are conditional original-history exclusions;
they do not establish pattern occurrence, a perpetual invariant, any arbitrary
word realization, or a P196 verdict.
