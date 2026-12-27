# Arbitrary-interior pre-center sufficient conditions

Status: ordinary Lean source; independent review and native elaboration pending.

Both public endpoints retain f, L and cut, Admissible L f, 13 <= cut,
2*cut < L, the prefix [18,16,13,5,F4,F5] with F4 in {8,17}, and the
complete nine interval 6 <= i < cut. There is no center equality, fixed
width, prescribed remaining interior, actual196 occurrence, first-hit
assumption, or selected-index substitution.

1. If F5=6 and Fcut>=15, the exact seventh iterPairs state has width L+4
   and coefficient S6=13.
2. If F5=15 and Fcut>=10, the same exact seventh iterPairs state has width
   L+4 and coefficient S8=8.

## F5=6 mechanism

A high Fcut forces the actual reflected carry backF(cut)=1. The backward
carry recurrence propagates that value through the entire nine interval.
The forward carry there is zero. The growing column equation gives
Acut=Fcut-10, hence 5 <= Acut <= 8.

The small Acut forces backA(cut)=0. The A nine interval and its low carry1
then give 15 <= Ecut <= 18. This forces backE(cut)=1. The E nine interval
has low carry0, so 5 <= Dcut <= 8. The D nine interval has low carry1 and
backward carry0. Its nongrowing emission at cut gives
Ucut=2*Dcut+1+backD(cut+1), hence 11 <= Ucut <= 18.

The high Ucut forces backward carry1 through the U nine interval. The
resulting R window is zero from column9 through the required outer
positions. Small zero coefficients fix the remaining reflected boundary
carries. Exact local transitions then give S6=13.

All four bounds at cut are proved from actual column equations and binary
carry bounds. They are not assumptions about an arbitrary continuation.

## F5=15 mechanism

The initial high coefficient likewise forces backF(cut)=1. Together with
the low carry1 on the nine interval, this yields A7..12=0. The growing
A and E transitions retain enough zero outer columns. Subsequent small
coefficients fix the actual reflected boundaries at indices12,11,10,9.
The complete shrinking outer windows give S8=8. No later interior
coefficient or reflected carry is selected freely.

## Formal construction and DATA scope

The private finite-window lemmas are conditional on explicit actual prefix
and reflected-carry inputs. Each computes the forward carries by the
definition of carry and the backward carries through Foundation's
folded_carry_transition. The public proofs derive every such boundary
internally; none is an extra public premise.

Sixteen finite local transfer templates were saved as code and complete
input before execution. Their 83 checks and the nine source/API checks
were each reproduced twice, with whole-byte equality. This is new local
transfer construction, not a graph search, full-word census, fixed-width
sampling experiment, or replay of an older producer.

The earlier exact-center source 02e41744d0f8c8eea279bac10589e18e749a249a
remains frozen. This module imports Foundation alone and does not depend
on that source. There were no source or audit corrections in this
construction. A pending tool call aborted before dispatch and was
resubmitted; it executed no computation before the successful call.

The literal imported audit repeats both complete fourteen-argument types
and prints their axioms. No successful Lean compilation is asserted.
