# SAME u5=1: delayed first return

Status: SOURCE_ONLY_UNCOMPILED. No host, native, parser, provider, ref, or budget action.

## Exact new consequence

Under the unchanged original-nine input, retain q3=10, q4=17, u5=1.
The same earlier r still has r5=10 和 carry r(M−6)=1.
The complete actual history retains a[0..3]=[10,18,9,12] from the existing-provider binding.

Two selected low-exit subarms gain a first-return restriction:
- q5=8, identified by the old exact ports with g5=4;
- q5=7 together with g5=0.

In either subarm h6=p6=g6=9.
Both h 和 p have forward carry7=1 和 reflected cut7=0.
The true g forward carries at6 和7 are0; its reflected cuts6 和7 agree.
This is a zero-carry following-nine state, not the original NineBandAt state.

The old supplied first exit stays j=5 (k=2).
The SAME supplied FirstGReturn index is at least7: immediate return6 is excluded.
The entire existing RetainedPostReturn is transported to the same j=5/index pair.
No return is newly chosen. Boundary return r=W=P−1 remains allowed.

## Arbitrary-cut derivation

ZeroBackLowExit keeps the full NineLowExit, q_i in{7,8},
actual q forward cut(i+1)=0/reflected cut i=0,
和 actual h/p forward cut(i+1)=1/reflected cut(i+1)=0.

Let j=i+1. The genuine growing q→h equation reduces to
h_j +10 c_q(j+1)=q_j+q_i+beta_q(j).
The true forward quotient, q_j≤18 和 q_i≥7 imply h_j≥7.
The reflected recurrences with beta_h(j)=beta_p(j)=0 imply h_j≤9 和 p_j≤9.

The genuine h→p equation is
p_j+10 c_h(j+1)=2h_j+1+beta_h(j+1).
If h_j≤8, the true forward quotient gives c_h(j+1)=0,
forcing p_j≥15 against p_j≤9.
Therefore h_j=9, beta_h(j+1)=0, c_h(j+1)=1 和 p_j=9.
The corresponding p→g equation gives g_j=9,
c_p(j+1)=1 和 beta_p(j+1)=0.

NineLowExit supplies c_g(j)=0. Thus c_g(j+1)=0,
和 the reflected recurrence gives beta_g(j)=beta_g(j+1).
A FirstGReturn at j would require g_j≥10, contradicting g_j=9.

The actual q ports remain correlated:
(q_i+q_j=9, c_q(j+1)=0, beta_q(j)=0)
or
(q_i+q_j=18, c_q(j+1)=1, beta_q(j)=1).
Hence q5=8 gives q6=1 or10; q5=7/g5=0 gives q6=2 or11.
These follow from one actual map, not independently selected prefix entries.

## Whole SourceGuard

GuardedRColumn is retained at the same j for R=nextColumns g P.
The exact map gives R_j=g_i+9+beta_g(j), 和 NineLowExit supplies c_R(j)=1.
If R_j=14, the complete LowGuard forces beta_R(j+1)=0.
This uses actual low inlet1; no conclusion is drawn from an independent low0 fourteen.

## Original-nine supply

The new caller has exactly the nine binders of retain_same_accepted_prefix.
Its complete result stays first; the same w/v/u/r/a witnesses are reused once.
No new band, clock, canonical realization, or reflected inlet is assumed.

TenSmallFollowingPorts supplies h5=16,p5=12,beta_h6=beta_p6=0 for q5=8.
For q5=7 it supplies g5=2 beta_h6+beta_p6.
Selected g5=0 therefore derives both reflected cuts0.
True forward quotients give h/p cut6=1.
The q forward cut6=0 follows from q5≤8 和 retained q forward cut5=1.
The q reflected cut5=0 follows from its genuine reflected recurrence.
The actual-a width8 和 SAME width equalities supply6<W internally.

TenContinuationData is applied at the SAME supplied k, returnIndex, exit,
before-band 和 FirstGReturn. Its k=2 result converts the old PostReturn to j=5.
The arbitrary-cut law excludes returnIndex=6.

## Remaining scope

q5=6/g5=9 stays separate.
q5=7/g5=1,2,3 remains unresolved.
q4=8 和 u5=2 remain fully retained outside the new guard.
Neither wholeu1 nor the original first-palindrome selector is excluded.
No fixed-width control, table, finite orbit computation, or new ancestor search was performed.
The later return/center behavior, including r=W, is still open.

The accepted-a parent is source-reviewed, not newly compiled.
Historical6c103 retains its qualified three-gate authority.
All192 full audit queries are supplied; no new axiom output is asserted.
