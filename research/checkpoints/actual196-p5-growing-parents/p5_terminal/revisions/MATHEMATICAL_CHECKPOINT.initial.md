# Terminal obstruction: [3,12,5] at positive age at least2

Status: initial source formalization, not yet natively verified.

The target is a direct finite-depth elimination in the coordinated
P5-to-Q1495-to-R7412-to-S3125 chain. It does not assert occurrence of a
prefix in the196 orbit and does not assume that a finite candidate set is
closed. Only the accepted Foundation and PrefixObstruction are imported.

## Exact arithmetic argument

For an admissible full source q of width N, write c_i=carry(q,i) and
b_i=carry(q,N-i). Both are actual carries of that same q, not free ports.

An overflowing output with outer coefficient1 has q0=10, hence its delayed
high digit before position1 is b1<=1. The ordinary next low digit is at
most9, so output coefficient1 is at most10. A nongrowing output has outer
coefficient at least2. Thus [1,16,2] has no one-step predecessor.

For an output [3,12,5], existing symmetry bounds derive N>=4, including
all short and center cases. If the transition grows, the outer balance
and reflected terminal carry force q0=12,c1=1. The next balance and both
carry recurrences force q1=18,c2=1,b1=1. The third balance becomes
10*c3=q2+4+b2. If c3=0 the right side is positive; if c3=1 it gives q2<=6,
contradicting c3=(q2+1)/10. Therefore this transition cannot grow.

Without growth, successive exact equations force:

| Position | q_i | c_(i+1) | b_(i+1) |
| --- | ---: | ---: | ---: |
| 0 | 1 | 0 | 1 |
| 1 | 16 | 1 | 0 |
| 2 | 2 | 0 | 0 |

Thus every such output has the same full source beginning [1,16,2]. Since
that source cannot itself be a one-step output, [3,12,5] has no two-step
predecessor at any finite admissible width. Existing representation
transport then excludes that prefix in every supplied canonical positive-seed
numeric row at age t>=2. The shift uses (t-2)+2=t under the explicit bound;
the target digit function and width remain unchanged.

## Pending native obligations

Compile the new module, replay only its new object with the official checker,
and run Audit.lean with all five full public types and axiom prints. Preserve
any concrete errors, source revisions, and exact artifact identities. The
independent reviewer will examine the final stable source without native replay.
