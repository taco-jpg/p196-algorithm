# SixEightFourEightIncoming: complete incoming cover and exact late guards

Status: SOURCE_ONLY_NOT_RUN, outside fixed34. Two modules, three public
endpoints, ordered full argument counts0/7/8. No native compilation, official
replay, original orbit calculation, accepted proof rebuild, or controller
change is claimed.

## Scope and retained data

The generic endpoint takes one admissible row p with L>=3 and emitted
prefix [6,8,4] or [6,8,8]. It first retains admissibility, width, initial
carry and all emitted values, then gives the complete nongrowing/growing
split, nextWidth, and all first-three low/reflected carry correlations.

The late endpoint uses the SAME canonical row at t>=100. Public
late_prefix_mem and canonical_admissible supply the existing membership
and admissibility. The whole generic return and membership remain first.
No other predecessor, clock assumption or whole-word realization is added.

## Complete symbolic derivation

Write low_i=carry p i and high_i=carry p(L-i). Indices0/1/2 are fitted before
ordinary emission/transition calls; all carries use the original bound.

Nongrowing outer:
6+10*low_1=2*p0+high_1, low_1=p0/10.
With p0<=18 and high_1<=1 this forces p0=3 and both ports0.
Second:
8+10*low_2=2*p1+high_2, low_2=p1/10,
forcing p1=4 and both ports0.
Third:
out+10*low_3=2*p2+high_3, low_3=p2/10.
For out4/8 it forces p2=2/4 respectively and both third ports0.
The whole NG return has top carry0, nextWidth=L, and all six ports0.

Growing outer:
6+10*low_1=p0+1. The reflected transition with top carry1 excludes p0=5,
so p0=15 and low_1=1. Put u=low_2<=1. The second emission and both
transitions give p1=2+9*u and high_1=u. Canceling the common10*u in the
third emission yields out+10*low_3=p2+2+high_2. The two third transitions
give exactly these correlated rows:

| p2 | low_3 | high_2 | out |
| --- | --- | --- | --- |
| 2 | 0 | 0 | 4 |
| 11 | 1 | 1 | 4 |
| 6 | 0 | 0 | 8 |
| 15 | 1 | 1 | 8 |

Both u values remain generically. The third reflected carry remains a
bounded free bit. Top carry1 and nextWidth=L+1 are retained.
Admissibility still controls width-three aliasing; L>=4 is not inferred.
These are necessary conditions, not occurrence assertions.

## Exact fixed-tree queries

The already-authenticated parser and unchanged4194-key tree were reused.
Only ten named words were traversed, with every visited key recorded.
Word coding is the accepted base19 fold starting at1. No new closure,
state census, or orbit sequence was computed.

| Prefix | Exact lookup | Use |
| --- | --- | --- |
| [3,4,2] | none | exclude NG third2 |
| [3,4,4] | none | exclude NG third4 |
| [15,2,2] | none | force second11 for third2 |
| [15,2,11] | some0 | recorded only |
| [15,2,6] | none | force second11 for third6 |
| [15,2,15] | some0 | recorded only |
| [15,11,2] | some0 | recorded only |
| [15,11,11] | some0 | recorded only |
| [15,11,6] | some0 | recorded only |
| [15,11,15] | some0 | recorded only |

The full0 query theorem splits all ten equalities before kernel decision;
it does not synthesize an aggregate conjunction Decidable. The late theorem
uses only projections1,2,3,5. Positive lookups never establish occurrence.

The exact late predicate is whole IncomingCover, original membership,
whole GrowingCase, and ((p2=2 or p2=6)->p1=11 and low_2=1).
Thus six candidate growing prefixes remain with all carry correlations.

## Source fidelity and correction

The independently reviewed ThreeTen source is a construction template only.
Fifteen complete block replacements reconstruct the new source and invert
to the whole old template. The fit/index/carry-bound/public-transition setup
is byte-literal. Its prior peer does not review the new arithmetic.

Author comparison caught two accidental extra projection fields in the
first frozen source: step1/step2 used ha.2.2.2.2.1. Selected R1 changes
only these to the actual admissible symmetry projection ha.2.2.2.1.
Old bytes and the complete two-span inverse are retained. All private
arithmetic helpers, public types, audits and options stay literal.
There was no native run of either source.

## Verification limits

All artifact Git/SHA256/byte readbacks, full ordered audit applications
and qualified queries, the15-block inverse, two-line repair inverse,
and ten complete query paths are saved. Six private arithmetic declarations
use public Foundation equations and ordinary omega under unchanged options.
Author static checks are separated from independent/native proof credit.

Independent source review and native compile/replay/imported full-type
audit remain pending. Accepted Foundation, ForwardPrefix and tree proofs
were not rebuilt or replayed. Fixed34, provider records, runtime, native
workflow and refs are unchanged.

Any future fourth-column consumer must establish the SAME input fit.
The retained [15,2,15] possibility alone does not supply L>=4.
