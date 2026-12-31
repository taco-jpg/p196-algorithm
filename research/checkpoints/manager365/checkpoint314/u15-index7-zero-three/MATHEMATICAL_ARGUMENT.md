# SAME index-seven return reuse

Status: SOURCE_ONLY_UNCOMPILED.

EightEntrySystem supplies 8<L, W=L+1 and the complete same-row growing
context. Hence the needed8<W is derived internally. The entire
EightFifteenEightPorts record remains, including all five outgoing modes.

At q7=8, the existing port record supplies h/p ordinary cuts at8 equal1,
reflected cuts at8 equal0, and q ordinary8/reflected7 equal0.
At q7=7, it supplies the same ordinary and q cuts together with
g7=2*carry h(P-8)+carry p(P-8). Thus g7=0 gives both reflected cuts0;
g7=3 gives both1 using actual carry bounds. The retained full low-exit
predicate supplies NineLowExit directly. No free inlet is introduced.

The proof instantiates zero_back_low_exit_following_nine at i=7 in the
zero-reflected modes. It retains full LowExitFollowingNine, including
h8=p8=g8=9, q-pair alternatives, GuardedRColumn and the bound returnIndex>=9.
It instantiates three_low_following_return at i=7 in the g7=3 mode.
The SAME supplied returnIndex equals8 iff g8=10; otherwise it is>=9.
Conditional h8=16,p8=14,q8=9-or18 and R8=4 ports stay in the full predicate.

No following-column transition proof is copied or reproved. Only the two
reflected bits are extracted from the existing g7 equality.

The existing offsets still give k=4/q7=7-or8 or k>=5/q7=1,6,9,10.
The proof retains the supplied FirstGReturn and calls same_post_return on
that exact index. Its whole endpoint and conditional interior conclusion
remains. At k=4, rewriting that same record yields FirstGReturn at7.

The new Actual predicates retain the entire old predicates first and
their literal87-field pointwise and35-field endpoint bodies. All canonical
rows, clocks, maps, membership, earlier constraints and original9 inputs
stay exact. The previous original9 endpoint is called once. The new clause
is appended inside the same a/r/u/v/w/d/b/c witness scope.

The mixed g7=1/2 cases, later first exits and later/physical endpoint returns
remain. Only immediate return8 is excluded in the zero-reflected modes.
No q6=8, u15, q4=8, q3=10 or actual196 branch is eliminated.
No new predecessor, return, fixture, native gate, provider replay, table
expansion, ref mutation, activation or accounting change is claimed.
