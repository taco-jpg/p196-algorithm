# Trace27 fourth-column scalar projection

Status: complete excluded source draft; no compiler, official replay, or
imported type/axiom audit has executed. No active Lean source or registry
entry is changed by this checkpoint.

The single public endpoint is
P196.Actual196NongrowthAdjacency.OuterElevenTrace27FourthScalar.fourth_projection.
Its seven Nat variables are x,y,v,w,hn,kn,jn. Its sole premise is the exact
accepted predicate ThirdData15 11 3 1 0 0 x y v w hn kn jn, and its conclusion
is membership of x in[9,10,11,14].

The sole import is the accepted OuterElevenThirdColumn module in
3850813c9f393e121e4e33215ca5d97a58c1a74d. The accepted source SHA-256 is
6f9179eaed78777d76e4ecbdeaceef307dd035160926a08f9765b21d476f7139;
its original object key is
19a3d7f62c32e45e0faa9caf89260bd86288e87cdd18b6cd168fc4f832aa0da6.

## Arithmetic argument retained in the source

The reflected-carry equations give y<=9 and v<=9. Handle x=9 directly.
Otherwise the first reflected carry and hn<=1 imply x>=10. Since x<=18,
the two input remainders become x-9 and x+hn-10.
If y=9, the resulting equation and hn<=1 force x=14.
If y<9, the two next remainders become y+1 and y+kn, so
v=2y+1+kn<=9. Hence y<=4 and x<=11, giving x=10 or11.

The initial outgoing-mask premise is unnecessary and has been removed before
freezing this source. No new finite search, future-mask theorem, complete-word
realization claim, or whole trace27 exclusion is introduced.
The parent researcher owns the disjoint same-word physical transport.
The audit expands every bound and equation of ThirdData with the literal
tuple entries, retains all seven variables, and applies the exact endpoint.

## Checkpoint identities and remaining obligation

Source: 1735 bytes; SHA-256 e57650d8113c953fab09f2462c4d0c5f7b4e6bee1b48ef2799a7ccdcc01a05f0.
Audit: 748 bytes; SHA-256 d5becdef83da43bda54ae6e0959704e011a6f62607c58e269fbe9d27b27d1d7c.

The actual source and full expanded audit are retained alongside this note.
The remaining obligation is actual strict compilation, same-object official
kernel replay, and the expanded imported type/axiom audit. There are no known
compiler diagnostics because no native execution has occurred.
P196 remains unresolved.
