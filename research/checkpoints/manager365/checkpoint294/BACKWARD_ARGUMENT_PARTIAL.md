# Backward-family continuation: symbolic reconstruction

Status: SUBSTANTIVE_PARTIAL_SOURCE_ARGUMENT_UNCOMPILED. No finite sweep, Lean/native execution, or actual196 claim. This is a new continuation of d0e288, not a change to that selection.

Use k>=0, n=k+1, W=4k+13, j=2k+5, 和 the exact q family in d0e288.

## Two complete nongrowing candidate predecessors

Write a mirrored left profile with width W, reflected index b=min(i,W-1-i), zero outside W.

vLeft(k,b):
- b=0,1,2: 6,0,18.
- 3<=b<j: 10 if b odd; 3 if b=0 mod4; 13 if b=2 mod4.
- b=j:13.
- b=j+1 (the true center):10 if k even,0 if k odd.

uLeft(k,b):
- b=0,1,2:3,0,9.
- 3<=b<j: residues b mod4 =3,0,1,2 give5,1,15,6 respectively.
- b=j:16 if k even,6 if k odd.
- b=j+1 (true center):14 if k even,10 if k odd.

Thus n=1 reproduces exactly the supplied W13 u 和 v. Repeating [5,1] or [10,3] alone is NOT the uniform inverse: each second pair changes. The correct period is4, with the displayed parity-dependent center.

Proposed complete true cuts, derived by symbolic recurrence:
c_v(i)=1 iff 3<=i<=W-2 和 i mod4 !=1.
c_u(i)=1 iff
 (6<=i<=j+1 和 i mod4=2)
 or i=j+2
 or (j+3<=i<=W-3 和 i mod4=0).
All other physical cuts are0, including both terminal cuts.
The intended formal statement is full Admissible W u/v 和 nextColumns u W=v, nextColumns v W=q at every i<W, using these same complete functions.

## Earliest growing inverse: short exact obstruction candidate

The shared first five u coefficients are [3,0,9,5,1], independent of k.

A growing admissible predecessor of a row beginning [3,0] is impossible: the growing head3 forces source head12, whose reflected output digit at the next column is at least2; that column cannot be0.

Therefore an incoming row r to u must be nongrowing. Following the original nongrowing carry equations from both endpoints yields:
r0=1, r1=10, 和 exactly the prefix alternatives
 [1,10,4,2,10] or [1,10,9,2,0].
These statements retain both true endpoint carry recurrences.

A nongrowing admissible image cannot have head1, since its source head is positive 和 its head coefficient is at least2. Consequently any incoming row a to such r must grow, with width W-1 和 terminal1.

For the true growing inverse of r[0..1]=[1,10]:
- source a0=10, ordinary carry1=1;
- r1=10 forces a1=8 or18 和 reflected cut at L-1 equal1;
- the reflected recurrence excludes a1=8, hence a1=18;
- the next growing equation gives r2>=9, eliminating the r2=4 alternative;
- r2=9 permits only a2=0 (low/high cuts0) or a2=9 (low/high cuts1);
- r3=2 then gives a3=2 or11 in the first case, 和 a3=11 in the second;
- in each case the reflected emitted digit contributing to r4 is positive: at least2 for a3=2, at least1 for a3=11.
Thus r4 cannot be0. This excludes the second r alternative.

The intended conclusion is a complete two-predecessor obstruction for u[3,0,9,5,1], rather than an asserted new finite-word predecessor. Each growing equation uses its real width L=W-1 和 true reflected cuts. Since W>=13, indices0..4 are strictly interior where required; no center or exterior identification is silently imposed.

## Original7 supply still to formalize precisely

The retained chronology is actual u@(t-7) ->NG v@(t-6) ->NG q@(t-5) ->G h@(t-4), on the same canonical witnesses. The earlier clock bound (t-7)>=100 provides two genuine older incoming steps at t-8 和 t-9 through the accepted predecessor supplier. The candidate short obstruction concerns those same rows 和 complete physical maps. It does not supply actual membership for the constructed family, 和 it is not yet a compiled actual-wrapper theorem.

Next work: formalize the all-parameter u/v carry 和 map recurrences, the short two-predecessor obstruction with all width/carry premises explicit, 和 the exact current Original7 supplier join. Keep392's pending corrections to d0e288 separate.
