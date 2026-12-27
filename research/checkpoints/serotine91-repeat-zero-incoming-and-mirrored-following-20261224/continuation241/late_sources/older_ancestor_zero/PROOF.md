# A retained older ancestor excludes the all-zero pair-cycle segment

Status: source-only. Python DATA checks and complete audit generation are recorded separately; this module has not been compiled, replayed or admitted.

## Exact premise scope

The generic `f` and `a` are column rows. The only import is the accepted Foundation. The first endpoint has12 arguments: these rows, widths F/A, index v, actual F admissibility, A=F+1, actual F growth carry1, the full F->A column agreement, room v+2<A, A(v)=2 and A(v+2)=0. Its conclusion excludes both A(v+1)=8 and A(v+1)=17.

The room is at the existing A width, not an extra assumption v+2<F. The accepted `DecimalZeroGap.next_zero_overflow` supplies strict F interior automatically: a zero in a grown row cannot be either outer position. Its shifted vanishing digit is exactly `backOutput f F (v+1)`.

## The two exact digit constraints

Write D_i=output f i, H_i=backOutput f F i, l_i=carry f i, and b_i=backCarry f F i. All actual carry bounds used below come from admissibility.

The first growing emission gives D_v<=A(v)=2. The existing forward and backward column equations give

H_v + 10*b_v + l_v = D_v + 10*l_(v+1) + b_(v+1).

Here H_v<=9 and l_v,b_(v+1)<=1. If the integer quotient difference l_(v+1)-b_v is negative, the right-hand expression for H_v is negative; if it is at least2, H_v exceeds9. The remaining differences0/1 imply H_v<=3 or H_v=9.

At p=v+1 the zero next column gives H_p=0. The same actual column equations yield

D_p + 10*l_(p+1) + b_(p+1) = 10*b_p + l_p.

With D_p<=9 and the actual binary low/back bounds, this forces D_p=0,1 or9. The growing middle emission is exactly A(p)=D_p+H_v. Its resulting sum lies in [0,4], [9,12], or {18}; therefore8 and17 are impossible. The Lean proof isolates these three short linear deductions, with no free bit assignment search or new point census.

## Exact matched-base2 consequence

The second endpoint has14 arguments. It additionally uses actual A admissibility and the existing matched values

A(v)=2+9*carry a(A-v),
A(v+1)=8+9*carry a(A-(v+1)),
A(v+2)=0.

If the first actual A reflected carry were0, the first value would be2 and the middle value would be8 or17, contradicting the first endpoint. Since that carry is at most1, it equals1 and A(v)=11.

This removes the A(v)=2 realization of the existing Base2-return/A0 arm. It does not remove the same arm starting at A11, the separate terminal A9 branch, or any M2->M7/M9 alternative. The abstract state graph can therefore remain cyclic even though its displayed all-zero-carry cycle cannot lift through this older producer.

## Connection to the exact actual history

The f317 actual13 parent retains canonical witnesses at t-3 and t-2, A=F+1, carry(columnSum f F)F=1, and exact nextColumns agreement from those SAME F columns to those SAME A columns. Substituting `columnSum f F` and `columnSum a A` supplies the generic rows; canonical admissibility supplies their bounds.

For an existing prior pair r<pairCount, set v=k+2*r. Its record, selected witness and pairCount are not changed. The retained strong stop room `(k+2*pairCount+1)+2<E`, together with E=A+1, gives v+2<A. The actual Base2-return/A0 branch then supplies the three coefficient hypotheses. There is no new selected inequality, witness, first-U9 assumption, or original13 domain premise.

The exact supplied cycle and its projected transition graph are preserved separately as packet a7266caf21a08ff8ee0011f2c06b318c9e2d80f5. That packet deliberately claims local profile feasibility only. The present older-F obstruction is a new source candidate that addresses its omitted producer relation, not a change to the earlier frozen cycle evidence.
