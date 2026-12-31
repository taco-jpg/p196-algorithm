# Exhaustive incoming paths for the SAME tiled oldest word

Status: SOURCE_ONLY_UNCOMPILED. Native, host, provider, branch, fixed-parameter word search 和 table expansion: zero.

## Exact endpoint

For arbitrary k, M 和 x, let B=11*k+11 和 L=264*k+261=24*B-3. The public theorem complete_incoming_iff states:

CompleteIncoming k M x iff
M=L 和 there exists choice:Nat→Bool such that
choice(t)=choice(B-1-t) for every t<B,
和 x(i)=predecessorProfile(choice(i/24))(i%24) for every i<L.

CompleteIncoming retains Admissible M x, nextWidth x M=L, 和 the complete same-word map nextColumns x M i=oldest k i at every i<L. The reverse direction derives all of these; they are not assumptions of the choice path. Growth is excluded by the previously preserved genuine head10/second18 theorem.

The two profiles are exactly the previous false/true profiles, without changes:
false: [5,9,0,1,0,5,9,14,0,12,18,12,0,14,9,5,0,1,0,9,5];
true:  [5,9,0,1,0,5,14,13,10,12,8,12,10,13,14,5,0,1,0,9,5].
Each is zero at offsets21,22,23. The last block ends after offset20.

## Necessity does not assume a separator reset

The new Foundation-only core defines e_i=(c_(i+1)+c_(L-i))%2 from actual carries. It derives the reflected inlet/outlet equations 和 the two-step recurrence
c_(i+2)=(c_i+A_i+e_(i+1))%2.
A reset1 can occur only at a target9, hence only offsets6 or14 in each block.

The physical target0 rule is only c_i<=c_(i+1). It permits the source9 stock with both incoming/outgoing carries1. That case is not discarded locally.

At a block beginning with its derived inlet pair0,0, keep a=e_(24t+6) 和 b=e_(24t+14) separate. The complete neighboring profile yields:
c_(24t+20)=0,
c_(24t+21)=(a+b)%2.
For an interior block, target20=10 和 e_(24t+21)=0 force c_(24t+22)=0. The target0 gate at21 then forces c_(24t+21)=0. For the final truncated block, the genuine terminal condition supplies this zero directly. Binary a,b therefore satisfy a=b. The remaining zero cells propagate c_(24(t+1))=c_(24(t+1)+1)=0. This proves every seam inductively from the actual initial c0=c1=0, without assuming the constructors' reset pattern.

Only after local equality is established does whole-word reflection impose the opposite-block choice equality. Choice=true corresponds to reset0; choice=false corresponds to reset1.

## Sufficiency 和 center

The construction permits arbitrary block choices satisfying reflection. An induction on every actual carry index proves the profile formula, including a change of choice across a block seam. No periodicity or reset hypothesis is required. Positivity, coefficient bounds, full reflection, true center, terminal0 和 every target column follow.

The true center is 132*k+130. At even k it is8 or18 according to its block choice; at odd k it lies in the genuine zero separator 和 equals0. Every case is even. Choices are unique on the finite block range because source offset6 is9 versus14. No uniqueness outside the physical word is asserted.

## Original FwdW3 和 age checks

Only two exact unchanged original-table lookups were performed:
[10,18,0], code10811 -> Some0;
[5,9,0], code8835 -> Some0.
The second triple's third0 is first derived from the actual index2 equation, ordinary carry2=0 和 reflected carry(M-2)=0. It is not guessed from the constructors.

The hypothetical oldest clock age=2L-2 makes both oldest 和 immediate parent at least100, L>=47, satisfies their original numeric196 bounds 和 the strengthened (age-100)+188<=4L+1 bounds. These are compatibility statements, not actual clocks or occurrence.

## Dependency qualification

The historical OddFlatMaskReduced3791e411 和 OddNineFreeFlatfbeb86c0 are genuine whole-read source prior work. FullFlatInverseMask defining-source/audit/object/owner custody remains missing. The selected source imports neither historical module; the minimal physical mask argument is a new current formalization from the held Foundation.

The forward a161 family 和 two-constructor 5e487 family remain literal source-only dependencies. Their full nine forward maps are unchanged. Original accepted FwdW3 provider provenance is retained, with no provider execution.

## Exact remaining actual gap

The equivalence covers all admissible complete paired-coefficient physical parents at this one incoming step. It does not show that a chosen parent has a specific canonical decimal digit realization required by an already supplied actual row, or that it occurs in orbit196. Neither original FwdW3 membership nor the inspected age inequalities excludes the family. A seed-specific actual ancestry condition, beyond these necessary coefficient-word conditions, remains required. No original branch or global P196 claim is closed.
