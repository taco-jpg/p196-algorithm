# Necessary scalar cases for the 7114 fourth-column chain

Status: SOURCE_ONLY_UNCOMPILED. The Lean fragment has one private declaration, classify_7114_fourth_scalars. It uses the supplied lower bound16 as an input 和 does not reprove the accepted FurtherGrowthBound result.

The symbols x,y,z,u,v denote C(3),D(3),E(3),F(3),Q(3). The inlets a,b,c are the actual C,D,E carries at W-4; d is the F carry at W-3, which is its fourth inward cut because F has width W+1. This scalar lemma does not construct those physical bindings.

## Exact assumptions

All nine variables are Nat. Assume 16<=x<=18, y<=18, z<=18, a,b,c,d<=1, 和:

- y=(x+1)%10+(x+a)%10
- 1=(y+b)/10
- z=(y+1)%10+(y+b)%10
- 1=(z+c)/10
- u=z%10
- 0=(u+d)/10
- v=(u+1)%10+(u+d)%10
- v is in {8,9,17,18}.

## Conclusion

The common conclusion is a=1. Exactly the following necessary alternatives remain:

| x | y | z | u | v | b | c | d |
|---:|---:|---:|---:|---:|---:|---|---:|
|16|14|9|9|9|0|1|0|
|17|16|13|3|8|0|either bit|1|
|17|16|14|4|9|1|either bit|0|
|18|18|18|8|17|1|either bit|0|
|18|18|18|8|18|1|either bit|1|

The final two rows are grouped into one x=18 branch in Lean. The existing bound c<=1 remains an input; no extra restriction on c is derived in the x=17 or x=18 branches.

## Elimination of a=0

For x=16, the equations give y=13 和 z=7+b. Then z+c<=9 contradicts 1=(z+c)/10.

For x=17, they give y=15, z=11+b, u=1+b, 和 v=3+2*b+d. Thus v lies between3 和6, outside the permitted set.

For x=18, they give y=17, z=15+b, u=5+b, 和 v=11+2*b+d. Thus v lies between11 和14, again outside the set.

## Remaining branches

With a=1, y is14,16,18 according to x.

At x=16, b=1 would give z=10, u=0, 和 v=1+d, so b=0. Then z=u=9; the E quotient forces c=1, the zero F quotient forces d=0, 和 v=9.

At x=17, b=0 gives z=13, u=3, v=7+d, so d=1 和 v=8. With b=1, z=14, u=4, v=9+d, so d=0 和 v=9.

At x=18, b=0 would give z=17, u=7, v=15+d, excluded. Therefore b=1, z=18, u=8, 和 v=17+d.

These are consequences of the displayed correlated scalar equations. They do not assert that every surviving scalar branch extends to a complete physical trajectory. No seed search, physical-wrapper proof, future-product proof, or native Lean invocation was performed.
