# Original32 third4 bounds its fourth

Status: complete source with independent source-only PASS, Git blob `3bc2ce0dff8021d436a4b5063a021e522d46ed3d`. Compilation, official replay 和 endpoint audit remain pending.

## Statements

For original caps 和 each independent offset0/80/160:

1. Actual32 third4 implies actual32 fourth<=15.
2. Actual33.take3=[10,5,11] implies the SAME32.take4=[18,1,4,7].

No added width or independent high-inlet premise is used. Accepted WidthSix supplies all depths. The reviewed SecondOne theorem supplies actual32 second1; the reviewed ThirdNine theorem supplies the companion's actual32 first-three prefix. Both imported new results remain canonical-pending.

## Actual31 third inverse

The SAME31 depth2 edge to actual32[18,1] fixes actual31 second10. In the depth3 projection [8,10,z]→[18,1,4], the middle output forces (z+c)/10=1. The z9/c1 wrap gives output0. For z>=10, the last coordinate is2z+c-19=4, hence actual31 third11 和 its actual depth3 inlet1.

## The SAME30 fourth bound

Write actual30.take4=[15,a,z,w], actual31.take4=[8,10,11,T], 和 let c be actual30 highCarry at depth4. The two middle coordinate equations give a4/13 和 z7/16 after splitting their own already-bounded quotient bits.

If z7, the fourth coordinate is
`w%10+7+(w+c)/10=T`.
It is at most17. Equality17 forces w9,c1.

If z16, the fourth coordinate is
`(w+1)%10+(16+(w+c)/10)%10=T`.
Its low addend is at most9 和 high addend at most7, so T<=16.

Therefore actual31 fourth<=17. Equality17 forces actual30 third7, fourth9 和 actual highCarry30(4)=1. This implication retains both actual30 second alternatives; no unknown row periodicity is assumed.

## Actual32 fourth bound 和 equality

The SAME31 depth4 edge is [8,10,11,w]→[18,1,4,T]. Its third coordinate fixes (w+c)/10=1. The w9/c1 wrap gives T0. Otherwise w>=10, 和 the fourth coordinate is2w+c-19. Since the preceding SAME30 edge bounded w by17, T<=16. Equality16 forces actual31 fourth17 和 actual highCarry31(4)=1.

Combining the two equality implications gives actual30 prefix[15,a,7,9], with a<=18. Starting from the fixed actual low inlet1, the low carry after a is at most1, after7 is0, 和 after9 remains0. Thus lowCarry30(4)=0. The actual source high carry 和 the SAME actual31 target high carry are both1. Original30 is a nonadvancing clock1 edge. The accepted stationary dual-nine theorem at source depth4 和 target depth4 excludes this equality, proving actual32 fourth<=15.

## Fixed predecessor of actual33[10,5,11]

ThirdNine gives actual32.take3=[18,1,4]. The new conditional fourth bound supplies r<=15. On the original moving32 depth4→33 depth3 projection, the last output equation is
`r%10+(4+(r+c)/10)%10=11`.
The actual quotient0/1 split gives r7 or16; the bound excludes16, leaving the SAME32.take4=[18,1,4,7].

## Verification scope

Nine credited helper declarations, including the earlier actual31 second inverse, are exact copies. Six private symbolic lemmas are new. Every projected edge uses the actual rows 和 actual suffix carry at its own depth. The coefficient9 wraps are retained explicitly. No census, solver, constructor, Lean execution, official replay, endpoint audit or ref mutation occurred. Neither endpoint asserts a whole-A exclusion.
