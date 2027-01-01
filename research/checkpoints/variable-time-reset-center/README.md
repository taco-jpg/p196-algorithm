# Variable-time recharge: center-contact and central-zero genealogy

Status: exact mathematical constraints on resetting the stated recharge family, not a Lean-checked addition and not an existence proof. Source words from MultiwallRecharge blob 46e7fa07eba49cd88a456e5e7a2d902f28186f17 and MultiwallRechargeEndpoints blob 75932ab0c391ae32e8d3db6969a8e54d49e7dc61.

## Parameter reduction
The proposed even entry X(k,u,v) is P0 9^(15+u) W0 18^(6k+13) rev(W0) 9^(15+v) comp(W0) 0^(3k+7). The odd endpoint Y(a,b) has A139 18^a M139 0^b S139 and raw center 2, with a=6k+48+u and b=6k+50+v. There are only two endpoint degrees of freedom; k can be absorbed in u,v. Every a>=48,b>=50 is also reached by the verified 139-clock map using parameters a-30,b-32. The entry has 256+9k+u+v folded pairs, the output has 181+a+b, so the stated variable-time width gain is 6k+47 physical digits. Disjoint entry and endpoint families do not by themselves give a backward cover.

## Physical carry convention
For a positive N-digit input with units-first digits d_i, set r_i=d_i+d_(N-1-i); the folded row q is the first floor(N/2) raw sums with an optional even raw center. Output digits e_i=(r_i+c_i) mod 10, c_(i+1)=floor((r_i+c_i)/10), c_0=0; c_i in {0,1}. A final carry adds one digit. Let g=0 or 1 be actual width growth.

## Theorem 1 (zero-buffer persistence with inner residue)
If q has a zero interval [L,R] of length >=3, its flat child interval [L+1,R-1] is zero and its growth child [L+1,R] is zero. For a nonempty child the digit sum mod 9 strictly inward of the child is twice the old inward digit sum mod 9.

Proof: In a flat clock, e_i and e_(N-1-i) for L<i<R have zero raw entries and zero preceding raw entries. A raw zero clears any carry. In a growth clock, e_i and e_(N-i) for L<i<=R have raw entries q_i,q_(i-1) and preceding raw entries q_(i-1),q_i, also all zero. The child formulas therefore use the actual width and actual center. In the flat case the new inward digit interval is [R,N-R-1]; in the growth case it is [R+1,N-R-1]. Both include the old inward interval [R+1,N-R-2] plus raw zeros. Carry entering and leaving the new inward interval is zero, by the neighboring zero raw entries. Summing e_i=r_i+c_i-10*c_(i+1) gives sum(e_i)=sum(r_i) mod 9, which is twice the preceding inward digit sum. QED.

In Y, the payload S139 plus actual center digit 1 has digit sum 337+1=338=5 mod 9. A tracked core after T clocks, G growth clocks, has length b-2T+G and inward residue 5*2^T mod 9 while length >=2. The residue never vanishes. It is impossible for this surviving core to be terminal, because there is a positive inward digit. The finite words P0,W0,rev(W0),comp(W0) have no adjacent zeros; the joins before the terminal run cannot create adjacent zeros. In every X the only zero run of length >=2 is terminal. Hence any physical reset Y -> X(k',u',v') necessarily satisfies 2T-G >= b-1 = 6k+49+v. In particular T>=3k+25. This concerns disappearance of the guaranteed two-cell interior buffer, not necessarily every original zero digit.

## Theorem 2 (central-zero genealogy, all widths)
If the output has a centered block of L>=3 consecutive zero digits, the input has a centered block of L+g raw sums uniformly 0 or uniformly 9. The latter requires even input width.

Proof: On an output-zero interval, the only possible triples (raw,in-carry,out-carry) are (0,0,0),(10,0,1),(9,1,1). Its raw word is all 0, all 9, or 0^p 10 9^q. Any symmetric subinterval of length >=2 must be uniform 0 or 9: a sole 10 would be forced to be centered, but then its left and right values differ; a 0/9 switch without 10 is impossible. Let [l,h] be the centered output zero interval, l>=1 by positivity. For g=0 the interval is input-symmetric. For g=1, h=N-l, and [l,h-1] is input-symmetric of length L-1>=2. If uniformly zero, the incoming carry c_l=0 and c_h=0. Zero output at h forces r_h=0 or 10; 10 would imply r_(l-1)=10 by symmetry, forcing c_l=1, contradiction. Thus r_h=r_(l-1)=0. If uniformly nine, c_l=c_h=1 and zero output at h requires r_h=9, hence r_(l-1)=9. The extended symmetric block has length L+1. A raw center of an odd input is even and cannot equal 9. QED.

At Y the actual center is 1, so a centered zero block does not exist. A reset target X(k',u',v') has B=3k'+7 terminal zero pairs. Trace its centered zero block of physical length 2B backward using Theorem 2. At each step its ancestor length increases by g, until an all-nine raw ancestor is found; otherwise the zeros would reach Y, contradiction. There must be an even earlier row s<T with a terminal raw-nine stock of >= B+G_(s,T)/2 folded pairs. Growth count is even between the even ancestor and even target. In particular at least seven centered nine pairs are mandatory, and if k'>=k at least 3k+7. This gives a contact-specific scalable necessary precursor, not sufficient closure.

## Independent exact finite checks
The companion scan.cpp propagates original carries and checks these invariants on sampled trajectories. Compile with g++ -std=c++17 -O3 -Wall -Wextra scan.cpp -o scan and run ./scan (assertions enabled). Each horizon is 2*max(a,b)+256, with repetitions counted as runs. The 18 sample macro checks use k=0..5 and (u,v)=(0,0),(2,9),(10,1).

Observed:
- 2809 grid runs (a=48..100,b=50..102), 1193081 rows, maximum even centered-nine physical length 8.
- 303 rays (k=0..100, balanced and both 2:1-scale directions), 410771 rows, maximum even centered-nine length 8.
- 202 extreme skew runs (k=0..100 with one stock held at its base width), 193314 rows, maximum even centered-nine length 6.
- Total 3314 runs, 1797166 rows, no exact reset, no full P0 prefix (maximum 48/53), no palindrome hit in these finite horizons. Maximum centered-zero physical length 7; maximum ordinary nine run 9 pairs. Minimum required centered-nine length is 14 physical digits.

Neither the finite experiments nor the constraints exclude every delayed/different-family reset. The important next construction target is a contact producing an even centered-nine stock whose width scales with k, or a genuinely different restart family preserving a nonzero center payload. No Lychrel existence claim.
