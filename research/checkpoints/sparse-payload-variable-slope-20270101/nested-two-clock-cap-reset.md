# Nested-stock genuine delayed cap reset and complete two-clock classification (unit terminal difference)
2027-01-01. Continues half-rank-exit.md. Paper proof and exact executed Python regression; NOT Lean accepted. Original Lychrel196.step unchanged. No all-time closed family.

## 1. All-parameter nested stock construction

For a list of tiles, take paired digit streams low/high (both listed outside-in), beginning low=(5,9), high=(4,9). A tile is either I: (9;9), or S_k for any k>=1:
  low = 4,0^k,5,9;
  high= 5,0^k,4,9.
Concatenate independently chosen tiles on the two streams. Join low ++ optional center9 ++ reverse(high) in LSD-first order to obtain b of width f>=4. Put Q=10^f. The optional center permits both parities of f.

These are genuine strict cap exit differences, not arbitrary signed words. Construct the low half of a signed coefficient word p from (-5,0), then I=(0), S_k=(5,0^k,-5,0). Append optional center0 and reflected negatives of the low half. Define a_i=max(p_i,0), a=sum a_i 10^i. Its leading digit is 5 and units digit0, so it has exact width f. The reversed subtraction a-rev(a) has signed coefficients p. Ordinary borrow begins with low digit5 and outgoing1; the next digit9 preserves1. Each I preserves1; S_k with incoming1 normalizes exactly to 4,0^k,5,9 and exits1. Reflected signed tiles normalize with incoming1 to reverse(high), again exit1. The optional center0 normalizes to9. Final high pair normalizes to9,4, final outgoing0. Thus b=a-rev(a)>0, with b0=5. In particular N=(Q-1)(a+1) is a genuine rank-f positive seed with leading5 and units9, nonpalindromic; its next actual integer is E=Q^2+bQ-b-1, leading1 and units4.

## 2. Exact physical two-clock reset from E

As in half-rank-exit.md (v10(b)=0), Y=step(E)=(Q-1)(11Q+C), C=b-10 rev_f(b). The signed coefficients of C are d_i=b_i-b_(f-i) (b_f=0). Construct lower-half borrow bits u starting (0,0), appending I=(0), S_k=(1^(k+1),0,0); reflect to give u_0..u_(f-2) symmetric (overlap last0 if f even); set u_(f-1)=1. Direct adjacent tile comparison gives d0=5,d1=5,d_(f-1)=-5,d_f=-5, and
  d_i=5(u_(i-2)-u_i), 2<=i<=f-2.
Indeed the S_k entry gives -5 twice, interior gives0, exit gives +5 twice; I gives0. The reflected identities follow by antisymmetry; central join has only zero bits and equal adjacent 9 digits. Ordinary signed normalization gives lower f digits k_i=d_i-u_(i-1)+10u_i, with initial u_-1=0. Thus k0=k1=k_(f-1)=5, and k_i=5(u_(i-2)+u_i)-u_(i-1) internally. Since every 1-run and intervening 0-run has length>=2, isolated triples 010,101 never occur, so these digits lie in {0,4,5,9}. Reflection of u makes k_1..k_(f-1) a palindrome. The final signed coefficient is -6, hence C=-6Q+k and 11Q+C=5Q+k=5Q+10l+5, where l is a genuine (f-1)-digit palindrome with units/leading5. Therefore
  Y=5Q^2+(10l-1)Q+(Q-10l-5).
Its width is 2f+1. Because l has nonzero units, subtracting1 changes just its last digit, and exact reflection gives raw pair sums of Y:
  [10,9^(f-2),8,18,8,9^(f-2),10].
This proves Y nonpalindromic (odd pair sum9). Normalization of this raw tape gives
  Z=step(Y)=(10Q-1)*(11Q/10).
Z has width2f+2, leading1 and units0, nonpalindromic. It is a genuine larger-rank cap with e=f+1, reduced cap a'=11Q/10-1. The next section proves no higher-rank cap was reached at Y, even allowing arbitrary b. Alternatively Y could be rank f+1 only if its top f-digit block 5Q/10+l-1 were complemented by the bottom f+1 digits, forcing 10l+5=5Q/10+l, i.e. l=55...5. Our l always contains a 0 or a 4 for f>=4. E and N have digit mass9f, so no higher rank cap at either.

This is not merely fixed-offset numerical scanning: for f=4+8r, choose independently r blocks, each either four I tiles or one S_1 tile. There are 2^r distinct b, actual seeds and distinct strict exits at the same width. More general tiles allow arbitrary nested zero stocks. Their payloads coalesce at Z; this is a constructive resource and also an exact limitation.

## 3. Complete classification of safe higher-rank cap resets at the second clock after a unit-terminal strict exit

Assume f>=4, b=a-rev_f(a)>0 from an actual f-digit cap, and b0>0 (v10(b)=0). Let E,Y,Z be as above, and suppose Z nonpalindromic, divisible by 10^e-1 for any e>f, with width(Z)<=2e. Claim: necessarily e=f+1 and Z is the canonical reset in section 2, regardless of sparse/nested hypothesis.

Write 11Q+C=hQ+k, 0<k<Q, where k0=b0. Since C<0 and Y>E>Q^2, 1<=h<=10 and w=width(Y) in {2f+1,2f+2}. For signed normalization d_i=b_i-b_(f-i), borrow bits u_i are 0/1, u_-1=0, u0=0, k_i=d_i-u_(i-1)+10u_i, top coefficient -b0-u_(f-1)=h-11. Hence
  h+b0=11-u_(f-1) in {10,11}.
For the mirrored signed coefficients,
  k_i+k_(f-i)=10(u_i+u_(f-i))-(u_(i-1)+u_(f-i-1)), 1<=i<f.
In particular k1=k_(f-1)=0 would contradict u_(f-1)=1.

Let q_i be actual symmetric raw pair sums of Y, and F_j their fold modulo e. Because Z=q(10) is a multiple of 10^e-1, cyclic carries c_j with F_j=10c_j-c_(j-1) exist and lie in [0,4] (at most two physical q entries per residue, each <=18). The mirrored fold is also divisible after reversal: q(10^-1)=10^(-(w-1))*q(10) in the residue ring. Consequently 99 times the reversed cyclic carry integer is divisible by 10^e-1 (substitute the cyclic carry identity at 10^-1). Since c_j<=4, its ordinary padded digits have period dividing gcd(e,2): use gcd(99,10^e-1) and the base-ten geometric series for repeating one/two digits. Thus c is constant for e odd and alternates for e even. We may assume e<=w, since e>w implies Z=10^(w+1)-1 or Z=0 if it is divisible, both excluded.

### e>f+1
There are at least two adjacent deficient residue columns, each with one q entry, namely w-e<=j<e. In the period-2 case both parities then have F<=18. Maximum carry <=2 (F at its own parity is at least 9 times max carry), and zero forces all zero. Mixed 1,2 would give 19 in a deficient column. Therefore F is uniformly9 or18. If w odd, its true center lies in the deficient region and has even q, excluding9. If w even, h=10 with k>=11 and b0=1 by the top equation, so Y endpoints1,9 and q0=10, excluding9. Thus F=18 and every deficient q=18.

For w=2f+1, the deficient region includes f-1,f,f+1. Y's digit at f is (k-h-1) mod10, irrespective of cross-block borrow; the center digit9 forces k0=h modulo10. The top signed equation then forces h=b0=5 and u_(f-1)=1. Digit f+1 also equals9, so subtracting6 from k implies k1=0. Digit f-1 equals9 in lower block Q-k=comp(k-1), implying k_(f-1)=0 (k0>0). This contradicts the mirrored signed equation. For w=2f+2, deficient center includes f and f+1. As h=10,b0=1, digit f=(k-11) mod10=0, contradiction. Hence no higher cap rank e>f+1, including all nonlinear slopes, in this scoped two-clock regime.

### e=f+1
If w=2f+2, h=10,b0=1, endpoints1,9 force physical growth of Z to width2f+3, contradiction. Thus w=2f+1 and there is one deficient column j=f with even q_f. If e odd, uniform carry forces F=18. If e even, f odd, c_even must be even since F_odd=10c_odd-c_even=q_f is even; c_even=0 forces zero, c_even=4 would demand c_odd>=4 to keep F_even<=36 but F_odd<=18 then fails. Thus c_even=2,c_odd=1 or2. The only nonuniform possibility is F_even=19,F_odd=8. We exclude it for f>=5 (the only odd f in scope).

In the nonuniform case the center digit is4, so b0-h=5 mod10; combining with the top equation yields (h,b0)=(3,8) or (8,3), u_(f-1)=0. Write k=10l+b0. If h=3,b0=8, upper block is 10l+4. If h=8,b0=3, upper block is 10(l-1)+4; l=0 borrows across the high block and yields q0=14,q_(f-1)=18, violating F0=19, so l>0. In this latter case q0=15, q_(f-1)=4, implying l0>0 (otherwise (l-1)_0=9 and q_(f-1)>=9). With A_i=l_i-l_(f-2-i), padded to f-1 digits, q_i=9-A_(i-1) for 1<=i<=f-2 in both cases (and the same formula at f-1 with an extra -1 for h=8). The boundary F0=q0+q_(f-1)=19 gives A0=5 for h=3 and A0=-4 for h=8. Interior conditions F_i=q_i+q_(f-1-i)=18+A_i-A_(i-1) force A_i-A_(i-1)=-10 on odd i and +1 on even i. In the h=8 case A1=-14 impossible; in h=3 case A1=-5,A2=-4,A3=-14 impossible (i=3 exists). Thus nonuniform excluded.

For uniform F=18, center digit9 and top equation force h=b0=5,u_(f-1)=1. Write k=10l+5. l=0 impossible by k1=k_(f-1)=0. Now q0=10, q_(f-1)=8, forcing l0>0 and l_(f-2)=l0 from the two-block expression for Y. The same A_i difference equations, now all F_i=18, force A_i=A_(i-1)=0. So l palindrome. Hence q(Y) is EXACTLY the fixed tape in section 2 and Z the stated canonical cap. This classification concerns safe cap resets at precisely this second post-exit clock with b0>0, not longer returns or trailing-zero b. It proves that varying the entire nested payload within these hypotheses cannot preserve information through this clock.

## 4. Exact next exit and remaining constructive gap
From Z's cap a'=11Q/10-1 at rank f+1, apply the exact cap map A four times. The successive caps are 11Q/10+98, 22Q/10+87, 44Q/10+65, 88Q/10+21. All have width f+1, are 1 mod9, and are safe. The next difference is b'=76Q/10-67>0, with units3. Thus the next strict exit is unit-terminal but does not satisfy the tiled b0=5 condition. A two-clock higher cap return would require b0=5 by section3, so the simple repeated two-clock reset strategy fails uniformly at the next rank. This is a stronger blocker than finite scanning: the cap arrival and subsequent exit are both unique at each parameter, independent of the entire previous stock payload.

The remaining useful directions are delayed (>=3 post-exit clocks) resets, trailing-zero b exits, or higher-density returns carrying noncoalescent payload. The exact classification applies to arbitrary e>f at the scoped clock, not all multi-clock returns. A finite seed with all-time avoidance is NOT established. Lean/lake absent; no kernel result. Exact regression delayed-cap.py: 1511 nested tile cases (including exhaustive binary slot choices through r=8), 68571 signed difference cases f=4..8 with unit terminal difference, 7 higher cap returns all matching the unique classified target. Public and repo status still open.
