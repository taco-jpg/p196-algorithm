# Arbitrary nonperiodic binary contact bands and signed rank

**PAPER PROOF; independently checked against exact integer reverse-and-add on 2044 finite inputs. Not Lean-verified. No all-time recurrence.** This generalizes the period-six species conversion in README.md to arbitrary finite contact spacing and arbitrary high-run lengths.

Take a in {0,1,2,3} and any finite binary word h_1,...,h_m beginning with 0 and ending with 1. Set virtual h_0=1, h_{m+1}=0, A_i=a+5h_i. The actual even input has folded word
    [13-a] concat_i [A_i,9,18-A_i].
It has a positive decimal realization by assigning each reflected pair the digits min(q,9) and max(q-9,0). Let b_i=h_i(1-h_{i-1}) be the rising-edge bit, c_i=h_i(1-h_{i+1}) the falling-edge bit, x_i=2A_i+b_i, eps_i=b_i-c_i. Three genuine clocks GFF give the following exact rows, with the indicated actual middle digit:

t=1 (odd, z=4-a):
    [4-a] concat_i [9+5(h_i-h_{i-1}),10+A_i,8-A_i].
t=2 (odd, z=8-2a):
    [8-2a] concat_i [9,x_i,18-x_i+eps_i].
t=3 (odd, z=(16-4a) mod 10):
    [16-4a] concat_i [
       9(1+h_{i-1}-h_i),
       2x_i+2-h_{i-1}-21h_i,
       16-2x_i+2eps_i+21h_i+h_{i+1}+delta_i
    ],
where kappa=floor((16-4a)/10) and delta_m=kappa, delta_i=0 for i<m.

In particular the first coordinate of each triple on t=3 is 0 at a rise, 18 at a fall, and 9 otherwise, with independently arbitrary numbers and spacings of contacts. The signed defect at t=2 is +1 at the start of any nonsingleton high run and -1 at its end, zero elsewhere. The prefix rank sum_{i<=j} eps_i is 0 or 1; total zero. For isolated high bits every triple has zero defect, and GF converts to exact complementary triples with both orientations and arbitrary gap lengths. Alternating h is merely one special period-six input. The arbitrary-length rank is derived, not assumed from periodicity.

## Proof by true carries

The input head is >=10, so G is forced; its incoming low carry is zero and high input from the first low coefficient is zero. The even source has final high coefficient 13-a, low outgoing carry1 and true high incoming1. The leading emitted pair is 4-a and actual odd center is 4-a. For interior triples the low stream enters A_i with1; A_i resets it to0, 9 transmits0, 18-A_i resets it to1. The high stream enters A_i with1, the 9 with1, the high coefficient with0 (except the actual last center). Thus G first emission is A_i+1+(8-A_{i-1})=9+5(h_i-h_{i-1}), second is 10+A_i, third is 8-A_i. The virtual h_0 accounts for the actual head pending digit.

The next F is forced by head <=4. On each t=1 triple the first coefficient is 4,9,14, entering low0 and high1; all three emit paired9, with low outgoing b_i. The second coefficient is high and emits 2A_i+b_i. The third is low and enters with low1 and high 1-c_i (from the next first coefficient's high carry); thus emits 18-2A_i-c_i=18-x_i+eps_i. At the actual last pair low outgoing0, and the actual odd center 4-a doubles to 8-2a without carry. This is precisely 1-c_m=0, so no terminal correction in t=2.

The next F is forced by head <=8. In each t=2 triple the second coordinate is low iff h_i=0 and the third high iff h_i=0, regardless of eps_i: for low bits x_i=2a and eps_i=0; for high bits x_i>=10 and 18-x_i+eps_i<=8. Hence q=9 has incoming low1-h_{i-1}, high h_i and yields 9(1+h_{i-1}-h_i). The second coordinate has low incoming1-h_{i-1}, high incoming1-h_i and both outgoing h_i. The third has low incoming h_i, high incoming h_{i+1}, both outgoing1-h_i, except the last high incoming is the true kappa from doubling z=8-2a. Substitution gives the claimed t=3 formula, including the actual center and its single last-coordinate correction.

All four rows are safe: t=0 and t=2 have nine; t=1 the last high-parameter triple has second or third odd if a is even, and the first low-parameter triple has one odd if a is odd. At t=3 the first high run starts with h_i=1,h_{i-1}=0, x_i=2a+11, giving the odd second coefficient 4a+3. An odd pair sum certifies nonpalindromicity for every realization, not merely the chosen representative.

The signed rank balances because each actual high run has one rise and one fall. At t=3 triple mass is
    27 + 8(h_{i-1}-h_i) + (h_{i+1}-h_i) + 2 eps_i + delta_i.
Thus the nonhomogeneous contact defects enter the weighted carry-cut identity as exact discrete divergence plus the true-center debit/correction. Across all triples the divergence sums to zero (h_0=h_m=1 and h_1=h_{m+1}=0), so total triple mass is 27m+kappa.

## Arithmetic control

The following tested all m=2..10, all 2^(m-2) interior bitstrings and four a values (2044 inputs). Actual receipt: PASS 2044 actual decimal three-clock rows.

```python
from itertools import product
def encode(q):
 return int(''.join(str(min(x,9)) for x in q)+''.join(str(max(x-9,0)) for x in q[::-1]))
def fold(n):
 s=str(n);m=len(s)//2
 return tuple(int(s[i])+int(s[-i-1]) for i in range(m)),int(s[m]) if len(s)%2 else None
def R(n):return n+int(str(n)[::-1])
k=0
for a in range(4):
 for m in range(2,11):
  for middle in product((0,1),repeat=m-2):
   h=(0,)+middle+(1,);p=(1,)+h[:-1];v=h[1:]+(0,)
   A=tuple(a+5*x for x in h);b=tuple(x*(1-y) for x,y in zip(h,p));c=tuple(x*(1-y) for x,y in zip(h,v));e=tuple(x-y for x,y in zip(b,c));x=tuple(2*u+w for u,w in zip(A,b))
   q=(13-a,)+sum(((u,9,18-u) for u in A),());N=encode(q)
   Q=(4-a,)+sum(((9+5*(u-w),10+t,8-t) for u,w,t in zip(h,p,A)),());N=R(N)
   assert fold(N)==(Q,4-a) and any(j%2 for j in Q)
   Q=(8-2*a,)+sum(((9,u,18-u+w) for u,w in zip(x,e)),());N=R(N)
   assert fold(N)==(Q,8-2*a) and any(j%2 for j in Q)
   kap=(16-4*a)//10
   rows=[(9*(1+w-u),2*j+2-w-21*u,16-2*j+2*E+21*u+V+(kap if i==m-1 else 0)) for i,(u,w,V,j,E) in enumerate(zip(h,p,v,x,e))]
   Q=(16-4*a,)+sum(rows,());N=R(N)
   assert fold(N)==(Q,(16-4*a)%10) and any(j%2 for j in Q)
   assert sum(e)==0 and all(sum(e[:i+1]) in (0,1) for i in range(m))
   k+=1
print('PASS',k,'actual decimal three-clock rows')
```

## Regeneration obligation

This gives a contact encoding with arbitrarily many balanced rank pulses and both matched extreme births, under genuine finite head/center. It does not show that the post-GFF triple bands can re-enter this binary encoding, nor that the three-clock input can be recreated from the four-stock output. A recursive return must include actual generated/removed pair counts, all phase-dependent carries and the center correction, not simply eps_total=0. The earlier four-stock conversion is a distinct longer transfer, not a recurrence. No standard-axiom Lean proof or existence witness has been obtained.
