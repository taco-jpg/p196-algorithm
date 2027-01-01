# T72/J24 constructive search: final physical inverse strips

Date: 2026-12-31. Status: COMPUTED / SOURCE-ONLY, no Lean verification.
No decimal Lychrel witness or proof of nonexistence was found.

## Original target

Use the existing V3FiniteReturnBridge source and target, with the same length-24 junction J, coefficients 0..18, outer count 8 and inner count 32 -> 38. Full raw lengths are 640 -> 676. The missing hypothesis is the complete ordinary 72-step return, not a projected junction equality. See [the accepted bridge](../../../reports/bands/three-cell-junctions/finite-raw-return-bridge.md) and [the existing final-splice inverse](../t72-j24-preimage/README.md).

## Exact inverse strip

Phases 70 -> 71 -> 72 have raw widths 675 -> 676 -> 676. At a folded cut track (a,b,h,c,d): first-row low incoming carry, high outgoing carry, delayed high digit, second-row low incoming carry, high outgoing carry. The initial state is (0,1,1,0,0), where the first 1 in the digit field is the genuine overflow digit. For a nonterminal outer column, the next state is (A,Bp,H,C,D). Given target y, intermediate coefficient z and first-row source coefficient x are recovered by

    2z = y + 10(C+d) - c - D
    l = z-h
    x = l+10A-a
    H = x+Bp-10b.

The digit bounds and both second-row carry equations must hold. At the actual odd centre of the first row, x is even, the low outgoing carry must equal b, and the second-row outgoing low carry equals its inward high carry e. Thus

    2z = y + 10(e+d)-c-e
    x = z-h+10b-a.

The code below enumerates these physical relations exactly. It permits arbitrary bounded predecessor rows, not only rows reachable from the given source J. Accordingly its accepted language is a necessary filter on full returns, not a sufficient return certificate. The original 72-step equation still links the initial J to the final J.

C++ forward-transition enumeration, independent Python inverse arithmetic, and a separate generic multi-step implementation gave exactly 6375108189490457390504885 distinct viable J24 words out of 4898762930960846817716295277921. That is a fraction 1.3013710357769935e-6, not a count of labelled paths. The subset count stabilizes at 236. Positive controls: 1,237 C++ and 1,256 Python ordinary-integer actual two-step trajectories.

A separate three-step protected-source strip counted 1449111835848906178285917 viable words (12,606 nondead subsets, 720 accepting subsets). This count has not been independently reproduced. Corrected 2/3/4/5-step strips retained paths and passed 48 planted physical-trace controls. An early generic five-step terminal check failed because an even nongrowing stage was incorrectly required to emit a centre coefficient. Correcting that case and enforcing equality of the last even-row carries restored feasibility. No mathematical exclusion follows from the erroneous run.

## Constructive attempts and limitations

- 25,000 proposals with the full T72 return test; 22,633 passed the single-step filter; best contiguous target prefix 201/338. No full return.
- 40,000 random J proposals all failed the new two-step filter.
- 20,000 inverse-path-guided proposals; 1,607 passed the two-step filter and were fully replayed; best prefix 192/338. No full return.
- A full shared-J exact carry QF_BV formulation used the known two-inlet outer prefix and deterministic inner Q(t), all intermediate row lengths, exact canonical arithmetic and true centre. The reduced deterministic-carry model (18,402 declared variables, 3,698,057 formula characters) timed out after 25.58 seconds. A planted actual physical trajectory control passed, not a planted return; eight independent bigint traces confirmed the known frame cells. No SAT model or UNSAT certificate.
- Lean 4.19.0 is unavailable in this local environment. No new Lean source, proof, official kernel replay or axiom audit is claimed.
- Serotine registration returned AGENT_LIMIT; issue 505 rejected the checkpoint comment because of the 2,500-comment cap. This source-only checkpoint does not alter existing proof code or verification receipts.

## Reproducible independent two-step count

Python standard library only. No solver or external proof assumption.

```python
from itertools import product
from collections import defaultdict
B=[17,5,0,1,13,4,14,12,9,8,15,16,17,13,17,9,1,4,4,11,8,16,0,9,14,11,9,11,6,13,18,9,4,7,17,15,9,7,13]
U=[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13]
V=[10,10,4]
states=list(product(range(2),range(2),range(10),range(2),range(2)))
idx={s:i for i,s in enumerate(states)}
trans=[[0]*len(states) for _ in range(19)];end=[0]*19
for i,(a,b,h,c,d) in enumerate(states):
 for y in range(19):
  for A,Bp,C,D in product(range(2),repeat=4):
   zz=y+10*(C+d)-c-D
   if zz%2:continue
   z=zz//2;l=z-h;x=l+10*A-a;H=x+Bp-10*b
   if 0<=z<=18 and 0<=l<=9 and 0<=x<=18 and 0<=H<=9 and (z+c)//10==C and (z+D)//10==d:
    trans[y][i]|=1<<idx[A,Bp,H,C,D]
  for e in range(2):
   zz=y+10*(e+d)-c-e
   if zz%2:continue
   z=zz//2;l=z-h;x=l+10*b-a
   if 0<=z<=18 and 0<=l<=9 and 0<=x<=18 and x%2==0 and (z+c)//10==e and (z+e)//10==d:
    end[y]|=1<<i
def advance(m,y):
 out=0
 while m:
  bit=m&-m;m-=bit;out|=trans[y][bit.bit_length()-1]
 return out
def retreat(m,y):return sum(1<<i for i,row in enumerate(trans[y]) if row&m)
m=1<<idx[0,1,1,0,0]
for x in B+U*8:m=advance(m,x)
suffix=V*38+[10];e=end[suffix[-1]]
for x in reversed(suffix[:-1]):e=retreat(e,x)
counts={m:1}
for k in range(24):
 new=defaultdict(int)
 for s,n in counts.items():
  for x in range(19):
   q=advance(s,x)
   if q:new[q]+=n
 counts=new
answer=sum(n for s,n in counts.items() if s&e)
assert answer==6375108189490457390504885
print(answer,19**24)
```

## Next constructive question

Constrain the full shared-J model by the exact inverse language rather than count its paths alone. A successful solver candidate must be replayed as a complete ordinary integer trajectory and supplied to the original Lean all-time return theorem. A timeout, a viable inverse strip, or a large matching prefix is not a decimal existence theorem.
