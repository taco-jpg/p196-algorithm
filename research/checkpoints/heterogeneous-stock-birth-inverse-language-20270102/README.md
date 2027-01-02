# Exact heterogeneous-stock birth inverse language (2027-01-02)

Status: paper proof and executed Python controls; no accepted decimal existence proof, no Lean verification. Intake latest listed commit 69547bcba1e85a0faa374746841d23ea5e642068; README unresolved; requested terminal-scalar-front checkpoint at 2988f90fd609a1841e5451016ae96a8bb506e15d and unchanged LychrelDigitSums definitions read. Lean toolchain is v4.19.0; lean --version and lake --version each returned 127. Serotine join rejected AGENT_LIMIT; no other agents modified.

## Exact new all-width inverse language

Recover the physical positive nine-clock birth from adaptive-two-guard-pumping-20270102. Its first actual G output is the folded row
`P^(k+3) T`, P=(9,14,6,1), T=(9,14,14,9,7), absent center, for every k>=0. Its source has odd width, actual center digit 8. Instead of requiring a single periodic predecessor, enumerate **every** folded predecessor of this G output with the genuine overflow.

State (l,h,d) records the incoming low carry, outgoing high carry, and previous emitted high digit. Start (0,1,1); the 1 is the actual new leading digit. For each nonterminal target coefficient b choose a in 0..18 (first a>0) and next high carry H in {0,1}. Compute (L,u)=divmod(a+l,10) and (h0,v)=divmod(a+H,10). Require h0=h and u+d=b. Transition to (L,H,v), labeled a. At the terminal coefficient 7, choose a real decimal center c with (h0,u)=divmod(2c+l,10), h0=h, u+d=7. This is necessary and sufficient: both carry chains and the actual center are exactly reconstructed, and the high overflow is fixed to 1, not guessed. Every accepted labeled path gives a canonical positive integer (split each pair as min(a,9), a-min(a,9)). Every folded predecessor determines a unique actual carry path, so path counts are counts of distinct folded rows and centers, not multiplicities of arbitrary carry assignments.

After the first P, only states S=((0,0,0),(0,1,1),(1,1,0)) survive, with row vector (4,4,2). The exact P transfer on these states is M=((2,2,1),(4,4,2),(4,4,2)); no edges outside S survive a complete block. Thus (4,4,2)M=8(4,4,2). The tail acceptance vector, including the actual center check, is (3,5,5). Hence for every k>=0 the exact number of G predecessors is
`(4,4,2) M^(k+2) (3,5,5)^T = 2688 * 8^k`.
All next integers are nonpalindromic: target outer coefficient 9 forces first low emitted digit 8, whereas the actual leading digit is 1. Subsequent dynamics depend only on the full folded row and true center, not the erased digit split. By the previous guarded macro, each of these predecessors gives the same nine-clock positive birth, with one extra output copy of (12,8,12,16). This strictly broadens the source from homogeneous periodic stock to a regular language with exponential branching. In particular, independent changes 5->14 at the second column of each (18,5,10,9) tile are allowed, even in an arbitrary nonperiodic mixture; the G cancellation identity is already known (carry-gauge-funnel), but this exact complete inverse language and its count are the new result.

## Results and limits

Independent direct integer replay: all 2688 k=0 predecessors, 24192 safe actual clocks; 1000 mixed-species examples with k=0..20, 9000 more safe clocks. Transfer recurrence checked at 101 exponents k=0..100; induction via exact matrix proves the count at every exponent. Targeted continuation of the original adaptive quotient checked 2164 clocks before normalized width 2001, minimum reserve offset -382; only the initial clock hit the target family. Base outputs were safe over that prefix. This is not infinite safety, and the aliases coalesce rather than providing independent future trajectories.

Next target: synthesize a macro whose output belongs to this complete inverse language with positive net reserve (rather than requiring a literal periodic root). This would close the original physical nine-clock birth; currently no return is established. Use exact carry-state path labels and preserve the real center. No DFA lower-bound or fixed terminal extreme-stock search.

## Compact reproduction of the exact matrix and count (Python 3)

```python
from collections import defaultdict
P=(9,14,6,1); T=(9,14,14,9,7)
S=((0,0,0),(0,1,1),(1,1,0))
def edges(s,b,first=False):
    l,h,d=s
    for a in range(int(first),19):
        L,u=divmod(a+l,10)
        if u+d!=b:continue
        for H in (0,1):
            h0,v=divmod(a+H,10)
            if h0==h:yield (L,H,v),a
def transfer(V,seq,first=False):
    for i,b in enumerate(seq):
        U=defaultdict(int)
        for s,n in V.items():
            for t,a in edges(s,b,first and i==0):U[t]+=n
        V=dict(U)
    return V
def ends(s):
    l,h,d=s
    return [c for c in range(10) if divmod(2*c+l,10)==(h,7-d)]
v=dict(zip(S,(4,4,2)))
assert transfer({(0,1,1):1},P,True)==v
for s,r in zip(S,((2,2,1),(4,4,2),(4,4,2))):
    assert transfer({s:1},P)==dict(zip(S,r))
assert transfer(v,P)=={s:8*n for s,n in v.items()}
assert tuple(sum(n*len(ends(t)) for t,n in transfer({s:1},T[:-1]).items()) for s in S)==(3,5,5)
def preimages(k):
    V={(0,1,1):[()]}
    for i,b in enumerate(P*(k+3)+T[:-1]):
        U=defaultdict(list)
        for s,ws in V.items():
            for t,a in edges(s,b,i==0):U[t].extend(w+(a,) for w in ws)
        V=U
    return [(w,c) for s,ws in V.items() for c in ends(s) for w in ws]
def canonical(q,c):
    a=[min(x,9) for x in q];b=[x-y for x,y in zip(q,a)]
    return int(''.join(map(str,a+[c]+b[::-1])))
def fold(n):
    s=str(n);m=len(s)//2
    return tuple(int(s[i])+int(s[-1-i]) for i in range(m)),int(s[m]) if len(s)%2 else None
def macro(n,k):
    for i in range(9):
        n+=int(str(n)[::-1]);assert str(n)!=str(n)[::-1]
        if i==0:assert fold(n)==(P*(k+3)+T,None)
    F=(4,13,6,12,8,12,16,12,8,12,16,7,3,16);W=(12,8,12,16)
    assert fold(n)==(F[:7]+W*(k+1)+F[7:],1)
A=preimages(0);assert len(A)==2688
for q,c in A:macro(canonical(q,c),0)
print('PASS exact matrix, all base aliases and nine-clock macros')
```
