# P11 ordered-stock variable-time physical recharge

Status: computational and paper-proof checkpoint, not Lean-kernel-checked. Decimal Lychrel existence remains open. No alternate arithmetic, added axioms, or claim of a repeatable finite seed.

Original arithmetic: [FoldedCarryTransducer/Definitions.lean](../../../lean/P196/FoldedCarryTransducer/Definitions.lean), [LychrelDigitSums.lean](../../../lean/P196/Foundations/LychrelDigitSums.lean). P11 exterior from [NestedBand/WireNoGo.lean](../../../lean/P196/NestedBand/WireNoGo.lean), exact headP11. The P11 wall was independently recovered by adapting the exact local transfer graph in [p53-t8-direct-closure](../p53-t8-direct-closure/p53_t8_direct_closure.py) to clock 00001110001, low stream 00111010011, full growth displacement. A path of length 30 to matched18 was found; its final redundant 18 was removed to give W29. Graph search stopped at depth 100, so no all-width negative result is asserted for P11. The physical traces below are independent of graph-search completeness. Global novelty has not been established.

## Exact family and endpoint

P = [1,3,7,7,5,5,7,9,12,11,3,2,6,3,15,7,2,7,11,12,11,5,4,6,14,9,9,4,4].

W = [14,14,9,9,4,12,14,13,7,6,7,11,16,11,3,15,12,16,15,7,6,9,11,13,13,11,11,15,17].

Write C=18-W coefficientwise and F(m,n,a,b)=P·9^m·W·18^a·reverse(W)·9^n·C·0^b, even center. All exponents are run lengths.

* Thick 11-clock return for m,n>=9, a>=6, b>=4: F(m,n,a,b) -> F(m+4,n+4,a-4,b-2).
* Separate thin 11-clock bridge for m,n>=9: F(m,n,5,3) -> F(m+4,n+4,1,1).
* 60-clock contact for m,n>=9: F(m,n,1,1) -> A·18^(m+22)·M·0^(n+23)·S, true center coefficient 18.

A = [9,14,5,2,3,2,7,6,7,15,17,8,11,6,14,15,10,7,6,4,2,4,7,5,4,12].

M = [17,15,7,2,10,8,4,8,10,9,10,9,11,13,10,14,9,2,4,7,6,6,7,4,2,9,14,10,13,11,9,10,9,10,8,4,8,10,2,9,9].

S = [2,8,10,8,9,11,9,11,10,5,4,4,9,6,0,9].

For any k,u,v>=0, begin at F(9+u,9+v,4k+1,2k+1). For k>=1 iterate thick return k-1 times then thin bridge. For k=0 neither is necessary. The 60-clock contact then yields A·18^(31+u+4k)·M·0^(32+v+4k)·S with true center 18 after 11k+60 actual clocks. Extreme-stock gain is 61+u+v+2k. The original first coefficient is 1, so every source realization is nonpalindromic at time zero. Each emitted row is safe by a literal unequal digit pair.

### Why the arbitrary parameters are valid

At an original physical transition whose complete State equals its next State (overflow, low, high, delay, started), insert arbitrary copies of the very same transition. Its ports are unchanged, so the remaining original walk including its true terminal is unchanged. Its emitted pair is duplicated. Every original unequal emitted digit pair remains. Simultaneous independent insertions are valid. The 11-step base (9,9,6,4) tracks all four stocks to the corresponding final runs; base (9,9,5,3) tracks the two nine stocks separately; base (9,9,1,1) tracks them separately through all 60 contact clocks. Induction on the physical clocks gives the stated parameter families. The data can be translated using the original RunCoverPhysical and RunCoverStretch interfaces; no strict Lean compilation or kernel replay was available in this session.

## Ordered affine closure, not restricted to componentwise positive drift

For any exact safe T-clock same-template return, track arbitrary independent stock insertions at actual self-loops. Each inserted count goes to exactly one emitted homogeneous run, may merge, and cannot cross another count. Keep a set of variable runs closed under the transport p, and require zero drift on the other runs. For every x>=0 the macro maps base lengths b+x to b+d+Ax, where A[p(i),i]=1 and other column entries vanish. If x0>=0 solves d+A*x0>=x0, nonnegativity of A proves closure of x>=x0. This is sufficient for existence: every step of every macro remains safe, and starting after the first safe operation yields a finite positive seed.

Transport p is nondecreasing in the spatial order. Its cycles are fixed points (if p(i)>i then subsequent iterates stay >=p(i)>i, and conversely for p(i)<i). No fixed macro with independently tracked variables can swap two stocks. For each nonfixed vertex, sum d on its incoming tree, including that vertex; for a fixed root sum over its entire basin. The inequalities have a nonnegative integer solution iff every such sum is nonnegative. Necessity follows by summing the inequalities over each subtree. Sufficiency: choose the subtree sum as x at every nonfixed vertex, zero at fixed roots. This rejects thick P53/P11 returns: depleting fixed stocks have no positive incoming subsidy. It does not exclude variable-time contacts or dependent-parameter families.

## Discovery scope

* Direct ordinary decimal integer versus folded check: 30,000 random integers. 10,000 simultaneous pump trials, 54,469 nonzero insertions. All passed.
* Generic structured scout: 20,000 seeds / 5,461,903 exact clocks, no componentwise growing same-skeleton return; independent 30,000 seeds / 8,217,379 clocks, no same-skeleton return with exact short-run lengths. Horizon 600, 120-run cutoff.
* P53: independent exact period-12 graph recovered W51, from length54 path by trimming two leading nines and last 18; complete 82,796-cut graph, no matched0 endpoint for that particular orientation. Reproduced known T24 drift (+6,-6,+6,-3). 2,000-seed contact scout / 1,099,927 clocks / 7,810 affine checks, all period24, no witness.
* P11: 3,000-seed mixed multiwall scout / 1,950,000 clocks / 17,264 affine checks, all period11, no witness. a,b in 1..4 with m=n=120 showed giant extreme-stock contacts and eventual loss of the giant regions during 500 clocks. No renewable return found.
* Exact one-sided matched18 ray from A: no repeated exterior prefix in 2500 clocks, prefix length 1288 from 26, 1013 growth events. From the true odd center the maximum halfwidth increase is 507; exterior alone consumes 755 more columns than that growth. Finite diagnostic, not all-time impossibility.

A real reset from A/18/M/0/S to an indefinitely renewable family is still missing. Arbitrarily long finite safe traces with parameter-dependent starting width do not prove decimal Lychrel existence.

## Standalone replay of the 82 literal physical transitions

Save the following as check.py and use Python 3.10+. This compact reproducer checks the exact full state at each stock loop, the actual emitted digit pairs, the true center, and the endpoints. It is a discovery-level replay, not a Lean proof.

```python
from itertools import groupby
P=(1,3,7,7,5,5,7,9,12,11,3,2,6,3,15,7,2,7,11,12,11,5,4,6,14,9,9,4,4)
W=(14,14,9,9,4,12,14,13,7,6,7,11,16,11,3,15,12,16,15,7,6,9,11,13,13,11,11,15,17)
C=tuple(18-v for v in W)
A=(9,14,5,2,3,2,7,6,7,15,17,8,11,6,14,15,10,7,6,4,2,4,7,5,4,12)
M=(17,15,7,2,10,8,4,8,10,9,10,9,11,13,10,14,9,2,4,7,6,6,7,4,2,9,14,10,13,11,9,10,9,10,8,4,8,10,2,9,9)
S=(2,8,10,8,9,11,9,11,10,5,4,4,9,6,0,9)
def source(m,n,a,b):
    return (P+(9,)*m+W+(18,)*a+W[::-1]+(9,)*n+C+(0,)*b,None)
def runs(q):
    colors=[]; lengths=[]; idx=[]
    for v,it in groupby(q):
        l=sum(1 for _ in it)
        idx += [len(colors)]*l
        colors.append(v); lengths.append(l)
    return colors,lengths,idx
def edge(row):
    q,c=row; n=len(q); lo=[0]*(n+1); hi=[0]*(n+1)
    assert q[0]>0 and all(0<=v<=18 for v in q)
    assert c is None or c in range(0,19,2)
    for i,v in enumerate(q): lo[i+1]=(v+lo[i])//10
    hi[n]=lo[n] if c is None else (c+lo[n])//10
    for i in range(n-1,-1,-1): hi[i]=(q[i]+hi[i+1])//10
    g=hi[0]; delay=1 if g else -1
    states=[]; pairs=[]
    for i,v in enumerate(q):
        states.append((g,lo[i],hi[i],delay,i>0))
        a=(v+lo[i])%10; b=(v+hi[i+1])%10
        pairs.append((a,delay if g else b))
        delay=b if g else -1
    states.append((g,lo[n],hi[n],delay,n>0))
    if not g: oc=None if c is None else 2*((c+lo[n])%10)
    elif c is None: oc=2*delay
    else: pairs.append(((c+lo[n])%10,delay)); oc=None
    assert any(a!=b for a,b in pairs)
    return (tuple(a+b for a,b in pairs),oc),states
def stockcuts(m,n,a,b):
    return [len(P),len(P)+m+len(W),len(P)+m+len(W)+a+len(W),len(source(m,n,a,b)[0])-b]
def trace(m,n,a,b,T,variables):
    row=source(m,n,a,b)
    idx=runs(row[0])[2]
    f={j:idx[stockcuts(m,n,a,b)[j]] for j in variables}
    for t in range(T):
        out,states=edge(row)
        ii=runs(row[0])[2]; oi=runs(out[0])[2]
        h={}
        for i,j in enumerate(ii):
            if states[i]==states[i+1]:
                assert j not in h or h[j]==oi[i]
                h[j]=oi[i]
        assert all(j in h for j in f.values())
        f={i:h[j] for i,j in f.items()}
        assert len(set(f.values()))==len(f)
        row=out
    return row,f
def verify():
    row,f=trace(9,9,6,4,11,[0,1,2,3])
    assert row==source(13,13,2,2)
    ii=runs(row[0])[2]
    assert all(f[i]==ii[stockcuts(13,13,2,2)[i]] for i in f)
    row,f=trace(9,9,5,3,11,[0,2])
    assert row==source(13,13,1,1)
    ii=runs(row[0])[2]
    assert all(f[i]==ii[stockcuts(13,13,1,1)[i]] for i in f)
    row,f=trace(9,9,1,1,60,[0,2])
    assert row==(A+(18,)*31+M+(0,)*32+S,18)
    ii=runs(row[0])[2]
    assert f[0]==ii[len(A)] and f[2]==ii[len(A)+31+len(M)]
    print("PASS: 82 base clocks; two uniform 11-clock bridges and 60-clock recharge")
if __name__=="__main__": verify()
```
