#!/usr/bin/env python3
"""Ordered marked-run affine renewal (paper-level, not Lean checked).

Original source: lean/P196/FoldedCarryTransducer/Definitions.lean.
Existing conditional bridge: fafdab2b1c76c9d512ce8b4149c752854c6807f8,
RunCoverCertificate.macro_exists, blob 978b9d2b4cb307e90d0b1efb4790b25bba7ee7a4.
Literal recharge: Fusion196.MultiwallRecharge, source
46e7fa07eba49cd88a456e5e7a2d902f28186f17, cuts 59 and 172.

No Lychrel seed or successful all-time macro is supplied. No Lean executable
was available in this session. This file is not a registered Lean result.

Exact pumping: for each marked constant input run, find a genuine cell
whose whole original state (overflow,low,high,delay,started) is unchanged.
Duplicating its Transition/emit any number of times preserves both ports,
the whole CompleteStep, and actual terminal center. Multiple insertions
in the same output run sum. These are real physical walks, not virtual
resets. A marked return on the same skeleton and center, with fixed runs
unchanged, yields F_i(x)=d_i+sum_{j:f(j)=i}x_j. A nonnegative b with
F(b)>=b gives a closed orthant and, if all base phases satisfy Good, an
all-time certificate using the original macro_exists bridge.

For any finite functional graph, existence of an all-time nonnegative
trajectory is equivalent to existence of such b. Peel indegree-zero
vertices: each becomes its effective drift after finitely many steps
once its predecessors have stabilized. Negative effective drift rules
out survival. Assign each peeled vertex its effective drift and add it
to the destination's drift. The remainder consists of disjoint cycles.
After tree stabilization, each cycle total changes by its effective
drift sum each step; a negative sum is impossible indefinitely.
Otherwise, choose cycle coordinates via partial sums of effective
drifts along the cycle, shifted so their minimum is zero. All cycle
inequalities except the closing one are equalities; the closing one
holds by the nonnegative sum. Monotonicity proves sufficiency.

Additional physical constraint: the ordinary emitted pairs preserve
source order, then terminal extra is appended. Thus every mark transport
is weakly increasing. Composition remains weakly increasing, so on a
returned ordered marked set all functional graph cycles are fixed
points. A bijective physical transport is the identity; a nontrivial
role-swapping permutation cannot be implemented by this fixed-macro
insertion scheme. Merging or a parameter-dependent change of template
remains possible. No global P196 exclusion follows.

Reproducible session observations (computational, not Lean certificates):
- 5,000 integer vs compressed folded step regressions, PASS.
- 509,773 random initial words, 15,128,400 bounded search steps,
  zero repeated skeletons (25-second run, seed 196).
- Exact recharge t=0 ->139 replay for extra parameters (0,0),(1,2),
  (25,91),(300,0), all endpoint/center matches.
- All 4,225 extra parameter pairs 0..64, 500 post-recharge clocks each:
  2,112,500 edges, no target or repeated skeleton; no safety/width exit.
- 5,000 structured random 4/6/8-stock seeds, 2,500,000 edges,
  19,201 repeated skeleton comparisons, all coarse thick-period
  category (period 24/48/72 and count of changed runs), no componentwise
  cover. This category did not verify every individual drift.
- 2,000 simultaneous pumping regressions and 8,000 graph regressions
  PASS. 139-edge recharge fails same-skeleton/center return.
- Thick 24/48-clock examples with 4,6,8,10 length-60 stocks return
  skeleton but fail renewal balance; neutral +6, internal extreme -6,
  terminal extreme -3 per 24 in tested cases.

Open obligation: a physical returning macro with nondepleting balance,
or a parameter-dependent sequence of actual contacts and recharges
with a closed parameter domain. These bounded tests do not prove
absence of such a macro.
"""
from collections import deque
from itertools import groupby

def rle(xs):
    return tuple((q,len(list(g))) for q,g in groupby(xs))

def good(w):
    return any(q>9 for q,n in w[0]) and any(q not in (0,11) for q,n in w[0])

def physical(w):
    a,center=w
    assert a and a[0][0]>0 and all(0<=q<=18 and n>0 for q,n in a)
    assert all(a[i][0]!=a[i+1][0] for i in range(len(a)-1))
    assert center is None or center in range(0,19,2)
    half=[q for q,n in a for _ in range(n)]
    q=half+([] if center is None else [center])+half[::-1]
    L=len(q);carry=[0];digit=[]
    for p in q:
        c,d=divmod(p+carry[-1],10);carry.append(c);digit.append(d)
    g=carry[-1];extended=digit+([g] if g else [])
    def state(i):
        return (g,carry[i],carry[L-i],extended[L-i] if g else -1,i>0)
    states=[state(i) for i in range(len(half)+1)]
    z=[]
    for i,p in enumerate(half):
        s,t=states[i:i+2]
        assert (p+t[2])//10==s[2] and t[1]==(p+s[1])//10
        assert t[3]==((p+t[2])%10 if g else -1) and t[4]
        z.append((p+s[1])%10+(s[3] if g else (p+t[2])%10))
    s=states[-1]
    assert s[1]==s[2] if center is None else (center+s[1])//10==s[2]
    if g and center is not None:
        z.append((center+s[1])%10+s[3])
    newcenter=(2*s[3] if center is None else None) if g else (None if center is None else 2*((center+s[1])%10))
    out=(rle(z),newcenter)
    # Independent full digit reconstruction, including the actual center.
    assert z==[extended[i]+extended[-1-i] for i in range(len(extended)//2)]
    assert newcenter==(2*extended[len(extended)//2] if len(extended)%2 else None)
    runof=[]
    for j,(_,n) in enumerate(out[0]):runof.extend([j]*n)
    image={};start=0
    for j,(_,n) in enumerate(a):
        cuts=[i for i in range(start,start+n) if states[i]==states[i+1]]
        if cuts:
            assert len({runof[i] for i in cuts})==1
            image[j]=(cuts[0],runof[cuts[0]])
        start+=n
    return out,image

def subsolution(f,d):
    n=len(f)
    assert len(d)==n and all(0<=j<n for j in f)
    deg=[0]*n
    for j in f:deg[j]+=1
    pending=deque(j for j in range(n) if not deg[j]);eff=list(d);x=[None]*n
    while pending:
        j=pending.popleft()
        if eff[j]<0:return None
        x[j]=eff[j];k=f[j];eff[k]+=x[j];deg[k]-=1
        if not deg[k]:pending.append(k)
    for start in range(n):
        if x[start] is not None:continue
        cyc=[start];j=f[start]
        while j!=start:cyc.append(j);j=f[j]
        if sum(eff[j] for j in cyc)<0:return None
        offsets=[0]
        for j in cyc[1:]:offsets.append(offsets[-1]+eff[j])
        base=-min(offsets)
        for j,a in zip(cyc,offsets):x[j]=base+a
    y=list(d)
    for j,k in enumerate(f):y[k]+=x[j]
    assert all(0<=a<=b for a,b in zip(x,y))
    return x

def check_macro(w,H,marked):
    assert H>0 and sorted(set(marked))==list(marked)
    assert all(0<=j<len(w[0]) for j in marked)
    v=w;f=list(marked);trace=[]
    for t in range(H):
        if not good(v):return None,('unsafe base phase',t)
        nxt,im=physical(v)
        if any(j not in im for j in f):return None,('missing actual loop',t)
        trace.append((v,[(j,*im[j]) for j in sorted(set(f))]))
        f=[im[j][1] for j in f];v=nxt
        assert f==sorted(f)
    if v[1]!=w[1] or [q for q,n in v[0]]!=[q for q,n in w[0]]:
        return None,('return skeleton/center mismatch',H)
    fixed=set(range(len(w[0])))-set(marked)
    if any(v[0][j]!=w[0][j] for j in fixed) or any(j in fixed for j in f):
        return None,('fixed run not returned',H)
    d=[v[0][j][1]-w[0][j][1] for j in marked]
    f=[marked.index(j) for j in f]
    x=subsolution(f,d)
    if x is None:return None,('negative cycle or transient',H)
    lengths=[n for q,n in w[0]]
    for j,a in zip(marked,x):lengths[j]+=a
    Q=[q for (q,_),n in zip(w[0],lengths) for _ in range(n)]
    n=int(''.join(str(min(q,9)) for q in Q)+('' if w[1] is None else str(w[1]//2))+''.join(str(max(q-9,0)) for q in Q[::-1]))
    assert n>0
    # Use the first ordinary iterate, since Good excludes a palindrome at
    # the next time, not necessarily at the chosen realization itself.
    return dict(seed=n+int(str(n)[::-1]),realization=n,base=w,H=H,
                marked=marked,transport=f,drift=d,lower=x,trace=trace),None

RAW0=':4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<9999999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8B8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B56999999999<=0>975?66@8208A:<1756:59@>9>B4B56B07A:20=@@9<7664:0'
RAW139='527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB1:B<B;:64BBBBBBBBBBBBBBBBBBBBBBBBBBBBBB>:6<B815==@45>91:100@14>A@<>288;98380737;@88@;73708389;882><@A>41@001:19>555400895400000000000000000000000000000000247?=2919?A=@A2=B@348<998@69;332@381033;'

def row(raw,c,u,v):
    s=raw[:59]+raw[59]*u+raw[59:172]+raw[172]*v+raw[172:]
    return rle(ord(x)-48 for x in s),c

if __name__=='__main__':
    assert subsolution([1,0],[-3,4])==[0,4]
    assert subsolution([1,0],[-4,3]) is None
    assert subsolution([1,1],[-1,10]) is None
    assert subsolution([1,1],[3,-2])==[3,0]
    for u,v in ((0,0),(1,2),(25,91),(300,0)):
        x=row(RAW0,None,u,v)
        for t in range(139):
            assert good(x)
            x,_=physical(x)
        assert x==row(RAW139,2,u,v)
    w=row(RAW0,None,0,0)
    marked=[j for j,(q,n) in enumerate(w[0]) if q==9 and n>=9]
    print('139-edge recharge macro:',check_macro(w,139,marked)[1])
