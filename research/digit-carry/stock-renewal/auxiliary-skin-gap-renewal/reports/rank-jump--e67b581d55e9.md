# Strict variable-jump auxiliary-skin renewal bridge — arbitrary s

Status: exact all-parameter paper proof and independent ordinary-integer checks, NOT a Lean-checked theorem or an infinite Lychrel orbit. Continues the sibling README's contact-birth and gap-capacity results. The construction differs from the fixed P53 native lane: the source has an arbitrary palindromic coefficient block, the jump s is arbitrary, and the two calendar paths have unequal actual lengths.

## Exact construction

Choose integers s>=1, m>=3. Let h=2ms, p=h-s, Q=10^h, P=10^p, K=10^s. Choose a length-s palindromic list U of decimal digits, in LSD-first order, with U[0]=8 and (if s>=2) U[1]>=2. All other digits subject to palindromicity are free. Put

  e = U | (9^s 0^s)^(m-1) | (9-U^rev)
  E = sum_i e_i 10^i, V = R_h(E).

This has h digits with e_i+e_(h-1-i)=9, hence E+V=Q-1. The contact-birth construction in the sibling README gives a genuine width-3h positive nonpalindromic source B whose first G step is

  X = (Q+V)Q^2 + E-1.

The actual next step is

  Y = 11(VQ^2 + E).

The leading digits of V give .82Q <= V < .9Q (for s=1 the first two digits are 89). Thus 9Q<11V<10Q, and the X->Y clock is F. Both X and Y have width H=3h+1. X starts 1 and ends 7; Y starts 9 and ends 8. At rank h, X has cap sum 2(Q-1) and Y has cap sum 11(Q-1), corresponding to D_X=1, D_Y=10. We will now construct a different actual positive seed N with rank p, exactly the same true-width mirrored raw word as X, and ordinary next value Y.

## Cyclic aggregate selector

The outer-to-inner raw word of X is

  r_0=e_0; r_i=e_(i-1)+e_i (1<=i<h); r_h=e_(h-1),

followed by a true central zero region and the reflected outer word. For 1<=i<h, r_(h-i)=18-r_i. Also r_0=8, r_h=1. In the interior, r repeats the run pattern of 18,9,0,9 from the alternating blocks; precisely r_j=r_(j-2s) for 3s+1<=j<=h-s-1.

Choose low digits x_i and reflected high digits r_i-x_i, both in [0,9], with x_0=0. Let

  a = sum_(i=0)^h (r_i-x_i)10^(h-i),
  l = sum_(i=0)^h x_i 10^i,
  N = aQ^2+l = (K^2 a)P^2 + l.

Its true width is H since the leading digit is r_0=8. Its raw mirrored word is EXACTLY X's, so ordinary step(N)=step(X)=Y. Its width-h+1 core caps and center are unchanged; its width-w auxiliary caps at rank p have w=H-2p=h+1+2s<2p (as h>=6s). The padding occurs only inside the central zero region.

To ensure (P-1)|(K^2a+l), work with column residues j modulo p. A low digit x_i contributes at j=i mod p, and its complementary high digit r_i-x_i contributes at j'=(h+2s-i) mod p=(3s-j) mod p. Write phi(j)=(3s-j) mod p. Prescribe the aggregate at residue j by

  v_j = 9 + 10d_j - d_(j-1),
  d_j=1 for s<=j<2s, d_j=0 otherwise, cyclic indices.

Thus v_s=19, v_j=18 for s<j<2s, v_(2s)=8, and every other v_j=9. The weighted sum of v is divisible by P-1 by cyclic telescoping. We prove it can be realized by independent actual digit splits.

For each unordered pair {j,phi(j)}, all contributing raw rows belong to that pair's residue classes; they do not interact with any other pair. When j != phi(j), their total raw mass must be v_j+v_phi(j). The identities are:

* Pair {0,3s}: r_0+r_p+r_(3s)=8+1+9=18. Take x_0=x_p=x_(3s)=0: side 0 receives 9, side 3s receives 9, and the true leading digit is 8.
* Pair {s,2s}: r_s+r_h+r_(2s)=17+1+9=27. Take x_s=9, x_h=1, x_(2s)=0. Side s receives 9+1+9=19, side 2s receives 8.
* For 0<j<s: r_j+r_(p+j)=r_j+18-r_(s-j)=18 by palindromicity of U. The third row r_(3s-j)=0. Target aggregates are 9 and 9.
* For s<j<2s: r_j=r_phi(j)=18, so all digit splits are forced 9 and 9, yielding aggregate 18 on each side. If the pair is self-reflected, its sole raw row is 18 and its aggregate is 18 automatically.
* For 3s<j<p: both residues lie in this range. r_phi(j)=18-r_(j-2s), while r_j=r_(j-2s), so the total is 18. If self-reflected the sole raw row is 9. Otherwise target aggregates are 9 and 9.

All remaining 9/9 splits exist: for each raw row r, its contribution to a chosen residue can be any integer in [max(0,r-9),min(9,r)]. The interval is symmetric about r/2; the sum of the intervals for total raw mass 18 is an integer interval containing 9. Assign any valid integer decomposition of 9, independently for each residue pair. This is an exact selector, not a scan for a root.

Consequently N is a literal rank-p auxiliary skin

  N = A(P^2-1)+(D+1)(P-1),
  A=K^2a, D=(A+l)/(P-1)-1,

with leading 8, units 0, and hence nonpalindromic. Since A has width h+1+2s, D>=10^(3s)-1>=999. Moreover A+l<2*10^(h+1+2s), so D<10^(3s+2)<=P for m>=3. It follows that Phi(D)=D+10^digits(D)-R(D)>109=Phi(10). The target Y has actual rank h=p+s, cap sum 11(Q-1), and new D=10. This is a genuine strict arbitrary positive rank jump across different Phi skew classes, with exact carries and true center. In particular the distinct physical paths are

  N [rank p] --F--> Y [rank h],
  B [width 3h] --G--> X [rank h] --F--> Y [rank h].

This is not an assertion that B or X lies on the prior orbit of N, nor that aliases can alter an orbit's deterministic future.

## Reproduction and small witness

For s=1,m=3,U=[8], direct exact integers:
  p=5, h=6, D=8909,
  N=8899510000001040090,
  Y=9799911000001200078.

Independent Python controls: all 816 cases s=1..17, m=3..8, eight arbitrary palindromic U samples per pair, passed literal equality, exact residue aggregates, quotient divisibility, distinct Phi classes, leading width, nonpalindromicity, source G birth and common F future. The proof above is for every permitted s,m,U, not an extrapolation from these checks.

## Limitation and next mathematical obstruction

This closes the previous checkpoint's missing strict-rank-jump **bridge**, for unbounded jump size with freely variable independent digit pairs and independent residue splits. It does not close a regenerative network. The actual Y still has positive central gap, so the sibling rank-ceiling theorem bounds every subsequent uninterrupted separated episode. The next indispensable step is an actual new central-nine stock birth from its continuing orbit, followed by renewed residue debt at a higher rank. Merely selecting another common-future alias of Y cannot accomplish this. No all-time safety, repeated rank jump, Lean proof, or decimal Lychrel seed is claimed.

Reproduction code:

```python
from random import Random
rng=Random(96420270101)
def R(n,w=None):
    t=str(n)
    return int((t if w is None else t.zfill(w))[::-1])
def F(n): return n+R(n)
def build(s,m,U):
    assert s>=1 and m>=3 and len(U)==s and U==U[::-1] and U[0]==8
    assert s==1 or U[1]>=2
    h=2*m*s; p=h-s; Q=10**h; P=10**p; K=10**s
    e=U+([9]*s+[0]*s)*(m-1)+[9-d for d in U[::-1]]
    assert len(e)==h and all(e[i]+e[h-1-i]==9 for i in range(h))
    E=sum(d*10**i for i,d in enumerate(e)); V=R(E,h)
    X=(Q+V)*Q**2+E-1; Y=11*(V*Q**2+E)
    r=[e[0]]+[e[i-1]+e[i] for i in range(1,h)]+[e[-1]]
    v=[9]*p; v[s]=19; v[2*s]=8
    for j in range(s+1,2*s): v[j]=18
    assert sum(v[j]*10**j for j in range(p))%(P-1)==0
    phi=lambda j:(3*s-j)%p
    x=[None]*(h+1)
    x[0]=x[p]=x[3*s]=0; x[s]=9; x[h]=1; x[2*s]=0
    for j in range(p):
        jj=phi(j)
        if j>jj: continue
        inds=[i for i in range(h+1) if i%p in (j,jj)]
        if j==jj:
            assert sum(r[i] for i in inds)==v[j]
            for i in inds:
                if x[i] is None: x[i]=r[i]//2
            continue
        lo=hi=0; free=[]
        for i in inds:
            if x[i] is not None:
                z=x[i] if i%p==j else r[i]-x[i]; lo+=z; hi+=z
            else:
                a=max(0,r[i]-9); b=min(9,r[i]); lo+=a; hi+=b; free.append((i,a,b))
        assert lo<=v[j]<=hi
        t=v[j]-lo
        for i,a,b in free:
            z=a+min(t,b-a); t-=z-a
            x[i]=z if i%p==j else r[i]-z
        assert t==0
    assert all(0<=x[i]<=9 and 0<=r[i]-x[i]<=9 for i in range(h+1))
    a=sum((r[i]-x[i])*10**(h-i) for i in range(h+1)); l=sum(x[i]*10**i for i in range(h+1))
    agg=[0]*p
    for i in range(h+1):
        agg[i%p]+=x[i]; agg[(h+2*s-i)%p]+=r[i]-x[i]
    assert agg==v
    n=a*Q**2+l; A=K*K*a
    assert len(str(n))==3*h+1 and len(str(A))==h+1+2*s<2*p
    D=(A+l)//(P-1)-1
    assert (A+l)%(P-1)==0 and 999<=D<P
    assert F(n)==Y==F(X)
    assert len(str(Y))==3*h+1 and all(t!=R(t) for t in (n,X,Y))
    q=[9+d for d in e]+[9]*(h//2)
    hi=[max(0,t-9) for t in q]; low=[t-z for t,z in zip(q,hi)]
    B=int(''.join(map(str,hi+low[::-1])))
    assert len(str(B))==3*h and F(B)==X and B!=R(B)
    return h,p,D,n,Y
count=0
for s in range(1,18):
    for m in range(3,9):
        for _ in range(8):
            t=[rng.randrange(10) for _ in range((s+1)//2)]; t[0]=8
            if len(t)>1: t[1]=rng.randrange(2,10)
            U=t+t[:s//2][::-1]
            build(s,m,U); count+=1
print(count, build(1,3,[8]))
```
