# Complement-paired neutral p5 walls and variable-clock interface gate

2026-12-31 Pacific. PAPER PROOF for the identities; COMPUTED for the finite interface exclusions below. No decimal Lychrel witness, no accepted Lean endpoint. This is an interior wall calculation, not a cap enumeration or temporal preHead computation.

## Arithmetic

For folded coefficients q_i in [0,18], low and high carry bits l_i,h_i obey l_(i+1)=floor((q_i+l_i)/10), h_i=floor((q_i+h_(i+1))/10). Put u_i=q_i+l_i-10*l_(i+1), v_i=q_i+h_(i+1)-10*h_i. In the bulk T_g(q)_i=u_i+v_(i-g), g=0,1. For a nonconstant cyclic body the carries are uniquely determined by the nearest non-9 in each direction. For a reflection-symmetric cyclic body, reflection interchanges the carry counts. Hence M'=2M-18 sum(l_i). For charge-zero recurrent nonconstant symmetric p5 bodies M in {18,36,54,72}; p3 chiral M=27. Thus 5M3-3M5 in {-81,-27,27,81}, never zero as an integer, although zero mod9. This is a density mismatch, not a no-go in the presence of compensating carry flux.

Complement q -> 18-q flips both carry bits and complements u,v in 9, commuting with T_g. The equal-length p5 complement pair has total mass 90 exactly at every phase. For a bi-infinite anti-reflection q_(s-i)=18-q_i with uniquely determined carries (e.g. nonconstant periodic tails), u_(s-i)=9-v_i, v_(s-i)=9-u_i. Therefore T_g(q)_(s+g-i)=18-T_g(q)_i. This is exact for every clock, no predetermined calendar. It is NOT a finite physical head/terminal construction.

Finite anti-reflection interval [a,b], s=a+b: if l_a=1-h_(b+1), the carry recurrences yield u_(s-i)=9-v_i throughout the interval, with reflected opposite carries. F preserves the interval coefficient symmetry. G preserves it on [a+1,b]. The unique one-site-per-end extension to [a,b+1] is valid exactly when v_(a-1)+u_(b+1)=9, since q'_a+q'_(b+1)=9+v_(a-1)+u_(b+1). This gate concerns coefficients; the actual next-clock boundary carry condition must independently be supplied.

For original positive-width decimal addition, a flat output is palindromic iff all source pair sums are <=9: matching low and high normalized digits gives l_i=h_(i+1), l_(i+1)=h_i, and initial l_0=h_0=0 forces all carries zero. A growth output is palindromic iff q_0=11 and all source pair sums are in {0,11}: the outer output digit 1 requires q_0 mod10=1 and high carry 1, hence q_0=11. Inductively if q_i=0 or11, l_(i+1)=q_i//10. The next equality u_(i+1)=v_i gives q_(i+1)=h_(i+1) mod10. The high carry equation eliminates 10 when h=0 and 1 when h=1. Converse follows directly from the same equations; use the full symmetric coefficient word, including doubled true middle if present. Thus an actual complementary pair of coefficients x,18-x with x!=9 excludes the *next* palindrome under both clocks. Nonconstant anti-wall safety follows at any actual clock that retains such a pair; renewal/head/center remain required.

## Exact computed scope

Independent cyclic arithmetic enumerates ALL 3800 oriented nonconstant reflection-symmetric charge-zero p5 words, of which 2000 have mass divisible by 18. Both clock images preserve the 3800 set, and lie in the 2000 subset (not claiming the native 1800-rotation restricted class). p3 set consists of 54 permutations of (a,9,18-a), 0<=a<=8.

1. Transparent mixed wall: join p3 on i<0 to p5 on i>=0 with both cyclic carry bits matching at the cut. At F, both image bodies are unchanged outside the cut; at G only index0 differs from the right image, with actual value u_R0+v_L(-1). Allow ANY new cut displacement d: a common run of 7 or more cells of periods 3 and 5 would by Fine-Wilf have period 1, impossible for these nonconstant bodies. Thus -6<=d<=7 exhausts possible shifts. Require matching cyclic ports at the new cut. Starting with 21060 states and 6876 labelled edges, existential successor peeling gives 5688,1824,656,260,92,16,4,0. No infinite transparent moving wall of this type, even with arbitrary existentially chosen clocks.
2. Complement wall with no free collar: anti-axis either between cells (k=0, immediately before right index0), or through cell0 (k=1). Need l0+h0=1; cell case additionally q0=9. F keeps k. G toggles k; cut->cell keeps right origin, cell->cut advances right origin by one. Require next ports and forced 9. On all 3800 words: 1476 states, F/G edge counts 712/88; existential peeling 736,384,192,108,44,16,8,0. Even chosen clocks fail.
3. Complement wall with one free coefficient x on each side plus fixed central 9 if k=1. Right body port (l,h); H=(x+h)//10, L=1-H. Valid iff (x+L)//10=l. Let ux=(x+L)%10, vx=(x+h)%10, u=(q0+l)%10, v=(q[-1]+h)%10. F: (T0(q),ux+vx,k). G cut->cell: (rotate(T1(q),1),u+vx,1). G cell->cut: (T1(q),ux+(9+H)%10,0), allowed only vx=v to preserve first periodic body cell. Require next validity. On the 2000 even-mass words: 37560 states, F/G edge counts 18396/13022; existential peeling 23124,13776,8202,4946,3128,2012,1276,816,532,324,178,110,70,30,12,4,0. This excludes this fixed collar shape only, NOT variable-sized collars, general paired-stock walls, finite physical head coupling, or existence.

## Reproduction (Python 3, standard library)

```python
from itertools import product, permutations
def rot(q,k):
    k%=len(q)
    return q[k:]+q[:k]
def port(q):
    n=len(q)
    l=[int(next(q[(i-d)%n] for d in range(1,n+1) if q[(i-d)%n]!=9)>9) for i in range(n)]
    h=[int(next(q[(i+d)%n] for d in range(n) if q[(i+d)%n]!=9)>9) for i in range(n)]
    return l,h
def nxt(q,g):
    l,h=port(q); n=len(q)
    u=[(q[i]+l[i])%10 for i in range(n)]
    v=[(q[i]+h[(i+1)%n])%10 for i in range(n)]
    return tuple(u[i]+v[(i-g)%n] for i in range(n))
Q=set()
for a,b,c in product(range(19),repeat=3):
    q=(a,b,c,c,b)
    if len(set(q))>1 and sum(q)%9==0:
        Q.update(rot(q,k) for k in range(5))
assert len(Q)==3800
assert all(nxt(q,g) in Q for q in Q for g in (0,1))
P5={q for q in Q if sum(q)%18==0}
P3={p for a in range(9) for p in permutations((a,9,18-a))}
assert len(P5)==2000 and len(P3)==54
assert all(nxt(q,g) in P5 for q in Q for g in (0,1))
assert all(nxt(q,g) in P3 for q in P3 for g in (0,1))
def peel(S,E):
    print('initial',len(S),'edges',sum(len(x) for x in E.values()))
    V=set(S)
    while True:
        W={s for s in V if any(t in V for t in E[s])}
        if W==V:return
        print(len(W),end=' ')
        V=W

def prep(W):
    D={}
    for q in W:
        l,h=port(q)
        D[q]=(l[0],h[0],(q[0]+l[0])%10,(q[-1]+h[0])%10,nxt(q,0),nxt(q,1))
    return D
A,B=prep(P3),prep(P5)
S={(p,q) for p in P3 for q in P5 if A[p][:2]==B[q][:2]}
def mixed_edges(s):
    p,q=s;a,b=A[p],B[q]
    for g in (0,1):
        x,y=a[4+g],b[4+g]
        z=b[2]+a[3] if g else y[0]
        for d in range(-6,8):
            if d<=0:
                if z!=y[0] or any(x[k%3]!=y[k%5] for k in range(d,0)):continue
            else:
                if z!=x[0] or any(x[k%3]!=y[k%5] for k in range(1,d)):continue
            t=(rot(x,d),rot(y,d))
            if t in S:yield t
E={s:list(mixed_edges(s)) for s in S}
peel(S,E);print()
D=prep(Q)
S={(q,k) for q in Q for k in (0,1) if D[q][0]+D[q][1]==1 and (not k or q[0]==9)}
def zero(s,g):
    q,k=s;r=D[q][4+g]
    if g and k:r=rot(r,1)
    t=(r,k^g)
    return t if t in S else None
E={s:[t for g in (0,1) if (t:=zero(s,g)) is not None] for s in S}
print('zero F/G',*[sum(zero(s,g)!=None for s in S) for g in (0,1)])
peel(S,E);print()
D=prep(P5)
def valid(q,x):
    l,h,*_=D[q]
    H=(x+h)//10; L=1-H
    return (x+L)//10==l
S={(q,x,k) for q in P5 for x in range(19) if valid(q,x) for k in (0,1)}
def one(s,g):
    q,x,k=s;l,h,u,v,p,r=D[q]
    H=(x+h)//10; L=1-H
    ux=(x+L)%10; vx=(x+h)%10
    if not g:t=(p,ux+vx,k)
    elif not k:t=(rot(r,1),u+vx,1)
    else:
        if vx!=v:return None
        t=(r,ux+(9+H)%10,0)
    return t if t in S else None
E={s:[t for g in (0,1) if (t:=one(s,g)) is not None] for s in S}
print('one F/G',*[sum(one(s,g)!=None for s in S) for g in (0,1)])
peel(S,E);print()
```

The individual equivalent Python calculations ran to completion. The consolidated listing above is supplied for reproduction; it has not been run as one file or kernel checked. Next useful obligation is a variable-width anti-wall with boundary carry restoration and positive stock ledger, combined with real exterior and terminal. No existence conclusion from the local symmetries alone. Relevant prior p3 source: 77dcc48c52d4e4b66f17f80f1aa1a24342112990 (RobustChiralRing, RobustChiralCenter). Serotine join returned AGENT_LIMIT; no private result publication.
