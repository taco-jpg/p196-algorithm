# Anti-even signed defect: physical transport, terminal collision, and debt quotient

2026-12-31. Analytic identities + independent Python integer checks; **not Lean-kernel checked, not an existence certificate**. Original decimal reverse-add, no definition changes. Distinct from the native exact anti-edge graph: this allows nonzero signed raw defects at the genuine reflected collar. Reference original transducer: `lean/P196/FoldedCarryTransducer/Definitions.lean` (blob 7742b0b922e0e2de96fa9fba46253f11d211bac2).

## Exact transport with the physical center

Let q be the symmetric full raw coefficient row of length L=2N+p, p in {0,1}, and let c_0=0, c_{i+1}=floor((q_i+c_i)/10); g=c_L. For a folded ordinary position i, its two normalized digits are
    a_i=q_i+c_i-10c_{i+1},
    b_i=q_i+c_{L-i-1}-10c_{L-i}.
A flat step F emits a_i+b_i. Growth G emits a_i+b_{i-1}, with b_{-1}=1. For the center-reversed ordinary collar B_j=q_{N-1-j}, write its normalized digits as A^B_j,B^B_j in the same low/high orientation. On F its output is their sum; on G it is A^B_j+B^B_{j+1}, at new reversed index j+p. The even G creates actual odd center 2 B^B_0; the odd G inserts actual reversed index zero (v+c_N) mod 10 + B^B_0, where v=q_N. On odd F the next center is 2((v+c_N) mod 10). These are exactly terminalExtra/terminalCenter, not arbitrary terminal bits.

Align head position i with reversed center position j=i-sigma, where sigma is an integer shear. Set k=N-1-j and
    e_i=q_i+q_k-18,
    x_i=c_{k+1}+c_{L-i}-1,
    y_i=c_{L-k-1}+c_i-1.
The matched normalized digit defects are
    U_i=e_i+y_i-10 y_{i+1},
    V_i=e_i+x_{i+1}-10 x_i.
Hence on ordinary matched positions F: e'_i=U_i+V_i, sigma'=sigma. G: e'_i=U_i+V_{i-1}, sigma'=sigma+1-p. All identities are direct substitution; the inserted/removed center is handled by the preceding literal formulas. In particular each pair of growths produces one site of shear, not zero. Away from boundaries the finite-support Laurent polynomial transport is F: 2E+(1-10/z)Y+(1/z-10)X; G: (1+z)E+(1-10/z)Y+(1-10z)X. Boundary flux is retained separately at head/center. At z=1 the ordinary carry debt is -9(X+Y).

Global exact debt, including actual center and overflow: Q=sum q, C=sum(c_1,...,c_L), D=Q-9L. Normalization gives Q'=2Q-18C and L'=L+g, so
    D'=2D+9(L-2C-g).
At even boundaries E=D/2=sum(folded half)-9N. A return after T clocks has E_new congruent to 2^T E mod 9. For a genuine T13 recurrence with returning E, E is divisible by 9. This does NOT exclude a longer recurrence with nonzero debt: residues 5,1,2,4,8,7 cycle across six T13 blocks, with signed representatives -4,1,2,4,-1,-2. A lone -4 can never arise from exact zero debt, but a nonzero starting debt of that residue can only return at a multiple of 78 clocks (among multiples of 13). This is a necessary phase itinerary, not a physical return.

## The supplied GFFFG edge

Assume a separated Opp9 stock and exact anti input (head P starts 10,3; reversed center collar is 18-P), with actual temporal head columns
    q0: 10 1 2 4 9 10
    q1:  3 4 8 17 14 4
and odd centers 16,14,10,0. Complemented carries are exact on matched ordinary cuts after the initial G; at the initial even terminal q=8 its actual high incoming bit is zero rather than the reflected ghost bit one. This discrepancy is consumed at the true center; for i>=1 the G formula has e'=0. On the three F clocks the actual terminal (low,high) bits are (1,1),(1,1),(0,1), agreeing with the complementary head cut at i=1. At final G the real odd center is 0 and the reversed terminal coefficient is 4; both true terminal carry bits are zero. Thus actual extra is 4. All other shifted ordinary pairs remain exact anti. At t=5 with new head A and reversed center B:
    B_0=4, A_0=10, A_1=4,
    B_j=18-A_{j+1} for j>=1 (through the collars into the neutral stock).
The shifted defect at i=1 is -10; the unshifted terminal defect is -4. Unshifted other defects are exactly A_j-A_{j+1}; their sum telescopes to A_1-9=-5. Total even debt E=-9.

Consequences: one-site relaxation from exact anti is impossible. If there are at most two unshifted nonzero paired sites at this boundary, the head must be precisely [10,4^r,9^infinity] through its collar and neutral stock, r>=1, with the other defect -5 at the sole 4->9 jump. Under the second prescribed GFFFGFFF block with an isolated Opp9 stock in every row, this plateau cannot return to head (10,3): output first two coefficients are (10,13) for r=1, (9,14) for r=2, and (9,17) for r>=3. Proof: exact normalization for r=1..14 (code below); for all r>=15 compare to the semi-infinite 4 plateau. At time t its coefficients i>=t+1 are uniform, respectively 4,8,16,14,10,2,4,8,16; each is nonnine. A matched nonnine coefficient fixes the high carry on its left, so agreement through r-t at time t implies agreement through r-t-1 at the next clock. For t=0..7, r-t>=t+1, yielding agreement on the first two outputs at t=8. This is an all-run-length argument, conditional on the stated isolated stock; not a bounded seed scan. It does NOT exclude a recurrence whose initial state already has nonzero defects or whose stock changes type.

## Persistent terminal defects: exact first-growth quotient

Permit two edits at the actual last two ordinary sites (both sides of the full raw reflection are changed); let B_0=s, B_1=t, with baseline 8,15. Keep all other source coefficients, head columns and the even physical center unchanged. The given temporal q1=3,4,8 forces head A_2 != 9 at the initial row: otherwise its G successor is 9+(3+h_2)>=12, forcing high carry one into q1 on the next F and producing 9 instead of 8. Thus B_2=18-A_2 !=9. This cuts the high carry discrepancy after the first adjacent site.

For the T13 returning-debt case, s+t=23 mod 9. Exactly 40 pairs s,t in 0..18 satisfy this. For each l=0,1 (incoming low from B_2), normalize the four actual central raw coefficients t,s,s,t from carry l, obtaining digits d0,d1,d2,d3 and outgoing carry c. The baseline has B'_0=14, d0=5+l, outgoing carry 1, new center 16. Since B_2 is nonnine its high digit changes by c-1 and its outgoing carry cannot change. Hence the entire G output difference is confined to two center-reversed ordinary sites and actual odd center:
    (delta B'_0, delta B'_1, actual center') =
    (d1+d3-14, d0-(5+l)+c-1, 2*d2).
The exact quotient has twelve possible states for either l:
    (0,j,16-2j), j=-1..3;
    (-9,j,-2j-2), j=-6..-1;
    exceptional (-10,4,10) if l=0, (1,-7,10) if l=1.
The two regular families change full raw mass relative to baseline by 0 or -36 respectively; the exception by -18.

If the actual first odd center is kept at 16, only (s,t)=(8,6),(8,15),(17,6),(17,15) are possible. ALL FOUR give the identical entire first successor, not just an equal center. This excludes the terminal +9 edit or a compensating adjacent -9 as a repair retaining the given center phase. If B_2 were 9, a reduction t=15 -> 6 would instead change the high digit by +9 through the nine corridor (and by -1 at the first subsequent nonnine), so the nonnine premise is essential; here the head data prove it. More generally for a single terminal edit s=8+delta with t=15 fixed, the first G sends it to only one ordinary difference r and real odd center 16+2r, where r=delta-9*[delta>=1]. This gives phase-correct inputs for the six-block debt itinerary above; later growth/flat steps still need to transport and compensate it.

The concrete physical control P=[10,3,2,0], half P ++ 9^40 ++ comp(reverse P), realizes the supplied head columns and centers. Exact macro output starts A=[10,4,7,4,6,14,9,...], B=[4,11,14,12,4,9,...]. For this one control head the 40 charge-compatible edits produce 12 distinct first-growth states, and every five-clock endpoint has at least five nonzero unshifted defects. This control is not a universal exclusion.

## Reproduce exact local quotient and plateau controls

Python 3; no external dependencies. All integer operations are the literal normalization.

```python
from itertools import product
from collections import defaultdict

def step(q):
    d=[]; c=0
    for x in q:
        c,y=divmod(x+c,10); d.append(y)
    if c: d.append(c)
    return [a+b for a,b in zip(d,d[::-1])],c

def anti(P,m=40):
    h=P+[9]*m+[18-a for a in P[::-1]]
    return h+h[::-1]

def quotient(s,t,l):
    c=l; d=[]
    for q in (t,s,s,t):
        c,y=divmod(q+c,10); d.append(y)
    a,b,e,f=d
    return b+f-14,a-(5+l)+c-1,2*e

for l in (0,1):
    D=defaultdict(list)
    for s,t in product(range(19),repeat=2):
        if (s+t-23)%9==0: D[quotient(s,t,l)].append((s,t))
    assert set(D)==({(0,j,16-2*j) for j in range(-1,4)}
                    |{(-9,j,-2*j-2) for j in range(-6,0)}
                    |{(-10,4,10) if l==0 else (1,-7,10)})
    assert sum(map(len,D.values()))==40
    assert D[(0,0,16)]==[(8,6),(8,15),(17,6),(17,15)]
for a in range(19):
    if a==9: continue
    q=anti([10,3,a,7]); n=len(q)//2; base,g=step(q); assert g
    for s,t in product(range(19),repeat=2):
        if (s+t-23)%9: continue
        v=q.copy(); v[n-1]=v[n]=s; v[n-2]=v[n+1]=t
        w,g=step(v); assert g and w[:n-2]==base[:n-2]
        assert (w[n-1]-base[n-1],w[n-2]-base[n-2],w[n])==quotient(s,t,int(18-a>=10))
        if w[n]==16: assert w==base

def headstep(a,opp=True):
    l=0; L=[]
    for q in a:
        l,d=divmod(q+l,10); L.append(d)
    h=1-l if opp else int(a[-1]>=10); H=[]
    for q in reversed(a):
        h,d=divmod(q+h,10); H.append(d)
    H=H[::-1]
    return [x+y for x,y in zip(L,[1]+H[:-1] if h else H)],h
for r in range(1,15):
    a=[10]+[4]*r+[9]*40; gs=[]
    for _ in range(8):
        a,g=headstep(a); gs.append(g)
    assert gs==[1,0,0,0,1,0,0,0]
    assert a[:2]==([10,13] if r==1 else [9,14] if r==2 else [9,17])
a=[10]+[4]*40
for t,u in enumerate([4,8,16,14,10,2,4,8]):
    assert a[t+1:30]==[u]*(29-t)
    a,g=headstep(a,False)
assert a[:2]==[9,17]

P=[10,3,2,0]; q=anti(P); n=len(q)//2
rows=[q]; gs=[]
for _ in range(5):
    w,g=step(rows[-1]); rows.append(w); gs.append(g)
assert gs==[1,0,0,0,1]
assert [r[0] for r in rows]==[10,1,2,4,9,10]
assert [r[1] for r in rows]==[3,4,8,17,14,4]
assert [r[len(r)//2] for r in rows[1:5]]==[16,14,10,0]
for s,t in product(range(19),repeat=2):
    if (s+t-23)%9: continue
    v=q.copy(); v[n-1]=v[n]=s; v[n-2]=v[n+1]=t
    for _ in range(5): v,g=step(v)
    h=v[:len(v)//2]
    assert sum(h[i]+h[-1-i]!=18 for i in range(len(h)//2))>=5
print("SIGNED_DEFECT_LOCAL_CHECKS_PASSED")
```

Next constructive obligation: allow a changed odd-center phase from the eleven noncollision quotient states or a six-sheet nonzero charge itinerary. Compose U,V and actual center with a moving defect support (not exact anti edges). Need a physical periodic state or a genuine nonnegative-growth invariant and nonpalindromicity at every clock. No such state established here; no Lean installation was available and no axiom/replay claim is made.
