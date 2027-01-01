# Exact terminal-nine birth charge and the multiwall entry's last-flat obstruction

Status: **PAPER PROOF + exact finite carry-relation evaluations and literal integer controls, NOT Lean-verified.** No decimal Lychrel existence claim. The supplied strict native commit IDs 87e27f3ba74ead9ea356c56bf2a35c228d9e5426 and c2a823cd7648dacdcb69069193aad463a44c6732 returned GitHub 422 in this session. The accessible source for the actual cap constants is research/checkpoints/variable-time-reset-center/scan.cpp, blob df8dbc7fd64d266c34be7780282ebc85ea2ee076. The original definitions are lean/P196/Foundations/LychrelDigitSums.lean lines 116–138. Lean 4.19.0 is unavailable in this execution container. No Lean source, theorem, checker, axioms, or prior files altered.

## 1. Exact odd-to-even growth terminal-nine charge

Use units-first source raw coefficients q_i=q_(N-1-i), actual carries c_i in {0,1}, normalized digits e_i=q_i+c_i-10c_(i+1), c_0=0. On a growth step N=2m+1 to N+1, e_N=1. Suppose output folded coefficients are all 9 at i=l,...,m, including the actual last pair. At radial cut i set a=c_i, b=c_(N-i), h=e_(N-i), z=h+a-b. For i<m, let a'=c_(i+1), b'=c_(N-i-1), h'=e_(N-i-1). Output 9 gives e_i=9-h and

    q_i = 9-h+10a'-a
    h' = q_i+b'-10b
    z' = 9-z+11(a'-b).

If a'=1,b=0, then h+h'=19+b'-a, so h=h'=9, a=1,b'=0. The state (1,0,9) is a self-loop, raw q_i=9. Its putative a'=0 exit has q_i=-1. If a'=0,b=1, h+h'=-1+b'-a, so h=h'=0, a=0,b'=1. The state (0,1,0) is a self-loop, raw q_i=9. Its putative a'=1 exit has q_i=19. These two states cannot close at the true odd center: the actual terminal carry condition is a'=b, giving q_m=-1 or 19 respectively. Thus on the entire suffix every edge is normal, a'=b, and z'=9-z. The extremes z=-1,10 are precisely the two forbidden states. Therefore 0<=z<=9 and, including the terminal coefficient,

    q_i = 9-z_i+9 b_i,
    q_i+q_(i+1) = 9+9(b_i+b_(i+1)) in {9,18,27}.

If l>0, the same identity extends to the immediately preceding source pair q_(l-1). Indeed an opposite-outgoing-carry pair there can only be raw 9 and would force one of the two forbidden states at l. Hence c_l=c_(N-l+1), and q_(l-1)=z_l+9a_l.

Consequences: a long genuine growth birth needs an alternating residue modulo 9 right through the true center, including the preceding pair when present. A sustained matched-high region gives alternating x,27-x; matched-low gives x,9-x. In particular two adjacent raw 18s or two adjacent raw 0s are impossible anywhere in this precursor suffix. The center coefficient must be even, not a free virtual variable. This is a necessary restriction on the physical renewal, not a claim that a matching exterior can be reached.

For comparison, the flat terminal-nine predecessor graph has the known exact edges 00 --4--> 01 --14--> 11 --14--> 10 --4--> 00, with 9 loops on 01 and 10. The charge difference #14-#4 has absolute value at most 1 on a true terminal suffix (potential 0,-1,0,1); the terminal is diagonal. See also research/checkpoints/centered18-renewal-gate/README.md for the earlier flat graph.

A concrete standalone growth-birth example with high guard is odd raw [17,11] followed by alternating 16,11,..., with even center 16, i.e. m=2j ordinary radial center index. Growth emits even [8,10] ++ 9^(2j-1). The next flat step gives even [17,1] ++ 0^(2j-1). All three literal words can be nonpalindromic; choose high digits min(9,q), low q-high, center 8 initially. Source digit sum mod 9 is 0; source mod 11 is 5j+9, so j=7 mod 11 also realizes zero mod 99. This is only a control illustrating the exact gate, not a reset to the actual recharge caps.

## 2. Exact flat inverse charge and the actual final cap

For a true even-to-even flat step use radial carry state (a,b), where a is low incoming and b is high outgoing. The next state (a',b') is low outgoing and high incoming. For output folded y, the complete inverse is:

    d = y mod 2
    b' = a XOR d
    normal: a'=b, q=floor(y/2)-a(1-d)+10b
    extra: if y=9 and a!=b, stay at (a,b) with q=9.

Keep a normal edge only if 0<=q<=18, floor((q+a)/10)=a', floor((q+b')/10)=b. Proof: y=2q+a+b'-10(a'+b), hence parity fixes b'. Unequal outgoing carries force q=9 with opposite inputs and y=9; all remaining edges are normal. Actual flat exterior starts 00, true even terminal is 00 or 11.

For the actual recharge entry X=P53 9^(15+u) W51 18^(6k+13) rev(W51) 9^(15+v) comp(W51) 0^B, B=3k+7, the last twenty coefficients of comp(W51) are

    18,5,6,18,0,7,17,10,2,0,13,16,16,9,12,7,6,6,4,10.

Starting from all four states, the exact successive reachable sets are:

    00 01 11 | 01 10 11 | 01 10 11 | 01 11 | 10 11
    00 10 | 00 01 | 00 10 | 00 01 | 00 10
    00 01 | 00 10 | 00 01 | 01 11 | 10 11
    00 10 | 00 01 | 00 10 | 00 01 | 00 10.

Thus no flat predecessor of X can have centered raw 9 on the terminal B pairs with actual incoming port 11. Indeed the long zero suffix requires 00 throughout for a zero ancestor or 11 throughout for a nine ancestor; the 01->10 exceptional zero edge dies on the next zero. The cap permits only 00. A growth predecessor of this even X has odd width and cannot be the source of a long centered raw-9 stock under the centered-zero genealogy (the odd raw center is even). In particular X cannot itself be the new centered-zero birth.

## 3. Genuine physical new centered-nine birth entering the exact cap in FFF

There nevertheless is a three-flat-clock family, for **every k,u,v>=0**, reaching exactly X from a source with no terminal raw 9. Work backwards through the three actual flat clocks on the entire nonzero cap H=P...comp(W). The product state lists the final, middle, first inverse cut states in that order. Start (00,00,00). Apply the elementary charge formula above three times at each output column. Exact finite-set evaluation gives these stabilization identities:

* after P and 15 nines: all 64 triple states; one more nine leaves the set unchanged;
* after W and 13 eighteens: six states; six more eighteens leave it unchanged;
* after rev(W) and 15 nines: the set is unchanged by one more nine;
* after comp(W), the possible first-clock states with final-clock=00, middle-clock=11 are exactly {00,01}.

These equalities (not merely the sizes) are asserted and recomputed in the source below. Therefore they apply to all arbitrary u,k,v by induction. Choose first-clock cut (0,B mod 2). Append B deterministic normal output-nine edges along the four-cycle. They give a terminal source alternating blocks of 4 and 14 (no raw 9); the true terminal is diagonal because the start parity was chosen appropriately. The next row has terminal 9^B with actual 11 on its following flat clock; the next row has 0^B with actual 00 on the final flat clock; the final row is X. No width/parity change or virtual center is used. In every such path the final cap ends in 10, the intermediate zero cap in 5, and the centered-nine cap in 12, by the unique last-column inverses at the required cut states. Thus there is a genuine matched-high guard on the actual new centered-nine stock.

Realize the first coefficient word by high digits min(9,q) and low q-high. The first coefficient is 1 (10 -> 5 -> 2 -> 1); the first digit is 1 and last digit 0, so this is a positive nonpalindrome. The next row has odd raw 9s, the following row has odd outer coefficient 5, and X has odd raw coefficients; hence all are nonpalindromic. This is an all-parameter actual finite entry path to the unchanged recharge family, not a physical cycle.

## 4. The FFF birth path is sterile as a late reset

Crucial failure discovered after the construction: this particular new birth route cannot be entered from a genuine preceding orbit step, even allowing **all** inverse choices, not just the displayed 4/14 representative.

Four flat predecessors are impossible: the outer coefficient goes 10->5->2->1->0. A positive source cannot have outer raw 0. A preceding growth before the two flats (GFF) is impossible already on the first three target columns 10,4,6. The two flat inverse outer coefficients begin 2,11,1. A growth producing them must emit low digit 1 from source outer raw 11 and has preceding high digit 1 or 2; emission 11 at the next column forces high digit 2, low 9, raw 18. Its next high digit is 8 or 9, which cannot emit folded coefficient 1.

For a growth preceding three flats (GFFF), include the actual growth state (a,b,h) from section 1. It starts (0,1,1). At any requested growth output coefficient y, v=y-h must be 0..9. For each a',b' in {0,1}, use q=v+10a'-a, h'=q+b'-10b, requiring q in 0..18 and h' in 0..9. Thus the complete inverse is exact on every ordinary source column. The final source center is not examined here because the required cap cut is already impossible.

On the same actual cap H, the four-state-product subset after P and 15 nines has size 130 and is invariant under another nine; after W and 13 eighteens it has size 3 and is invariant under six more eighteens; after rev(W) and 15 nines it is invariant under one more nine. After comp(W) the full set of possible cut tuples is exactly

    (00,00,00,(0,0,0))
    (00,00,00,(0,1,1))
    (00,00,00,(1,1,0)).

In particular none has middle inverse state 11. This rules out every GFFF history which regenerates centered zero on the penultimate flat and then retains it into X. Along with FFFF and GFF exclusion, the FFF new-birth family is not an actual late-orbit precursor. Any genuine reset from the odd endpoint Y must use a different calendar and/or older centered-zero stock; the short flat tail is not a renewal. This is why the newly constructed finite family cannot be claimed as a Lychrel proof.

## Reproduction (Python 3, original literal decimal controls)

Run the following self-contained source. It asserts stabilization by set equality, all cap cut sets, and 45 full ordinary-integer triple-step controls. No bounded search over k,u,v is used in the stabilization argument.

```python
from functools import lru_cache
import sys
if hasattr(sys,"set_int_max_str_digits"): sys.set_int_max_str_digits(0)
P=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9]
W=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]
C=[18-x for x in W]
D=(0,0); H=(1,1)
def f(s,y):
    a,b=s; d=y%2; bp=a^d; ap=b
    q=y//2-a*(1-d)+10*b
    if 0<=q<=18 and (q+a)//10==ap and (q+bp)//10==b:
        yield (ap,bp),q
    if y==9 and a!=b: yield s,9
def g(s,y):
    a,b,h=s; v=y-h
    if not 0<=v<=9: return
    for ap in range(2):
        q=v+10*ap-a
        if not 0<=q<=18: continue
        for bp in range(2):
            hp=q+bp-10*b
            if 0<=hp<=9: yield (ap,bp,hp),q
def paths(s,y,ng):
    if not s:
        yield (),()
        return
    E=g if ng and len(s)==1 else f
    for t,q in E(s[0],y):
        for ts,qs in paths(s[1:],q,ng):
            yield (t,)+ts,(q,)+qs
@lru_cache(None)
def advance(states,y,ng):
    return frozenset(t for s in states for t,_ in paths(s,y,ng))
def walk(states,word,ng=False):
    for y in word: states=advance(states,y,ng)
    return states
S4=frozenset((a,b) for a in range(2) for b in range(2))
s=S4; hist=[]
for y in C[-20:]:
    s=frozenset(t for x in s for t,_ in f(x,y))
    hist.append(" ".join("".join(map(str,x)) for x in sorted(s)))
assert hist == ["00 01 11","01 10 11","01 10 11","01 11","10 11",
    "00 10","00 01","00 10","00 01","00 10",
    "00 01","00 10","00 01","01 11","10 11",
    "00 10","00 01","00 10","00 01","00 10"]
for ng in (False,True):
    init=(D,D,D)+(((0,1,1),) if ng else ())
    a=walk(frozenset([init]),P+[9]*15,ng)
    assert len(a)==(130 if ng else 64) and walk(a,[9],ng)==a
    b=walk(a,W+[18]*13,ng)
    assert len(b)==(3 if ng else 6) and walk(b,[18]*6,ng)==b
    c=walk(b,W[::-1]+[9]*15,ng)
    assert walk(c,[9],ng)==c
    out=walk(c,C,ng)
    if ng:
        assert out==frozenset((D,D,D,x) for x in [(0,0,0),(0,1,1),(1,1,0)])
    else:
        assert {s[2] for s in out if s[:2]==(D,H)}=={D,(0,1)}
assert not walk(frozenset([(D,D,(0,1,1))]),P[:3],True)
def construct(k,u,v):
    cap=P+[9]*(15+u)+W+[18]*(6*k+13)+W[::-1]+[9]*(15+v)+C
    B=3*k+7
    hist=[{(D,D,D):None}]
    for y in cap:
        hist.append({t:(s,qs) for s in hist[-1] for t,qs in paths(s,y,False)})
    state=(D,H,(0,B%2))
    assert state in hist[-1]
    x,z,w=[],[],[]
    for j in range(len(cap),0,-1):
        state,(i,jj,kk)=hist[j][state]
        x.append(i); z.append(jj); w.append(kk)
    x.reverse();z.reverse();w.reverse()
    assert x[-1]==5 and z[-1]==12 and w[0]==1
    state=(0,B%2)
    for _ in range(B):
        state,q=next((t,q) for t,q in f(state,9) if q!=9)
        w.append(q)
    assert state[0]==state[1] and set(w[-B:])<={4,14}
    return w,z+[9]*B,x+[0]*B,cap+[0]*B
def realize(q):
    hi=[min(9,x) for x in q];lo=[x-h for x,h in zip(q,hi)]
    return ''.join(map(str,hi+lo[::-1]))
def fold(s): return [int(s[i])+int(s[-1-i]) for i in range(len(s)//2)]
for k in [0,1,2,3,20]:
    for u in [0,1,9]:
        for v in [0,2,11]:
            a,b,c,d=construct(k,u,v)
            n=int(realize(a)); assert str(n)!=str(n)[::-1]
            for t in (b,c,d):
                n+=int(str(n)[::-1]); s=str(n)
                assert len(s)==2*len(t) and fold(s)==t and s!=s[::-1]
print("Exact cap subset equalities and 45 literal controls passed")
```

Independent additional literal controls extended the newly constructed initial integers through the existing recharge clock count, for (k,u,v)=(0,0,0),(1,2,9),(2,10,1). All 190,214,238 ordinary steps were nonpalindromic respectively, with final odd widths 559,605,629 and exact previously reported Y cap/stock/true center. This tests the handoff, not the native Lean claim. It does not establish a return from any Y, and section 4 eliminates the exhibited short birth route for such a return.

**Remaining mathematical target:** use the true-center alternating charge on a different calendar, or make a new centered-zero stock earlier and retain it through the cap evolution with a genuine matched exterior. A repeated physical renewal, complete all-time safety, and kernel verification are still missing.
