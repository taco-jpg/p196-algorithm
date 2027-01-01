# Neutral inner cap: reflected ports, parametric contact clocks, and dual birth

Status: analytic carry identities plus an independently replayed finite contact family; **not** an all-time return or a decimal Lychrel existence proof. No Lean compilation was available for this new note. Source: NeutralSingletonRelay.lean exact blob d11943300b602c72f0b6bc3ad9b53dfe9dbae713, publication c5d6651a35b06af69a86a2a6433a2300d9c7c4ee. The two-step source extension by centered 18^m is checked below for a concrete m and lifted at the indicated cuts in u,v; the general extension is the separate native task.

## 1. Physical equations, including the growing leading boundary

Index folded pair sums q_i from outside toward the true center. Let l_i be the low-side incoming carry and h_{i+1} the high-side incoming carry; l_0=0, and the outgoing high carry h_0=g is the actual growth bit. Set

    l_{i+1}=floor((q_i+l_i)/10),  h_i=floor((q_i+h_{i+1})/10)
    L_i=q_i+l_i-10*l_{i+1},      H_i=q_i+h_{i+1}-10*h_i.

For an even word with n pairs, h_n=l_n. For an odd word of actual center digit c, h_n=floor((2c+l_n)/10) and the center residue is (2c+l_n) mod 10. On a flat clock, q'_i=L_i+H_i. On growth, q'_0=1+L_0 and q'_i=H_{i-1}+L_i for interior i>=1. The true center and the possible extra pair are supplied by the ordinary low-to-high digit output, never an invented port.

Complement C(q)=18-q with both carries complemented transforms L,H into 9-L,9-H. Reflection swaps low and high. These identities follow directly by substituting in the two carry equations; quotient and remainder remain in their physical ranges.

**Neutral cap anchor.** Suppose an exterior prefix P matches C(P) at an internal cut s, with complement-compatible right input port. A preceding high shield of at least two 18s supplies l_s=1. On a flat clock exterior h_0=0, hence h_s=1, and the shield's last high residue is 9. On growth exterior h_0=1, hence h_s=0: the shield's last 18 supplies high residue 8, while its low residue is still 9. Thus the first internal growing pair is 8+(9-L_0)=18-(1+L_0), the exact complement of the true exterior leading pair. Every matched interior pair also complements. The last shield pair stays 18 (flat: 9+9; growth: preceding shield H=9 and its own L=9). This is an exact left anchor, **conditional on the right port**. It does not imply that the fixed 51-pair complement survives the terminal mismatch; the right edge must be tracked.

## 2. Exact extreme-front equations

Use an isolated folded collar surrounded by constant extreme tails, with the actual external F/G calendar. Constant 0 and 18 pin carries to 0 and 1 respectively, so separate collars are independent until their stock separation reaches one pair. For the first nonzero at s following a zero tail, l_s=0 and H_{s-1}=h_s. On F the new first nonzero is s-1 iff h_s=1, otherwise s (if h_s=0 then q_s+h_{s+1}<=9 and L_s>0). On G it is exactly s, since q'_s=h_s+(q_s mod 10)>0 for every q_s>0. Earlier sites remain zero.

For the last nonzero at r preceding a zero tail, on F the new last nonzero is r+1 iff l_{r+1}=1, otherwise r. On G it is exactly r+1, since q'_{r+1}=(q_r mod 10)+l_{r+1}>0. Complement proves the identical statements for first/last non-18 with the flat indicator reversed (carry different from 1). These formulas include q=10 and q=9; no bounded-speed assumption on a nine run is needed.

For the isolated seam 0|18, initially at cut b, extend the tails conceptually in both directions. It has q_i+q_{K-i}=18 with K=2b-1. Complement plus reflection sends the low carry to the complemented high carry at the reflected port, so L_i+H_{K-i}=9. Flat clocks preserve K; growing clocks replace K by K+1 because the high residue is delayed one site. Therefore its left/right fronts expand by the same indicator on every flat clock. Let f(t) count those flat clocks; let G(t) count growths in the first t clocks. Then seam left front s=b-f(t), right front r=b-1+G(t)+f(t), and non-extreme collar width is G(t)+2f(t). Here the collar can contain extreme values internally; width is the entire interval between the two outer fronts.

For the neutral cap to its left, let a(t) count the flat clocks on which the cap's rightmost nonzero extends by one into its zero tail. Its right front advances by G(t)+a(t). If initial zero length is N=w+7 and terminal high length is M, initial word even, the residual original separating zero stock and terminal 18 stock, while isolated, are exactly

    Z(t)=N-G(t)-a(t)-f(t),
    H(t)=M-ceil(G(t)/2)-f(t).

The second equation subtracts the right-front advance G+f but adds floor(G/2) actual new folded pairs. The true center is 9 on odd rows while the high terminal stock remains insulated. These identities hold through the first arrival at residual 1 if both stocks had length >=2 at each preceding clock. After that, use exact coupled carries; do not extrapolate isolated fronts through contact.

At any selected clock where both consumption counters increase by one (in particular growth even->odd), choose N=G+a+f+1, M=ceil(G/2)+f+1. Both stocks then first reach residual 1 simultaneously, provided N>=7 and the exterior calendar is maintained. Add any desired slack to one stock to postpone its contact independently. More generally, choose the two lengths from the monotone counters for distinct first-contact clocks. This is parametric contact scheduling, not a search over arbitrary width pairs.

In particular the terminal shield is necessarily consumed if it is treated only as a passive inherited stock through infinitely many growths. An actual positive reverse-add orbit has unbounded digit length (strictly increasing integers), so infinitely many growths. Renewal must create a new shield or change geometry. Also, before contact, the isolated seam collar has width W=G+2f, smaller than the sum N+M required by the simultaneous-contact schedule: N+M=W+ceil(G/2)+a+2. Two wholly internal new reserves inside that isolated seam cannot replace both original reserves at these lengths. Actual contact mixing or another source of nine material is necessary.

## 3. Exact stock-birth constraint

For a flat output run of >=2 pairs all equal to 18, each site must have both residues 9. The only possibilities (q; equal incoming, equal outgoing carries) are (9;0,0), (18;1,1), (8;1,0). Adjacent sites require reversed carry types. Since (0,1) does not occur, the last type cannot occur in a run of length >=2. The entire run thus comes from a uniform 9 run with both carries zero, or a uniform inherited 18 run with both carries one. Complement gives the 0 version: a uniform 9 run with both carries one, or an inherited zero run with carries zero. For a growing output extreme run of length >=3, the internal k-1 input pairs have both residues 9 (or both zero) and obey the same classification. Thus a genuinely new long stock needs a true nine resource, not merely re-labeling an old extreme lineage. Reflection of the isolated anti-complement seam makes the two matched nine runs have complementary carry ports, giving simultaneous 18/0 birth on a flat clock whenever their ports are 00/11.

## 4. Concrete synchronized contact and genuine but insufficient dual birth

Clock t=0 is the output of the two neutral relay clocks. Choose u=v=100 initially. Use GFFF repeated through t=52 (verified from actual leading carry, not imposed on the decimal orbit). A long-stock reference N=107, M=105 gives at t=49 G=13, a=6, f=7: zero stock [387,468), terminal shield [495,586), odd true center 9. Therefore choose N=27 (w=20), M=15. At t=48 the residual stocks both have length 2; t=49 they both have length 1. t=50 and t=51 still have the single residual zero and terminal 18. At t=52 both residual stocks disappear; the center remains 9 but the final pair is 17.

There is a real dual birth at this contact: at t=50 and 51, q[393:397]=q[406:410]=9^4. At t=50 the ports on both are (1,0); t=51 ports are (0,0) on the first and (1,1) on the second. These are reflected intervals (axis K=802). The flat clock t=51->52 yields q[393:397]=18^4, q[406:410]=0^4. Both are genuinely new, but both are internal and only length four; six pairs follow the new zero stock, followed by actual odd center 9. This is not a centered renewal.

The two exterior stock cuts at zero-based indices 100 and 260 have adjacent equal q=9 and q=18 respectively throughout the concrete replay, including the two initial relay clocks, with constant physical carries on each cut. Inserting any number of copies at either cut leaves each carry unchanged and inserts the same output q at that cut (on G use H_{i-1}+L_i; adjacent residues agree). Thus the entire finite contact and birth holds for arbitrary u,v>=100, with downstream positions shifted by (u-100)+(v-100). This is a finite parametric family, not a repeatable macro. All rows have odd q in the exterior nine stock, so cannot be decimal palindromes.

## 5. Reproducible direct decimal replay

Standard Python, no solver, one analytically chosen contact width plus one long-stock reference. The physical folded calculation is checked against direct integer reverse-and-add every clock. Zero-based half-open pair intervals.

```python
A0=[2,11,1,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,14,12,14,12,12,11,14]
B0=[4,7,6,6,4,6,4,12,12,15,7,7,15,6,18,18,16,14,11,6,4,2,18,7,6,18,4,0,6,4,10,14,12,14,12,12,9,14,2,5,6,18,18,15,9,15,4,1,7,17,17,7,16]
A=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12]
B=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]
C=[18-x for x in A]+[10]

def step(p,c):
    raw=p+([] if c is None else [2*c])+p[::-1]
    out=[]; k=0
    for q in raw:
        k,r=divmod(q+k,10);out.append(r)
    if k:out.append(k)
    n=len(out)//2
    return [x+y for x,y in zip(out[:n],out[::-1][:n])],out[n] if len(out)%2 else None,k

def seed(p):
    hi=[min(9,x) for x in p];lo=[x-y for x,y in zip(p,hi)]
    return int(''.join(map(str,hi+lo[::-1])))

def fold(n):
    d=list(map(int,str(n)));k=len(d)//2
    return [d[i]+d[-1-i] for i in range(k)],d[k] if len(d)%2 else None

def carry(p,c):
    l=[0]
    for q in p:l.append((q+l[-1])//10)
    h=[0]*(len(p)+1)
    h[-1]=l[-1] if c is None else (2*c+l[-1])//10
    for j in range(len(p)-1,-1,-1):h[j]=(p[j]+h[j+1])//10
    return l,h

def fixture(w,m):
    u=v=100
    p=A0+[9]*(u+5)+B0+[18]*(v+5)+B0[::-1]+[9]*(w+5)+[14]+[18]*m
    c=None;n=seed(p);rows={}
    for t in range(-2,53):
        assert fold(n)==(p,c)
        assert any(x%2 for x in p)
        l,h=carry(p,c)
        if t>=0:assert h[0]==int(t%4==0)
        if t==0:assert p==A+[9]*(u+9)+B+[18]*(v+5)+C+[0]*(w+7)+[18]*m and c is None
        rows[t]=(p,c,l,h)
        p,c,g=step(p,c);n+=int(str(n)[::-1]);assert h[0]==g
    return rows

ref=fixture(100,105)
p,c,_,_=ref[49]
assert p[387:468]==[0]*81 and p[386]!=0 and p[468]!=0
assert p[495:]==[18]*91 and p[494]!=18 and c==9
assert 387-368==13+6 and 475-468==7
hit=fixture(20,15)
for t,(p,c,l,h) in hit.items():
    assert p[99:101]==[9,9] and p[259:261]==[18,18]
    assert l[99]==l[100]==l[101] and h[99]==h[100]==h[101]
    assert l[259]==l[260]==l[261]==h[259]==h[260]==h[261]==1
p,c,_,_=hit[48]
assert p[386:388]==[0,0] and p[-2:]==[18,18] and c is None
for t in [49,50,51]:
    p,c,_,_=hit[t]
    assert p[387]==0 and p[386]!=0 and p[388]!=0 and p[-1]==18 and p[-2]!=18 and c==9
for t,ports in [(50,((1,0),(1,0))),(51,((0,0),(1,1)))]:
    p,c,l,h=hit[t]
    for j,(x,y) in zip([393,406],ports):
        assert p[j:j+4]==[9]*4
        assert all((l[k],h[k+1])==(x,y) for k in range(j,j+4))
p,c,_,_=hit[52]
assert p[387]!=0 and p[-1]==17 and c==9
assert p[393:397]==[18]*4 and p[406:410]==[0]*4
assert len(p)-410==6
print("direct replay and insertion witnesses PASS; no renewal")
```

## 6. Stronger true-center exhaustion and rebirth gate (after either contact)

The terminal high-stock erosion bound actually survives arbitrary contacts to its left. Define a proper terminal high stock to be a nonempty suffix 18^M of an even row, or of an odd row with actual center digit 9. Let r be the rightmost non-18. In a safe row r exists (all pairs 18 would force every mirrored digit pair equal). As long as M>0, the low carry at the true center is 1, and the true center sends back high carry 1 in both parities. The right-front proof from section 2 applies without any isolation of the inner collars: F advances r by 1 iff l_{r+1}=0, and G advances r by exactly 1. When an even row grows, the actual new center is 9 and there is no new pair; when an odd center-9 row grows, the actual extra pair is 18. Odd flat clocks retain center 9. Hence, through the first exhaustion,

    M(t)=M(0)-G(t)+floor((G(t)+epsilon)/2)-F_R(t),

where epsilon is the initial parity (0 even, 1 odd) and F_R counts flat advances of the rightmost non-18. In particular M cannot increase and every even->odd growth consumes one pair, irrespective of anything happening to the zero stock or the cap to its left. A nondecreasing renewal with positive growth must pass through actual exhaustion of this proper high stock, not just contact with the other stock.

**Necessary new centered-nine resource.** After exhaustion, the first proper terminal high stock of length k>=2 must be born from an even row ending in at least k nines with both carry channels zero. This statement is about the first *long* proper stock; a singleton or an odd row with some other center digit does not suffice.

Proof by predecessor parity and growth:
* Even F: the flat extreme-run classification in section 3 forces the input suffix to be 9^k with carry 00 or 18^k with carry 11. The second is inherited and cannot be the first long proper stock.
* Even G: the new center is H_last. Proper center 9 requires H_last=9, while every one of the k terminal output pairs requires L_i=9 and H_{i-1}=9. Thus each of the last k input pairs has both residues 9 (including H_last from the true center). The same classification forces 9^k/00 or inherited 18^k/11.
* Odd F: a new center 9 requires 2c+l_n in {9,19}, hence l_n=1 and c=4 or 9. Terminal output pair 18 then needs L_last=H_last=9. With l_n=1 this forces q_last=18 and incoming carries both 1. The high center carry is 1 only for c=9. Thus the predecessor already has proper high stock; the nonincrease bound excludes a new long stock.
* Odd G: the extra terminal output pair is H_last+z, where z=(2c+l_n) mod 10. To equal 18 both digits must be 9, so again l_n=1 and c=4 or 9. If c=9, h_n=1, and H_last=9 with l_n=1 forces q_last=18 (q_last=8 would give l_n=0). The proper stock is inherited and nonincreasing. If c=4, h_n=0 and H_last=9 forces q_last=9; l_n=1 then forces l_{n-1}=1 and L_last=0. The penultimate output pair is H_{last-1}+L_last<=9, so the new proper stock has length exactly one, not k>=2.

This is an exact true-center gate beyond the isolated-seam front calculation. In particular at the demonstrated t=52 contact, the center is 9 but q_last=17, so the next odd->even growth cannot regenerate a proper high stock even of length one: l_n=h_n=1, z=9, H_last=8, and the extra terminal pair is 17. A successful postcontact switch must produce a genuinely even terminal nine resource with carry 00 (or adopt a fundamentally different return geometry). This is a mathematical necessary condition, not a Lean-checked theorem or a completed renewal.

## Remaining obligation

A postcontact coupled cap must return to a genuine finite seed family with new sufficiently long stocks, the original leading/center constraints, and a nondecreasing renewal parameter map. Neither the left anchor nor the demonstrated dual birth supplies that missing return. In particular no invocation of MultiwallRenewalClosure is justified yet. Target the coupled postcontact nine-resource condition above rather than assume the passive terminal shield can recharge itself.
