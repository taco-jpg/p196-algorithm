# Diagonal GFG: forward variable-count stock conversion and contact law

2027-01-01, Serotine researcher #1036. Status: **exact arithmetic derivation plus reproducible symbolic Python certificate; not Lean-kernel checked; not an existence proof**. Supplied source 8b75e6a97fbc6199ce02158cf180f253f8871d35 was not retrievable (422); the all-A subfamily is independently realized below. No reliance on an auxiliary chosen clock or on numerical scans over seed counts.

## Real seed and whole-number normalization

Let T(n)=n+reverse_decimal(n). For k>=1, take the ordinary decimal seed
`9995 (141)^k 120 (000)^k 0548` (spaces denote concatenation).
Its pair sums are [17,13,14,5] (1,4,1)^k [1], odd doubled center 4.
Its first original clock is exactly `18445 (141)^(2k+1) 6547`: the raw symmetric coefficient word is [17,13,14,5] (141)^(2k+1) [5,14,13,17]. The raw caps evaluate to 18445 and 6547. Three further symbolic clocks give

* 93006 (552)^(2k) 55 71028
* 175024 (105)^(2k) 1 131067
* 9351 (552)^(2k+1) 55 1638 = N_k.

All these clocks and the initial seed are safe by the first/last digit mismatch. The actual widths are 6k+11, 6k+12, 6k+12, 6k+13, 6k+13. The given GFG output family has exactly this fourth-clock canonical numerical image, independently of the choice of pair-sum split.

333 N_k = 3114067 * 10^(6k+9) - 304546. Proof: the raw symmetric pair-sum word is [8,13,5,1] (552)^(2k+1) 55 [1,5,13,8]. Its caps evaluate to 9351 and 1638; sum the geometric progression with ratio 1000. The true center belongs to one continuous stock, not two separately chosen stocks.

## Exact symbolic physical step

A state (H,p,S,D) describes the ordinary digit word H followed by the prefix of p^infinity of length ell=6k+D-|H|-|S| followed by S. p is a three-digit word with digit sum 3 or 6 mod9. The total width is exactly 6k+D; H has nonzero leading digit. Pad both caps to r=max(|H|,|S|) from the periodic stock, preserving its phase. Now ell=6k+D-2r. The reversed interior block is q_i=p[(ell-1-i) mod3]; its phase depends on D and r, not k. In base1000, set P=int(p), Q=int(q). Since P+Q=2P mod9 !=0 mod9, P+Q !=999. Thus every full block, with either incoming carry, emits outgoing carry c=floor((P+Q)/1000). The stable new block is W=(P+Q+c) mod1000 and W=2P mod9. Process the true suffix first, then the rightmost partial block of ell mod3 digits and at most one full settling block. The remaining whole blocks are all W, with exact carry c into the actual head. Add the padded head and reversed padded suffix plus c; its digit length determines the genuine G/F clock. Trim caps only when a digit matches the appropriate continuation of the stock. The proof is ordinary positional base1000 addition, including the actual center and both ends; the minimum k condition requires a full stable block to remain at every step.

The exact symbolic transcript reaches a uniform stock for the first time at t=73 (t measured from N_k), valid for every k>=9. All t=0..73 have a reflected-digit mismatch within the outermost three pairs. At t=73 the exact numeral is

H = 9767960622086185089749873622848019248031863441957
S = 8690343692297430197493153790470894926791271697668

H || 2^(6k-49) || S, actual width 6k+49. Both caps have 49 digits; k=9 already gives a nonempty five-digit stock. Here 2^j means decimal concatenation, not integer exponentiation.

## Variable-time coalescence obstruction

N_k=4+6k mod9, and T doubles mod9. Equality T^t(N_k)=T^u(N_m) requires t-u=4(m-k) mod6 and equal actual widths, i.e. g_t(k)-g_u(m)=6(m-k). For t,u<=73 and k,m>=9 the symbolic width trace yields exactly 41 eligible pairs with t>u; their first four actual digits differ. Therefore no unequal-clock numerical coalescence in this entire all-width rectangle. This is a symbolic cap/stock calculation, not a finite list of seed trials.

Thereafter, as long as the central stock remains physically separated from both caps and contains three central consecutive digits, a uniform stock stays uniform under *every genuine head calendar*. Its digits follow 2,4,8,7,5,1,2,... because each stable block transforms by doubling mod999. Thus no later such stock state can coalesce with any t<73 state whose true central three digits are a rotation of a nonuniform stock. Both clocks >=73 with surviving central stock require t-u=0 mod6 and m-k=0 mod3.

For any physical decimal orbit of width>=2, let q be outer pair sum. G occurs iff q+inner carry>=10, and sends q>=10 to q-9 or q=9 to 10. A maximal G-run has length at most 3. If it has length 2 or 3, it ends at q=1, so is followed by at least three F clocks; length 1 is followed by at least one F. Hence in any interval of d clocks, 2*#G <= d+3. In a shared precontact cap calendar an unequal-count postuniform alias with t>u has m-k>=3 and >=18 extra growths; combining with t-u divisible by 6 yields t-u>=36. This bound does not assume an alternating clock calendar.

## Exact uniform contact law (including last stock digit)

For actual equal-width r-digit caps H,S (S padded), and uniform interior length ell>=0 with d in {1,2,4,5,7,8}, write n=H*10^(r+ell)+d*R_ell*10^r+S. Here R_ell=(10^ell-1)/9 and rev_r reverses exactly r digits, including zeros. Put (b,d')=divmod(2d,9),
U=H+rev_r(S)+b, V=S+rev_r(H)-b*10^r, (epsilon,V0)=divmod(V,10^r).
Then epsilon in {-1,0,1}, d'+epsilon in [0,9]. Exactly
T(n)=(U+d'/9)*10^(r+ell)+V-d'*10^r/9.
For ell>=1 the output word is decimal(U) || (d')^(ell-1) || digit(d'+epsilon) || pad_r(V0).
For ell=0 it is (U+epsilon)*10^r+V0. In particular the last stock digit is consumed at ell=1, and the true head receives the residual carry epsilon at ell=0. These formulas do not assume a fixed width or fake center. When symmetric caps overlap, resegmentation is required rather than applying a negative ell.

## Standalone symbolic certificate (Python 3)

```python
from itertools import combinations
def dig(p,i,n): return ''.join(p[(i+j)%3] for j in range(n))
def ceil6(n): return -((-n)//6)
def trim(x):
    H,p,S,D,K=x
    while len(H)>1 and H[-1]==p[-1]:
        H=H[:-1]; p=p[-1]+p[:-1]
    while S and S[0]==p[(D-len(H)-len(S))%3]: S=S[1:]
    return H,p,S,D,K
def step(x):
    H,p,S,D,K=x
    r=max(len(H),len(S))
    a=r-len(H); b=r-len(S)
    S=dig(p,D-len(H)-len(S)-b,b)+S
    H+=dig(p,0,a); p=dig(p,a,3)
    e=D-2*r; q=dig(p,0,0)+''.join(p[(e-1-i)%3] for i in range(3))
    P,Q=int(p),int(q)
    assert P+Q!=999
    c=(P+Q)//1000
    W=str((P+Q+c)%1000).zfill(3)
    assert int(W)%9==2*P%9 and int(W)%9 in (3,6)
    carry,L=divmod(int(S)+int(H[::-1]),10**r)
    L=str(L).zfill(r); rem=e%3; used=rem
    if rem:
        carry,z=divmod(int(p[:rem])+int(q[:rem])+carry,10**rem)
        L=str(z).zfill(rem)+L
    if carry!=c:
        carry,z=divmod(P+Q+carry,1000)
        assert carry==c
        L=str(z).zfill(3)+L; used+=3
    K=max(K,ceil6(used+3-e),0)
    A=str(int(H)+int(S[::-1])+c)
    g=len(A)-r; assert g in (0,1)
    return trim((A,W,L,D+g,K))
x=trim(('18445','141','6547',12,0))
for _ in range(3): x=step(x)
assert x[:4]==('9351','552','1638',13) and x[4]<=9
seq=[trim(('9351','552','1638',13,0))]
while len(set(seq[-1][1]))!=1:
    assert len(seq)<=73
    seq.append(step(seq[-1]))
assert len(seq)==74
assert seq[-1]==('9767960622086185089749873622848019248031863441957',
                 '222','8690343692297430197493153790470894926791271697668',49,9)
for H,p,S,D,K in seq:
    assert K<=9
    r=max(len(H),len(S),3)
    assert 54+D-2*r>=3
    HH=H+dig(p,0,r-len(H))
    SS=dig(p,D-len(H)-len(S)-(r-len(S)),r-len(S))+S
    assert HH[:3]!=SS[::-1][:3]
count=0
for u,t in combinations(range(74),2):
    A,p,S,D,K=seq[t]
    B,q,V,E,J=seq[u]
    if (D-E)%6: continue
    shift=(D-E)//6
    if (t-u-4*shift)%6: continue
    count+=1
    assert (A+dig(p,0,4))[:4]!=(B+dig(q,0,4))[:4]
assert count==41
print('PASS symbolic 74 states, 41 exclusions, threshold k>=9')
```

The longer independent Python replay was executed locally and reproduced the symbolic states, exact uniform entry, 41 cap exclusions, safe prefix, and concrete arithmetic diagnostics. Lean 4.19.0 unavailable in local runtime (no lean/lake, network DNS blocked), so no kernel receipt is asserted.

## Open obligation

The two-cap uniform recurrence may still yield a later-to-later genuine variable-time alias or a contact-induced resegmentation. No such alias or nonempty first-hit-descending class was established. The uniform region itself is not a nonpalindrome witness; no infinite stock or infinite seed is used. Neither the arbitrary-width prefix nor the postuniform conditional obstruction proves a Lychrel number exists.
