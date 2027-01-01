# Exact uniform-nine modulus selector and near-doubling jump (2027-01-01)

Status: unrestricted paper proof plus executed Python controls, no Lean kernel verification, no all-time recurrence. Original Lychrel196.reverse10, step, orbit, IsLychrel and DecimalLychrelExistence unchanged. Read main README, foundations, affine-run-existence-20261231 (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), fgf-chronological-nonreturn-20270101 (dd3f76d7a276268dd9a85ada88b818e64af43439), and recent commits 95e7edbb0f7cea8aa9f264f0b56f64d91808183f, e34e8ef0e9b18b1f0df5d6b4e9e336ef9903340a, 0c52849e85278e0cc974fd0335b059e964fa13f7. Pivot from the chronologically transient FGF family to the actual uniform-nine reembedding class in the last commit. Unlike its two-exponent increase, the following construction has unbounded exponent gain. No novelty claim against parallel researchers.

## Theorem: actual near-doubling without preexisting larger factor

For every even r>=6 there is a positive integer n of width 4r-5, divisible by 10^r-1 but NOT by 10^(2r-2)-1, such that, with m=2r-3, P=10^m and Q=10P-1,

    step(n) = (P+1)Q,
    step(step(n)) = 11P Q.

All three rows are nonpalindromes, and both successors are divisible by Q. This increases the guaranteed exponent from r to 2r-2 with exactly two genuine physical clocks. The larger divisor is not merely inherited by the constructed source. It need not retain the old divisor. No claim is made that either exponent is maximal. The finite source also satisfies the necessary late-orbit divisibility by 11.

## Exact selector (all r<=m<2r, r>=3)

Take a true width L=2m+1 numeral with every reflected digit pair summing to 9 and central digit 9. In low-to-high indexing its digits are d_i, d_m=9, d_i+d_(2m-i)=9 for i!=m. Its first digit must be nonzero. Its folded row is 9^m with true center 9.

Write M=10^r-1, s=2m mod r, b=m mod r, H_j=1+floor((2m-j)/r), N_j=H_j+[j=b], and t_j=sum of digits at positions i congruent to j mod r. Mirror reflection pairs residue j with j*=s-j mod r. Necessarily t_j+t_j*=9N_j, including the self residues, because the central digit contributes twice when counted in that reflected sum. Conversely any integer totals with this equality and 0<=t_j<=9H_j are attainable. For distinct residues each of their H_j reflected pairs allows independent split 0..9. For self residues the total is forced, including the central 9. A nonzero true leading digit can be enforced iff t_s>0: for distinct residues assign at least 1 to that digit before distributing the balance; for self residues choose the leading digit 9. There is at least one reflected pair because m>=r.

Divisibility by M is equivalent to cyclic carries c_j in 0..4 satisfying t_j=10c_j-c_(j-1), indices modulo r. Necessity: if A=sum t_j*10^j=kM, add k at units and normalize; A+k=k10^r gives initial and final carry k and all emitted digits zero. Here 0<=k<=4 and t_j<=36, so each carry <=4. Sufficiency follows by telescoping the displayed equations. Since H_j<=4 and N_j<=5, and each sum of two carries lies in 0..8, the equality 10(c_j+c_j*)-(c_(j-1)+c_(j*-1))=9N_j forces BOTH carry sums to equal N_j (reduce mod 10 and use the bounds). Hence the exact conditions are

    c_j+c_(s-j)=N_j,
    c_(j-1)+c_(s-j-1)=N_j,
    0<=10c_j-c_(j-1)<=9H_j,
    10c_s-c_(s-1)>0.

In particular c_(i+1)-c_(i-1)=N_(i+1)-N_i by subtracting the two reflected identities. Consequently all solutions can be found by trying the 25 possibilities for c_0,c_1, propagating this forced difference recurrence, and checking the displayed equalities including wraparound. This is an exact O(r) selector up to the constant 25, not a bounded integer or DFA search. It covers every integer in the specified parameter regimes.

## Explicit unbounded jump

For even r>=6, set m=2r-3, so b=r-3 and s=r-6. The residue counts are H_j=4 for 0<=j<=s and 3 otherwise. Set c_j=2 except c_(r-5)=c_(r-2)=1. The totals t_j are 18 except the last five entries, indexed r-5 through r-1, which are respectively 8,19,18,8,19. For j in 0..s reflection j*=s-j stays in that interval, so t_j+t_j*=36. For the other five residues, reflection reverses their order: (8,19), (19,8), and central self 18 paired with itself. Thus the sum is 27 except the self central 36, precisely 9N_j. Every total lies in its digit capacity. Choose the leading digit 8 and its reflected units digit 1, leaving total 10 to allocate on the leading residue (if self, the pair contributes 9 to its total, which leaves exactly 9). This is possible with the remaining pairs. Choose the digit just above the true center, at low-to-high index m+1, to be 0 and its mirror to be 9. The relevant residues r-2 and r-4 are disjoint from the leading residue group and have totals 8 and 19, so two remaining pairs suffice to allocate 8 on the former and 10 on the latter. All other groups may be split arbitrarily to meet their totals. The resulting source has the required smaller divisor by telescoping.

Let X denote the m most significant digits, and R_m its padded reversal. The full source equals 10P(X+1)-1-R_m(X). Its residue modulo Q=10P-1 is X-R_m(X), whose absolute value is strictly less than Q. The first and last digits of X are 8 and 0, so X is not a palindrome; consequently n is NOT divisible by Q. (This is a nonliteral rank gain, not just selecting a source already divisible by Q.)

Physical step: the raw symmetric coefficients are all 9 except true central coefficient 18. Thus n+reverse10(n)=10P^2+9P-1=(P+1)Q. This is true even if a source ends in zero since ordinary reversal has the same numerical value as padded reversal. The exact word of the first successor is 1 | 0^m | 8 | 9^m. Its reversal is 100P^2-20P+1, so the second successor is 110P^2-11P=11P Q. The source is nonpalindromic because every paired sum is odd; the first successor has ends 1,9, and the second ends in zero. These prove safety of the full two-clock segment uniformly, not just a finite replay.

## Chronological restrictions and renewal target

Every such folded row has residue modulo 11 independent of the digit splits: since its odd width reflects positions of the same parity, the alternating sum is 9 if m even, 0 if m odd. The existing foundations establish divisibility by 11 by time six for any positive orbit. Therefore even m cannot give a late actual entry into the uniform-nine class (though its coalescent representative may give a valid initial segment). Our even-r near-doubling family has odd m and passes this necessary restriction. This does not establish chronological reachability or closure.

A necessary issue for a true regenerative chain is that its actual source folded state must return to uniform nine with true center 9 at a later, larger odd m, or to another state admitting an analogous rank jump. The selector does not manufacture an actual predecessor of an arbitrary later row; it only chooses a finite representative of a specified common-next class. Moreover width grows at most one per ordinary clock, so repeated near-doubling at rank proportional to width requires unbounded inter-jump durations. The current two-clock construction alone cannot be iterated. Next decisive obligation: identify an actual width-scale trajectory from 11P Q to such a chronologically admissible uniform-nine row (or a finite collection of alternative rank-birth species), with nonpalindromicity on every intervening clock.

## Executed controls (Python, no Lean)

1,138 admitted (r,m) pairs for 3<=r<=60, r<=m<2r, each checked by direct integers for exact source width, smaller divisor, two actual steps and source safety. 98 forced near-doubling representatives for even r=6..200, verified source not divisible by the new modulus, divisibility by 11, both step identities and all three rows nonpalindromic. This is 2,472 actual step checks. The unrestricted proof uses the digit and carry identities, not these tests. Local lean and lake were absent. No Serotine session requested. No all-time witness.

```python
from itertools import product

def C(r,b):
    m=r+b; s=2*m%r
    N=[(2*m-j)//r+1+(j==m%r) for j in range(r)]
    for a,z in product(range(5),repeat=2):
        c=[a,z]
        for i in range(1,r-1): c.append(c[i-1]+N[i+1]-N[i])
        if not all(0<=v<=4 for v in c): continue
        if not all(c[j]+c[(s-j)%r]==N[j] and c[j-1]+c[(s-j-1)%r]==N[j] for j in range(r)): continue
        t=[10*c[j]-c[j-1] for j in range(r)]
        if all(0<=v<=9*((2*m-j)//r+1) for j,v in enumerate(t)) and t[s]>0: return c
    return None

def build(m,r,forced=None):
    c=C(r,m-r)
    if c is None: return None
    t=[10*c[j]-c[j-1] for j in range(r)]
    forced=forced or {}
    ds=[None]*(2*m+1); ds[m]=9
    t[m%r]-=9
    groups={}
    for i in range(m):
        j=2*m-i; a,b=i%r,j%r
        if i in forced or j in forced:
            x=forced[i] if i in forced else 9-forced[j]
            ds[i],ds[j]=x,9-x; t[a]-=x; t[b]-=9-x
        elif a==b:
            ds[i],ds[j]=0,9; t[a]-=9
        else:
            key=tuple(sorted((a,b))); groups.setdefault(key,[]).append((i,j) if a<b else (j,i))
    for (a,b),pairs in groups.items():
        assert t[a]+t[b]==9*len(pairs) and 0<=t[a]<=9*len(pairs)
        pairs=sorted(pairs,key=lambda p:2*m not in p)
        for i,j in pairs:
            x=min(9,t[a]) if j!=2*m else max(0,t[a]-9*(len(pairs)-1))
            if j==2*m: assert x<9
            ds[i],ds[j]=x,9-x; t[a]-=x; t[b]-=9-x
    assert not any(t) and ds[-1]>0
    return int(''.join(map(str,ds[::-1])))

def F(n): return n+int(str(n)[::-1])
count=0
for r in range(3,61):
    for b in range(r):
        m=r+b
        if C(r,b) is None: continue
        count+=1
        n=build(m,r); s=str(n); p=10**m; Q=10*p-1
        assert len(s)==2*m+1 and n%(10**r-1)==0 and s!=s[::-1]
        n1=F(n); assert n1==(p+1)*Q and F(n1)==11*p*Q
assert count==1138
for r in range(6,202,2):
    m=2*r-3; p=10**m; Q=10*p-1
    assert C(r,r-3)==[1 if j in (r-5,r-2) else 2 for j in range(r)]
    n=build(m,r,{2*m:8,m+1:0})
    assert n%(10**r-1)==0 and n%Q!=0 and n%11==0
    n1=F(n); n2=F(n1)
    assert n1==(p+1)*Q and n2==11*p*Q
    assert all(str(x)!=str(x)[::-1] for x in [n,n1,n2])
print('1138 general selectors; 98 forced genuine jumps pass')
```
