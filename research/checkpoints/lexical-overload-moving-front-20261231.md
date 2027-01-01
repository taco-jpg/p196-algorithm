# Phase-dependent lexical overload: exact transport and unbounded-depth obstruction

Date: 2026-12-31 Pacific. Scope: original decimal reverse-and-add on positive multiples of 11. This is an analytic checkpoint, not an existence certificate; no Lean kernel check is claimed. Main README and CURRENT_STATE.md were readable; issue 966 and the supplied 685ed2064c6d18d8196a61355b9b8c125f4ab9be were not accessible (404 and 422). Serotine join returned AGENT_LIMIT.

## Exact widths and transport

Let n=11K have its true decimal width L, M=L-1, and write K in exactly M digits k_0,...,k_(M-1), low first, permitting a single high pad zero. Put k_-1=k_M=0. The multiplication recurrence is

a_i=k_i+k_(i-1)+c_i-10c_(i+1), c_0=c_L=0, c_i in {0,1}, 0<=i<L.

Define S_i=k_i+k_(M-1-i) on 0<=i<M and zero outside; A_i=a_i+a_(L-1-i) on 0<=i<L. Then

K'=K+rev_M(K)-9 sum_(j=1)^M c_j 10^(M-j).

Indeed reversing the multiplication equation changes the carry polynomial by -99 sum c_j 10^(M-j), with true width L even when K is padded. rev_M here means reversing precisely the displayed M digits as a value; no change to the original n reversal.

Set s_i=S_i-9c_(M-i), b_0=0, k'_i=s_i+b_i-10b_(i+1) with 0<=k'_i<=9. Euclidean normalization gives b_i in {-1,0,1}, since -10<=s_i+b_i<=19. Let e_i be actual reverse-add carries, e_0=0, e_L=g in {0,1}, a'_i=A_i+e_i-10e_(i+1). Because n<=n'<2*10^L, true L'=L+g. New padded quotient width is M+g. b_M=0 if g=0, and b_M in {0,1} if g=1, with new high quotient digit b_M. This includes product overflow. Set b_-1=b_L=0 and f_i=c_i-c_(L-i). The exact new multiplication carries are

    c'_i=f_i+e_i-b_i-b_(i-1),   0<=i<=L.

For proof, A_i=(s_i+s_(i-1))+f_i-10f_(i+1), extending s by zero. Adding adjacent normalized quotient digits changes the carry polynomial by b_i+b_(i-1)-10(b_(i+1)+b_i). Comparing the two recurrences with zero initial carry proves the identity, including i=L in growth. There is no assumed calendar or fake center.

## Universal first-carry marker

If there is a multiplication carry, let j be the smallest positive cut with c_j+c_(L-j)>0; only j<=floor(L/2) is needed. Let d_i=k_i-k_(M-1-i), d_-1=0. At each i<j-1, palindrome equality implies d_i+d_(i-1)=0, hence d_i=0 inductively. At i=j-1 the equation is

    d_(j-1)=10c_j+c_(L-j).

As |d_i|<=9, a palindrome requires (c_j,c_(L-j))=(0,1) and first quotient mismatch d_(j-1)=1. This includes the self-reflected cut, which cannot satisfy the requirement. If no carries, n is palindrome iff the displayed K is palindrome. In overflow, a_M=1 and palindrome also requires k_0=1. Thus low-first is a sound instantaneous witness, not a propagation theorem.

## Exact F/G lexical transfer and a sharp F synchronization equivalence

For F (g=0), for all 0<=i<M the new mismatch is

    d'_i=9f_(i+1)+b_i-b_(M-1-i)-10(b_(i+1)-b_(M-i)).

For G (g=1), d'_0=s_0-10b_1-b_M; for 1<=i<M,

    d'_i=S_i-S_(i-1)+9(c_i-c_(M-i))
          +b_i-b_(M-i)-10(b_(i+1)-b_(M-i+1)).

Use antisymmetry to obtain all other indices including the real center; the final quotient digit is b_M, not an arbitrary symbol.

In F, the displayed K' is a palindrome **iff c'_i=e_i at every cut**. Proof: if d'_i=0, the equation 9f+u=10v with f in {-1,0,1}, |u|,|v|<=2 forces u=v=f. Writing T_i=b_i+b_(M-i), the equality of u,v gives T_i=T_(i+1), hence T_i=0 since b_0=b_M=0. Thus f_i=b_i+b_(i-1), and c'=e. Conversely c'=e implies f_i=b_i+b_(i-1), hence T_i+T_(i-1)=0 by reflected antisymmetry of f; T_0=0 gives T=0, and the mismatch formula gives d'=0. This is an exact center-inclusive reduction, not a claim that synchronized carries continue indefinitely.

## Exact phase-dependent palindrome test

For F, n' palindrome iff all A_i<=9. If n' is palindromic, comparing mirror digits gives e_i-e_(L-1-i)=10(e_(i+1)-e_(L-i)). Both differences are in {-1,0,1}, so both vanish; the resulting period-two equations and endpoint zeros force every carry zero. Conversely all A_i<=9 normalize without any carry and stay symmetric.

For G, n' palindrome iff A_0=11 and each A_i is 0 or 11. The leading new digit is 1, so the low digit must be 1; A_0 is 1 or 11. A_0=1 cannot generate e_L=1 (A_(L-1)=1). Start with A_0=11. Given A_(i-1)=11p (p=0 or 1), the carry out of both mirrored occurrences is p irrespective of incoming carry. Palindrome equality at i and L-i now implies A_i=10q+r, where q=e_(i+1) and r=e_(L-i). Since the reverse-side carry out of raw A_i is r, and 0<=r+incoming<=2, it must be q. Therefore A_i=11q, by induction over the entire true word. Conversely raw 0/11 independently set their outgoing carries to 0/1, and normalized digits are sums of adjacent indicators, including leading/trailing 1, giving a palindrome.

## Unbounded-depth paired counterexamples

These are parameter-uniform exact families, not merely finite test points. Both members in each pair have the same true widths, complete multiplication carry word, first overload location and orientation, first quotient mismatch position and magnitude, and next growth flag. One goes to a palindrome, the other does not.

### F: maximum first mismatch, exactly at the moving cut, even with all noncenter quotient digits identical

Base quotients X=10091 and Y=10591 give n_X=111001 and n_Y=116501; both multiplication carry arrays low-first are (0,0,1,1,0,0,0). First carry j=2 low-first; first mismatch i=1, d=9. The only quotient difference is the true central digit. Actual steps are 111001 -> 211112 (palindrome), 116501 -> 222112 (not). Both preserve width and have raw pair sums <=9 for the first member, whereas the second has an overload.

For every r>=2 form

    K_X(r)=10^(4+2r)+10^r X+1,
    K_Y(r)=10^(4+2r)+10^r Y+1.

This is the same palindromic outer collar with r digits per side, comprising outer 1 and r-1 zeros. Multiplication by 11 introduces disjoint outer 11 blocks; the inner product has unchanged six digits. No seam carry is possible. The new true product width is 6+2r, j=r+2, i=r+1, d=9; full carry words remain identical. Addition with reversal acts independently on the disjoint blocks (outer 11 -> 22). The inner successor is respectively 211112 or 222112. Hence one whole successor is palindrome and the other is not, for arbitrarily deep front and exact shared true center location. This refutes even a phase-tagged first-marker propagation rule with maximal mismatch at its moving front, supplemented by the complete old multiplication carry word but omitting center value.

### G: arbitrarily deep low-first cut with same first quotient mismatch

For h>=0 let displayed quotient strings be

    X_h = (20)^h 22089 (09)^h,
    Y_h = (20)^h 20019 (09)^h.

Here powers denote concatenation. The base products are 242979 and 220209, both with carry array (0,0,1,0,0,0,0), low-first j=2, first quotient mismatch i=0,d=7. Each added outer block has zero next to the old word, so no seam carry is introduced, and the first carry is shifted by 2h. The true product width is 6+4h. Outer product digits are 2 on the high side and 9 on the low side, so A_i=11 in each added position; the inner A_i are exactly those of the base. The X inner raw is all 11; the Y inner raw is (11,2,2,2,2,11) low-first (verify directly from 220209: 9+2=11, 0+2=2, 2+0=2, etc.). Both grow, but X successor is 1 followed by 5+4h digits 2 followed by 1, i.e. 1222221 at h=0, and always palindrome. Y has a raw 2, hence its successor is never palindrome. This is an unbounded-width G obstruction as well.

## Constructive consequence and remaining gap

An all-time lexical invariant must correlate the moving front with the full future raw-overload witness, not just position, magnitude, phase or old multiplication carry word. The exact synchronization equivalence suggests a two-channel constructive target: at every F clock retain a true raw A>=10, and at every G clock retain a true raw A outside {0,11} (or A_0!=11). Transport c' and d' with the exact identities above, retaining signed carry and true center. A sufficient alternative is to show only finitely many violations. No forward-invariant nonempty finite-root family meeting these obligations has been obtained here. The counterfamilies do not rule out richer correlated/global invariants.

## Reproducer (Python 3, exact integers)

```python
def digits(n, width=None):
    a = list(map(int, str(n)[::-1]))
    return a + [0]*((width or len(a))-len(a))
def mul(n):
    L=len(str(n)); M=L-1; k=digits(n//11,M); c=[0]; a=[]
    assert n%11==0 and len(k)==M
    for i in range(L):
        z=(k[i] if i<M else 0)+(k[i-1] if i else 0)+c[-1]
        a.append(z%10); c.append(z//10)
    assert c[-1]==0 and a==digits(n)
    return k,c,a
def marker(k,c):
    L=len(c)-1
    j=next((j for j in range(1,L//2+1) if c[j] or c[L-j]),None)
    i=next((i for i in range(len(k)) if k[i]!=k[-1-i]),None)
    return (j,None if j is None else (c[j],c[L-j]),i,0 if i is None else k[i]-k[-1-i])
def check(n):
    k,c,a=mul(n); M=len(k); L=M+1
    A=[x+y for x,y in zip(a,a[::-1])]
    b=[0]; kp=[]; e=[0]
    for i in range(M):
        z=k[i]+k[-1-i]-9*c[M-i]+b[-1]; kp.append(z%10); b.append(z//10)
    for z in A: e.append((z+e[-1])//10)
    nn=n+int(str(n)[::-1]); kk,cc,aa=mul(nn); g=e[-1]
    assert len(str(nn))==L+g
    assert kk==kp+([b[-1]] if g else []) and (g or b[-1]==0)
    assert all(-1<=v<=1 for v in b)
    for i in range(L+1):
        assert cc[i]==c[i]-c[L-i]+e[i]-(b[i] if i<=M else 0)-(b[i-1] if i else 0)
    if not g: assert (kk==kk[::-1])==(cc==e)
    assert (aa==aa[::-1])==((A[0]==11 and all(v in (0,11) for v in A)) if g else max(A)<=9)
    j,p,i,d=marker(k,c)
    if a==a[::-1]:
        assert (i is None if j is None else p==(0,1) and i==j-1 and d==1)
    return nn,g,aa==aa[::-1],c,marker(k,c)
for n in range(11,2000000,11): check(n)
for r in range(2,101):
    x,y=(check(11*(10**(4+2*r)+10**r*K+1)) for K in (10091,10591))
    assert x[1:3]==(0,True) and y[1:3]==(0,False)
    assert x[3:]==y[3:] and x[4]==(r+2,(1,0),r+1,9)
for h in range(101):
    x,y=(check(11*int('20'*h+K+'09'*h)) for K in ('22089','20019'))
    assert x[1:3]==(1,True) and y[1:3]==(1,False)
    assert x[3:]==y[3:] and x[4]==(2*h+2,(1,0),0,7)
print("exact transport and paired families pass")
```

The finite test supplements the proofs; it is not an all-time argument. No forbidden Lean constructs are used, and no Lean verification is represented.

## Executed local verification

A Python 3 run including the displayed F/G mismatch formulas and integer quotient formula reported:

```
exact transport and phase tests: PASS on 181818 consecutive positive multiples of 11 and 200 paired families (400 additional transitions)
```

No Lean executable or network clone was available in the local runtime. This is exact integer checking, not kernel certification.
