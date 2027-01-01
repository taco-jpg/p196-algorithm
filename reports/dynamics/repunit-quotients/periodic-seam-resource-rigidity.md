# Periodic-seam locality and parameter-changing resource rigidity

Status: original-map paper proof; NOT Lean checked. No decimal Lychrel witness or all-time nonpalindromic family is claimed. Independent of fixed denominator tuple enumeration and inverse-fiber searches. The five-step width-clock result is already present in the repository (commit 5c2b7d097b017988dfc8f696914ff1daafd26d23); its elementary argument is repeated for completeness.

## 1. Exact physical seam propagation

Let F(n)=n+reverse10(n), n>0, with true decimal width L. Write digits d_0,...,d_(L-1) least significant first, and let L' be the true width of F(n). Then L' is L or L+1, including when n ends in zeros. For a positive integer p, define the p-defect set D_p(n)={i: 0<=i<L-p, d_i != d_(i+p)}. Define the augmented folded defect set

    E_p(n) = {0} union {min(i,L-1-p-i): i in D_p(n)}.

Theorem: for every r' in E_p(F(n)) there exists r in E_p(n) with |r'-r| <= p+1.

Proof. Set s_i=d_i+d_(L-1-i) for 0<=i<L, c_0=0, c_(i+1)=floor((s_i+c_i)/10). The output digit at each old position is (s_i+c_i) mod 10; c_L is the possible new leading digit. These are physical carries of the original operation, not freely selected ports. For a raw sum s in [0,18], the carry map on {0,1} is nondecreasing, hence constant zero, constant one, or identity. Every composition of such maps is also idempotent.

Consider an output defect i. If i<p its folded distance is <=p-1. If i+p>=L, validity implies L'=L+1 and i=L-p, so its folded distance is zero. Otherwise i>=p and i+p<L. Suppose s_j=s_(j+p) for all i-p<=j<=i. The two consecutive p-digit raw-sum blocks ending at positions i-1 and i+p-1 have the same carry map H. Thus c_i=H(c_(i-p)) and c_(i+p)=H(c_i)=c_i, by idempotence. Since s_i=s_(i+p), the output digits at i and i+p agree, a contradiction.

Consequently there exists j in [i-p,i] with s_j!=s_(j+p). At least one of d_j!=d_(j+p) or d_(L-1-j)!=d_(L-1-j-p) holds. Therefore j or its reflected index L-1-p-j belongs to D_p(n). Both have the same folded coordinate r=min(j,L-1-p-j). The function i -> min(i,L-1-p-i) is 1-Lipschitz on the old valid range; changing L to L' changes its value by at most 1. The output coordinate r'=min(i,L'-1-p-i) thus satisfies |r'-r|<=|i-j|+1<=p+1. For r'=0 choose r=0. QED.

This includes the true center, arbitrary parity, arbitrary trailing zeros, and both growth cases. It does not require the strictGF calendar, particular head, or residue. Iterating the directed inclusion gives

    E_p(F^T(n)) subset of {x: distance(x,E_p(n)) <= (p+1)T}.

Important: directed inclusion, not equality or two-sided Hausdorff continuity; seams may annihilate. The bound is useful for excluding macroscopic *creation*, not proving persistence or safety.

## 2. Clock bound and macroscopic seam creation

For a nongrowth step, let a be the actual leading digit and b the last digit. Then a+b+c_(L-1)<=9, so the new last digit is a+b and the new leading digit is a+b+c_(L-1). Their sum is at least 2(a+b). Initially a+b>=1. Five consecutive nongrowth steps would require a+b>=16 before the fifth, impossible. Thus at most four successive nongrowth clocks; this also covers one-digit inputs.

If T clocks increase width by exactly g, there are g growth clocks and g+1 nongrowth stretches, so T<=5g+4. Combining with Section 1,

    distance(r',E_p(n)) <= (p+1)(5g+4)

for each final folded defect r'. In particular a seam created at distance at least epsilon*m from all initial folded seams and endpoints requires width increase >= (epsilon*m/(p+1)-4)/5. A variable-time macro with bounded width increment cannot evade locality by using an unbounded number of clocks.

## 3. Rigidity of affine parameter changes

Let C be a nonempty open cone in R^d and let n(u)>0 be defined on C intersect Z^d, with exact width L(u)=ell*u+c, ell a row vector. Fix p and suppose a finite set S of distinct linear row forms, containing zero, describes observable folded seams in the following precise sense: for all allowed u, E_p(n(u)) and {s*u:s in S} have Hausdorff distance <=B, uniform B. This is a hypothesis to CHECK on the actual digit words, not merely on algebraic exponents. A bounded-period rational-block template with bounded collars can satisfy it after refining into a cone on which the cut orders, folded sides, and visible seams are fixed. Invisible boundaries must not be counted. Finite phase-dependent periods admit a common period p.

Suppose M(u)=Au+b maps the allowed lattice domain to itself, and for each u there is a positive integer T(u) with the exact recurrence

    F^T(u)(n(u)) = n(M(u)),

where this denotes F iterated T(u) times. Assume the macro width increase is uniformly bounded. No restriction on how T(u) is chosen is needed.

Theorem: ell*A=ell and S*A is a subset of S. If S union {ell} spans the dual resource space and A is invertible, then A has finite order. Consequently after a bounded number of macros the parameter update is a pure translation. If A is singular, the same observable-spanning assumption implies that the sequence of powers A^k is eventually periodic; no genuinely expanding or shearing linear resource dynamics is possible in this class.

Proof. The width increment ell*(A-I)*u+ell*b is bounded on the full-dimensional unbounded lattice cone. For each x in C take lattice u_k=k*x+O(1) in C for sufficiently large k, and divide by k to conclude ell*(A-I)*x=0, hence ell*A=ell. The clock bound supplies a uniform T_max. For any s in S, the final folded defect set has a point within B of s*M(u); by directed locality this point is within (p+1)T_max of a source defect, which is within B of some r*u with r in S. Thus

    min_(r in S) |(s*A-r)*u| <= 2B+(p+1)T_max+|s*b|.

Set u=u_k and divide by k. For every x in C, some r in S has (s*A-r)*x=0. A finite union of proper linear hyperplanes cannot contain an open cone. Therefore s*A=r as linear forms for one r in S. This holds for every s.

Set V=S union {ell}. Right multiplication by A maps V into V. If A is invertible this is a permutation on V. Some positive q (the permutation order, at most |V|!) therefore satisfies v*A^q=v for every v in V. Spanning implies A^q=I. In particular M^q(u)=u+sum_(j=0)^(q-1) A^j*b. Without invertibility, there are finitely many maps V->V, and the action on spanning V uniquely determines a linear map, so the powers A^k take finitely many values. Their deterministic recurrence implies eventual periodicity. QED.

Corollary: with two independently observable resources a,b, width a+b+c and sole nonzero folded seam a in an open chamber 0<a<b (up to a bounded collar), any invertible affine bounded-width macro preserving that chamber has A=I. Indeed the width row is fixed, and a must map to itself, since it cannot map to zero under an invertible A. The two rows span. More generally a finite permutation of visible seam slopes merely relabels resources and disappears in a bounded macro power.

If a proposed positive-time recurrence is repeatable on its entire domain with width increment zero, the five-step clock immediately contradicts indefinite repetition. In the bounded-growth affine case the increment is ell*b, necessarily a positive integer for a repeatable macro.

## 4. Consequence for the constructive lane

The genuinely different search spaces after this result are (a) translations of independent block sizes with fixed finite seam slopes, including finite phases and bounded collars; (b) a variable-time renewal whose width gain scales with the distance at which it creates new macroscopic seams; (c) unbounded degree/period or resource-dependent collars for which no common finite observable seam model holds. A nonlinear split must respect the explicit distance budget of Section 2. None of these is excluded by the theorem. For a translation certificate, physical cuts, normalized carries, true center and all intermediate nonpal conditions still need proof. No such passing macro has been found here.

## 5. Independent exploratory controls

The locality statement was tested with exact Python integer arithmetic on n=1..19999 and 10000 pseudorandom positive integers of variable width (Random(196965)), p=1..min(width+1,11), 215106 total (n,p) checks, no counterexample. The paper proof, not these checks, establishes the bound.

Separate translation-shape probe: 2500 random variable-degree constant-run templates, up to 80 true original clocks per template, suppress exact length only for runs >=15, require at least two such runs, stop at palindrome. Random seed 196964. 198735 states, 119686 eligible states, 48 stopped at palindromes, zero repeated shapes within the same trajectory and thus zero nondecreasing growing returns. This is a finite exploratory negative result, not an exclusion of arbitrary templates. The complete compact reproduction follows.

```python
import random,itertools
r=random.Random(196964)
states=eligible=repeats=growing=stopped=0
for trial in range(2500):
    parts=[]
    k=r.randint(4,12)
    for j in range(k):
        d=str(r.randrange(1 if j==0 else 0,10))
        l=r.randint(30,70) if r.random()<0.7 else r.randint(1,8)
        parts.append(d*l)
        if r.random()<0.45:
            parts.append(''.join(str(r.randrange(10)) for _ in range(r.randint(1,6))))
    s=''.join(parts); n=int(s); seen={}
    for t in range(81):
        states+=1
        if s==s[::-1]:
            stopped+=1
            break
        runs=[(d,len(list(g))) for d,g in itertools.groupby(s)]
        long=tuple(l for _,l in runs if l>=15)
        if len(long)>=2:
            eligible+=1
            key=tuple((d,l if l<15 else 0) for d,l in runs)
            if key in seen:
                delta=tuple(a-b for a,b in zip(long,seen[key]))
                repeats+=1
                if min(delta)>=0 and max(delta)>0: growing+=1
            else: seen[key]=long
        if t<80:
            n+=int(s[::-1]); s=str(n)
print(states,eligible,repeats,growing,stopped)
# 198735 119686 0 0 48
```

## 6. Limitations

No Lean executable available in this chat environment; no kernel verification claimed. No new Serotine registration was possible due AGENT_LIMIT. The result is a structural obstruction and a scoped exploratory search, not the requested existential theorem. In particular it does not eliminate variable-time growing-width returns, evolving periods or nonregular coefficient families. Next constructive target is the variable-time case with macroscopic seam creation and commensurate width growth, or an explicit translation on an admissible multi-gap cone rather than arbitrary affine mixing.
