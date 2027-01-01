# Exact multi-block cyclic residue mass and physical rank reacquisition (2027-01-01)

Status: unrestricted paper arguments and executed independent Python controls; no Lean kernel run, no all-time certificate. Original reverse10, step, orbit, IsLychrel and DecimalLychrelExistence unchanged. Reviewed current main affine-run-existence-20261231 README (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), width-band-modulus-carry-defect-20270101 README (44ddb7f9f72db0335e128c52508a5ada5c8d77f7), Foundations/LychrelDigitSums.lean (8a865176625283648a8a20dd2411ed77670eb0a2) and recent commit results cf94605ee4befe79873206106d012bf2f2294eaf, fd1b7184e9ca7e945b3350fa9b991594a805fc52, a3a575e0201f8f96543b4428ce8ed0a3e733ab9b. Other cyclic-carry work exists (00ec6df594d433de95175ef141970a04f31698a7); no novelty priority claimed. This lane concerns aggregate physical residue classes of genuine finite decimal integers, including width growth and factor reacquisition, not cyclic surrogate orbit dynamics.

## 1. Exact bounded-block persistence classification

Fix r>=2, Q=10^r-1, and a positive canonical decimal integer n of length L with Q|n. Write d_i for its digits in low-to-high order. Define S_j=sum_{i mod r=j} d_i and K=ceil(L/r). All subscripts on residue vectors are cyclic modulo r. There is a unique integer vector C satisfying

    S_j=10 C_{j+1}-C_j.

Indeed summing with cyclic radix weights starting at j gives Q*C_j = sum_{k=0}^{r-1} S_{j+k}10^k. Every such rotated weighted sum is divisible by Q because 10 is invertible modulo Q, and direct subtraction verifies the displayed equation. All C_j are positive, since n is positive. Also C_j<=K: each rotated sum is at most 9K*(Q/9). This bound is independent of contact lengths or width parity.

The actual reversal, including when trailing zeros disappear, satisfies

    reverse10(n) = 99*10^(L-1)*X (mod Q),
    X=sum_j C_j 10^((-j) mod r).

Proof: reverse residue is sum_j S_j 10^(L-1-j) with negative exponents interpreted modulo Q. Substitute S_j and shift j+1 to j. The coefficient of the shifted term is 100 rather than 10, giving 99. This identity is unrestricted in L.

If L<=9r, C_j are decimal digits 1..9. Since gcd(99,Q) is 9 for odd r and 99 for even r, Q divides step(n) iff X is a multiple of Q/gcd(99,Q). For odd r, the multiples are the repeated single digits 1..9. For even r, the multiples are repetitions of a padded two-digit block 01,...,99, with both digits nonzero because every C_j is positive. There are no hidden radix carries in these repeated-block products. Thus, throughout this width band,

    Q|step(n) iff C_{j+2}=C_j for all j
              iff S_{j+2}=S_j for all j.

The last equivalence follows from the carry equation and uniqueness, including odd r where period two on the cycle forces period one. This is an exact classification, not just a necessary defect cancellation heuristic. Beyond 9r use the original X congruence; the digit-periodicity converse is not asserted.

## 2. Physical growth and three-state persistence gate

Perform the original full addition with physical incoming carries e_i: e_0=0, e_{i+1}=floor((d_i+d_{L-1-i}+e_i)/10). Include e_L as the appended leading digit when it is 1. Define H_j=sum_{1<=i<=L, i mod r=j} e_i. This includes the actual final carry, not a cyclic replacement for the terminal carry. If S' denotes the aggregate for the actual successor, direct grouping yields

    S'_j=S_j+S_{L-1-j}+H_j-10 H_{j+1}.

Consequently, when S is two-periodic, S' is two-periodic iff H is two-periodic. One direction follows directly; for the converse put V_j=H_{j+2}-H_j and subtract the equations to get V_j=10 V_{j+1}; iterating around the cycle gives V=0. Both actual states are divisible by Q under this assumption, and their unique cyclic mass vectors satisfy

    C'_j=C_j+C_{L-1-j}-H_j.

Here the reflected vector is valid because C_{j+1}=C_{j-1}. This is an exact finite-dimensional resource update that includes width growth. In particular if n and step(n) are both at most 9r digits, Q divides all three of n, step(n), step(step(n)) iff S and H are two-periodic. For odd r, this forces the total physical carry count to be a multiple of r. For even r it forces each parity-residue carry count to agree within that parity class, hence total carry count is a multiple of r/2. No claim that these constraints alone imply safety.

## 3. Genuine rank destruction and reacquisition across two growth clocks

For every integer r>=6, start from n=8^r 7^r 3^r (digit concatenation; exponent denotes repetition, not integer power). The following are exact physical orbit rows. Every row is nonpalindromic.

    t=0: 8^r 7^r 3^r
    t=1: 1 2^r 5^r 2^(r-1) 1
    t=2: 2 4^(r-1) 8 1^(r-2) 07 4^(r-1) 2
    t=3: 4 8^(r-2) 951 2^(r-2) 5 8^(r-1) 4
    t=4: 9 7^(r-2) 803 4^(r-2) 18 7^(r-3) 68
    t=5: 184 5^(r-3) 617 8^(r-3) 727 5^(r-3) 47
    t=6: 930 1^(r-4) 2896 7^(r-4) 5893 1^(r-4) 028
    t=7: 1750 2^(r-4) 6882 5^(r-4) 2875 2^(r-4) 067

The full symmetric raw column sum words (read either way) for t=0..6 are below; notation x:k is value x repeated k times, omitted k=1. They follow by aligning each listed row with its exact reverse, cutting at both sets of run boundaries. All displayed affine lengths are positive for r>=6. Starting carry zero, process each constant run by emitting (x+incoming)%10 and updating the carry floor((x+incoming)/10), then emit the stabilized digits on the remaining columns. Append the final carry iff one. This proves the row identities for every r, with the true central digit(s) included in the full word, no independent central approximation.

    0: 11:r 14:r 11:r
    1: 2 4:r-1 7 10:r-1 7 4:r-1 2
    2: 4 8:r-1 15 1 2:r-3 1 15 8:r-1 4
    3: 8 16:r-2 17 10 3 4:r-3 3 10 17 16:r-2 8
    4: 17 13 14:r-3 16 1 7 8:r-3 7 1 16 14:r-3 13 17
    5: 8 12 9 10:r-4 12 8:2 15 16:r-4 15 8:2 12 10:r-4 9 12 8
    6: 17 5 0 2:r-4 5 17:2 11 14:r-4 11 17:2 5 2:r-4 0 5 17

Safety: rows 0,4,5,6,7 differ at the two outer digits. Rows 1,2,3 differ at an unmatched run boundary. Specifically: at index r, row 1 compares 2 vs 5, row 2 compares 8 vs 7, and at index r-1 row 3 compares 9 vs 8. Thus all are genuinely safe.

Summing each row modulo Q by cyclic residue weights gives residues

    [0,0,0,9*10^(r-1)+9,0,0,0,8*10^(r-1)+217].

These are exact representatives for r>=6 (geometric run sum d*(10^k-1)/9, with shifts reduced modulo Q). At t=3 the inherited gcd is gcd(99,Q) because multiplication of the defect by 10 is congruent to 99. At t=4 the entire arbitrary-size factor is freshly reacquired, then persists through the second physical growth t=4->5. Growth clocks are 0->1, 4->5, 6->7, widths 3r,3r+1,3r+1,3r+1,3r+1,3r+2,3r+2,3r+3. Thus the earlier first-growth modulus collapse is not a universal obstruction; physical multi-block cancellation permits exact destruction and reacquisition. This is a finite relay, not an all-time invariant.

## 4. Next decisive obligation

Find an actual regenerative transition which increases r, or restores a factor while adding an independently extensible block, with the aggregate C/H gate and actual boundary geometry both closed. A fixed r with a bounded number of blocks cannot cover an unbounded orbit. The present seven-clock relay is safe but not self-returning. Do not mistake the exact aggregate gate for a proof that physical carries of the required types can always be realized.

## 5. Executed audit

Local Python output: 16,530 cyclic aggregate controls (8,267 periodic cases), plus 195 parameter values r=6..200, 1,365 whole-integer transitions for the displayed relay. All assertions passed. Random inputs included widths beyond the nine-block digit criterion; only the unrestricted residue identity was checked there. No Lean/lake executable was available; no Serotine session requested. The argument is not kernel-verified.

```python
from random import Random
def rev(n):return int(str(n)[::-1])
def sums(n,r):
    s=[0]*r
    for i,x in enumerate(reversed(str(n))):s[i%r]+=int(x)
    return s
def per(s):return all(s[i]==s[(i+2)%len(s)] for i in range(len(s)))
def carries(s):
    r=len(s); Q=10**r-1
    a=sum(v*10**i for i,v in enumerate(s)); assert a%Q==0
    c=[a//Q]
    for v in s:
        assert (v+c[-1])%10==0
        c.append((v+c[-1])//10)
    assert c[-1]==c[0]
    return c[:-1]
def check(n,r):
    L=len(str(n));Q=10**r-1;s=sums(n,r);c=carries(s)
    assert all(1<=v<=(L+r-1)//r for v in c)
    x=sum(c[j]*10**((-j)%r) for j in range(r))
    assert rev(n)%Q==99*pow(10,L-1,Q)*x%Q
    y=n+rev(n);sy=sums(y,r)
    if L<=9*r:assert (y%Q==0)==per(s)==per(c)
    a=list(map(int,reversed(str(n))));h=[0]*r;e=0;out=[]
    for i in range(L):
        z=a[i]+a[L-1-i]+e;out.append(z%10);e=z//10;h[(i+1)%r]+=e
    if e:out.append(e)
    assert int(''.join(map(str,out[::-1])))==y
    assert sy==[s[j]+s[(L-1-j)%r]+h[j]-10*h[(j+1)%r] for j in range(r)]
    if per(s):
        assert y%Q==0
        cy=carries(sy)
        assert cy==[c[j]+c[(L-1-j)%r]-h[j] for j in range(r)]
        assert per(sy)==per(h)==per(cy)
        if len(str(y))<=9*r:assert ((y+rev(y))%Q==0)==per(h)
    return per(s)
rng=Random(196);count=0;positive=0
for r in range(2,31):
    Q=10**r-1
    for k in range(1,12):
        for _ in range(30):
            m=rng.randrange(10**((k-1)*r),10**(k*r));n=m*Q
            positive+=check(n,r);count+=1
for r in range(2,31):
    for k in range(2,10):
        for _ in range(30):
            c0=rng.randrange(1,k);c1=c0
            if r%2==0:
                valid=[v for v in range(1,k+1) if 0<=10*v-c0<=9*k and 0<=10*c0-v<=9*k]
                c1=rng.choice(valid)
            c=[c0 if j%2==0 else c1 for j in range(r)]
            s=[10*c[(j+1)%r]-c[j] for j in range(r)]
            a=[0]*(k*r)
            for j,v in enumerate(s):
                for i in rng.sample(range(k),k):
                    d=min(v,9);a[i*r+j]=d;v-=d
                assert v==0
            n=int(''.join(map(str,a[::-1])));assert n>0 and n%(10**r-1)==0
            positive+=check(n,r);count+=1
print('Cyclic aggregate controls:',count,'periodic cases:',positive)
for r in range(6,201):
    Q=10**r-1
    rows=['8'*r+'7'*r+'3'*r,'1'+'2'*r+'5'*r+'2'*(r-1)+'1','2'+'4'*(r-1)+'8'+'1'*(r-2)+'07'+'4'*(r-1)+'2','4'+'8'*(r-2)+'951'+'2'*(r-2)+'5'+'8'*(r-1)+'4','9'+'7'*(r-2)+'803'+'4'*(r-2)+'18'+'7'*(r-3)+'68','184'+'5'*(r-3)+'617'+'8'*(r-3)+'727'+'5'*(r-3)+'47','930'+'1'*(r-4)+'2896'+'7'*(r-4)+'5893'+'1'*(r-4)+'028','1750'+'2'*(r-4)+'6882'+'5'*(r-4)+'2875'+'2'*(r-4)+'067']
    for t,s in enumerate(rows):
        n=int(s);assert n!=rev(n)
        assert n%Q==[0,0,0,9*10**(r-1)+9,0,0,0,8*10**(r-1)+217][t]
        if t<7:assert n+rev(n)==int(rows[t+1])
        if n%Q==0:check(n,r)
print('Two-growth reacquisition family:',195,'parameters,',195*7,'actual transitions')
```
