# High-mass actual rank multiplication (six and ten blocks)

Status: analytic candidate / exact symbolic arithmetic; NOT Lean accepted, no all-time existence claim. Original operation is Lychrel196.step and safety is Lychrel196.Palindrome avoidance, including time 0 (lean/P196/Foundations/LychrelDigitSums.lean). The rank is a guaranteed minus-factor exponent, not necessarily the maximal one. All reversals below use true source width unless explicitly padded. No new branch or PR.

## A. Six-block rank-tripling and exact inverse selector

Let b be a positive even integer, Q=10^b, M=Q-1, k=3b, R=Q^3, L=6b. Write rev_w for exactly w padded digits; rev for actual ordinary reversal. For any 0<X<R with rev_k(X)=Y=R-1-X, set the symmetric raw deficit word q (L digits, high to low) equal to X|Y (both width k). Construct D of padded width L by splitting every mirror pair of q into two nonnegative digits whose sum is q at that pair. At each even residue t mod b, assign the six digits of D in that column total 19, and the six reflected digits total 8. This is possible independently for each even t: reflected residue b-1-t is odd; the six available pair capacities sum 27 because the high and low halves are complementary, so every integer 0..27 is realizable by splitting the six intervals [0,q_i]. No pair is visited twice. The true top digit of D is at most 8 (its residue is odd). Put N=R^2-1-D, so N has exactly L digits and actual reversal equals padded reversal numerically even if N ends in zero.

Deficit column totals 19,8 alternating from least significant end give sum of six Q-blocks of D = M, and sum of six reversed blocks = 2M. Consequently N and rev(N) are divisible by M, with block masses j=5, j*=4. These masses are not the individual quotient residues modulo 9; their sum gives the quotient residue sum. N cannot be a palindrome, since its two masses differ. By construction D+rev_L(D)=XR+Y exactly (raw digits at most 9). Hence
T1=step(N)=2(R^2-1)-(XR+Y)=R^2+YR+X-1.
C=YR+X=(R-1)(Y+1) is a palindrome of padded width L; T1=R^2+C-1=(R-1)(2R+1-X), a genuine rank tripling. For a=X mod 10>0, C has true width L, and rev(T1)=10C-R^2+1, since C-1 changes only its units digit. Thus T2=step(T1)=11C. T1 is nonpal: its difference from its reversal is (R-1)(2R-7-9Y), nonzero since 2R-7 is 4 mod 9. If a=0, T1 ends in 9 while beginning in 1, still safe, but the T2 formula is not claimed.

A concrete all-width subclass: b=2m, A=(Q-1)/99, N=A*(87+76Q+75Q^2+85Q^3+86Q^4+86Q^5). Deficit blocks from low to high are A*(12,23,24,14,13,13). Raw deficit sums are A*(43,54,65,56,45,34); opposite triples sum to 99 coefficientwise. X=A*(56+45Q+34Q^2). This proves the exact formula for T1 above. N starts 8 ends 7; T1 starts 1 ends 5; T2 starts 7 ends 6 (Y begins 65). Both factors persist at T1,T2. No repeated renewal follows.

## B. Nonlinear carry retention and safety through a third actual clock

For 1<=a<=4, let c_i be the L digits of C, low to high, with c_-1=c_L=0. They satisfy c_i=c_(L-1-i) and c_(i+k)=9-c_i for 0<=i<k. The raw convolution of 11C is s_i=c_i+c_(i-1), 0<=i<=L; s is symmetric. Let u_i be the actual outgoing decimal carries normalizing s. Then u_0=0, u_k=1 (s_k=2(9-a)>=10), and s_(i+k)=18-s_i for 1<=i<k. The identity floor((19-z)/10)=1-floor(z/10) for 0<=z<=19 gives u_(i+k)=1-u_i by induction. The top convolution digit is a+u_(L-1)<=5, so the true width of T2 is L+1 and u_L=0.

Put W=sum_{i=0}^{L-1} u_i 10^(L-1-i). Exact reversal of the normalized convolution gives rev(T2)=T2-99W. In particular T2 is nonpal since W>0. Folding the complementary carries gives W congruent to (R-1)/9 modulo R-1. Hence T3=step(T2)=22C-99W is also divisible by R-1.

For a=1, T3 is necessarily nonpal: T2 has outer digit sum at most 3 and so the addition has no overflow; its true center digit is 6+u_(k-1), creating a carry in that center. A length-preserving reverse-add output palindrome forces every outgoing carry zero: mirror output equality forces both carry differences zero separately (a factor 10 on the outgoing difference), then the zero boundary carries propagate inward. Thus N,T1,T2,T3 are all nonpal for every even b and every such anti-complement X ending in 1. This is an arbitrary payload family, not a fixed cap search.

## C. Five-clock symbolic subfamily and exact failure at sixth

Let h=3b/2>=6 (b>=4 even), S=10^h, R=S^2, Y=1^h 8^h (digit words, ^ denotes repetition), X=rev_k(Y). The selector in A gives a finite N. Write T_t=step^t(N) and H_t=T_t/(R-1)-1. Exact canonical words:

t | H_t | T_t
--|-----|----
2 | 1 2^(h-2) 30 7^(h-1) 8 | 1 2^(h-2) 30 7^(2h-2) 69 2^(h-1) 1
3 | 2 4^(h-2) 604 5^(h-2) 7 | 2 4^(h-2) 604 5^(2h-3) 395 4^(h-2) 2
4 | 4 8^(h-3) 9198 1^(h-2) 5 | 4 8^(h-3) 9198 1^(2h-4) 0801 8^(h-2) 4
5 | 9 7^(h-2) 3061 2^(h-4) 31 | 9 7^(h-2) 3061 2^(2h-4) 6938 7^(h-4) 68

Each table row and actual step is a polynomial identity in S, obtained by concatenation v -> v*10^ell + d*(10^ell-1)/9 for a run d^ell; reversing the list of runs gives the actual reverse because all listed words start nonzero. The symbolic reproducer below verifies the identities. H2=11Y+10; H_(t+1)=H_t+10R-rev(H_t) for t=2,3,4; the low units digits 8,7,5 respectively dominate the leading K=1,2,4, so the block subtraction V-K is borrow-free. All four T words are nonpal: T2,T3 by B, T4 by an inward mismatch (the initial 8 run has h-3 copies and the terminal 8 run has h-2), T5 by endpoints 9 and 8.

At T5, H5=9R+V with units 1 and tens 3. Thus V-9 borrows exactly once. For a single-digit K, T=(R-1)(KR+V+1)=KR^2+(V-K)R+(R-1-V), with true width 2k+1. In this case
rev_k(V-9)=rev_k(V)-9*10^(k-1)+99*10^(k-2).
The borrow-free reversal would be a multiple of R-1; the actual correction is 10*99*10^(k-2)=99*10^(k-1). Consequently
T6 mod (R-1)=9R/10+9, strictly between 0 and R-1.
Thus this all-width five-clock safe stock does NOT regenerate the new modulus. A later nonliteral recovery has not been established.

## D. General high-mass divisor-jump budget, and a ten-block doubling

Full padded width L=rb, even r not necessary for the budget. Suppose j+j*=9h, N and its genuine reversal divisible by Q-1, and kappa divides r. Let D=(Q^r-1)-N. If T1 is divisible by Q^kappa-1, so is D+rev_L(D). Its folded base-Q coefficients over kappa residues are nonnegative and sum (2r-9h)(Q-1). For a positive value divisible by Q^kappa-1, cyclic base-Q carries f_i can be constructed by adding the quotient of the coefficient polynomial by Q^kappa-1 at its units position and normalizing; f_i satisfy t_i=Q f_i-f_(i-1). If any f_i=0, nonnegativity forces f_(i-1)=0 and all f vanish. Thus all f_i>=1. Summing yields sum f_i=2r-9h and hence kappa<=2r-9h. D+rev_L(D)>0 unless N all nines (already palindrome). This budget is exact for aligned divisor jumps; it is not a claim about arbitrary exponents, lost factors, or sources with leading padding.

For r even, j+j* odd, and 2r-j-j*<9, even jumps are impossible: Q+1 divides Q^kappa-1 if kappa even; the alternating polynomial value is E=sum (-1)^i(a_i-rev_b(a_i)). Every summand divisible by 9, and |E| <= (2r-j-j*)(Q-1) < 9(Q+1). Since gcd(9,Q+1)=1, divisibility forces E=0. But E mod 2=(j-j*)(Q-1) mod 2=1. For six blocks, j+j*=9 and kappa|6, only the nontrivial jump kappa=3 remains. For ten blocks, j+j*=18 and kappa|10, only kappa=2 can remain.

Ten-block constructive example: any b>=1, A=(Q-1)/9, take N=A*sum_i (9-d_i)Q^i with deficits (d_0..d_9)=(0,1,0,2,0,1,0,2,0,3). The deficit masses are 1,1, so N masses 9,9. D+rev(D) has symmetric raw block digits d_i+d_(9-i)<=9; both even and odd residue sums are 9, making D+rev(D) divisible by Q^2-1. C=(Q^10-1)-D-rev(D) is a true-width palindrome with ends 6 and is also divisible by Q^2-1. T1=Q^10+C-1, T2=11C. N begins 6 ends 9, T1 begins 1 ends 5, T2 begins 7 ends 6 (C begins 68 for b=1, 66 for b>=2). All are nonpal, and the rank doubles on actual T1 and remains on T2. No renewal of this ten-block family is established.

## E. Width clock obstruction to fixed-time repeated multiplication

In the six-block j+j*=9 sector (using padded block reversals), j,j* must be 4,5 in either order. The exact column totals of the source are 35 and 46 alternating: normalize the base-10 digit aggregates t_i=10c_i-c_(i-1) cyclically with carries in 0..5 (start carry j), and reflected aggregates with e_i=d_(b-1-i). Equality 10(c_i-e_i)=c_(i-1)-e_(i+1) forces c_i=e_i and period 2, since the RHS has magnitude <=5. This also forces b even. The complementary totals are 19,8; a padded leading zero consumes deficit 9, impossible at an 8-total column. Hence true width is at least 6b-1, and full width is 6b. Ordinary step adds at most one decimal digit. Between two such high-mass sources of rank b and kappa*b there must therefore be at least 6(kappa-1)b-1 physical clocks (even if intervening factors are lost). For indefinitely repeated multiplicative resets b_t>=2^t*b_0 the elapsed physical time is at least 6b_t-1-L_0. A fixed-time macro cannot implement this particular six-block recurrence; an autonomous width-scale clock is required. This is not an obstruction to every variable-lane, overlapping, additive-rank, or factor-loss construction.

## F. Reproduction (Python/SymPy; not Lean evidence)

```python
import random
import sympy as s
S=s.symbols('S'); R=S**2
def val(w):
    v=0
    for digit,a,c in w:
        P=S**a*s.Rational(10)**c
        v=v*P+digit*(P-1)/9
    return s.expand(v)
def lit(st): return [(int(d),0,1) for d in st]
def run(d,a,c=0): return [(d,a,c)]
Y=val(run(1,1)+run(8,1))
H={
 2:lit('1')+run(2,1,-2)+lit('30')+run(7,1,-1)+lit('8'),
 3:lit('2')+run(4,1,-2)+lit('604')+run(5,1,-2)+lit('7'),
 4:lit('4')+run(8,1,-3)+lit('9198')+run(1,1,-2)+lit('5'),
 5:lit('9')+run(7,1,-2)+lit('3061')+run(2,1,-4)+lit('31')}
T={
 2:lit('1')+run(2,1,-2)+lit('30')+run(7,2,-2)+lit('69')+run(2,1,-1)+lit('1'),
 3:lit('2')+run(4,1,-2)+lit('604')+run(5,2,-3)+lit('395')+run(4,1,-2)+lit('2'),
 4:lit('4')+run(8,1,-3)+lit('9198')+run(1,2,-4)+lit('0801')+run(8,1,-2)+lit('4'),
 5:lit('9')+run(7,1,-2)+lit('3061')+run(2,2,-4)+lit('6938')+run(7,1,-4)+lit('68')}
assert s.expand(val(H[2])-11*Y-10)==0
for t in range(2,5):
    assert s.expand(val(H[t])+10*R-val(H[t][::-1])-val(H[t+1]))==0
    assert s.expand(val(T[t])+val(T[t][::-1])-val(T[t+1]))==0
for t in range(2,6):
    assert s.expand(val(T[t])-(R-1)*(val(H[t])+1))==0

def rev(n): return int(str(n)[::-1])
def seed(b,x):
    R=10**(3*b); L=6*b; y=R-1-x
    q=list(map(int,f'{x:0{3*b}d}{y:0{3*b}d}'[::-1]))
    d=[0]*L
    for t in range(0,b,2):
        need=19
        for p in range(t,L,b):
            a=min(need,q[p]); need-=a
            d[p]=a; d[L-1-p]=q[p]-a
        assert need==0
    return 10**L-1-sum(a*10**p for p,a in enumerate(d))
random.seed(196)
for b in range(2,22,2):
    k=3*b; Q=10**b; R=10**k
    for _ in range(50):
        z='1'+''.join(str(random.randrange(10)) for _ in range(k//2-1))
        y=int(z+''.join(str(9-int(c)) for c in z[::-1]))
        x=R-1-y; n=seed(b,x); t=n+rev(n); u=t+rev(t); v=u+rev(u)
        assert len(str(n))==6*b
        assert all(a!=rev(a) for a in (n,t,u,v))
        assert t==R**2+y*R+x-1 and u==11*(R-1)*(y+1) and v%(R-1)==0
        assert sum(n//Q**i%Q for i in range(6))==5*(Q-1)
        assert sum(rev(n)//Q**i%Q for i in range(6))==4*(Q-1)
    if b>=4:
        y=int('1'*(k//2)+'8'*(k//2)); n=seed(b,R-1-y)
        for t in range(1,7):
            n+=rev(n)
            if t<=5: assert n!=rev(n) and n%(R-1)==0
            else: assert n%(R-1)==9*R//10+9
print('symbolic identities and literal regressions pass')
```

Next genuine obligation: build a variable-clock return from the rank-tripled payload class to a new six-or-more-block high-mass source, with all intermediate safety. The proven stock is finite and cannot alone cover the width gap. No Lean executable was available in this research environment; no kernel check, native replay, custom axioms, or all-time result is claimed. The current repository README likewise reports P196 unresolved.
