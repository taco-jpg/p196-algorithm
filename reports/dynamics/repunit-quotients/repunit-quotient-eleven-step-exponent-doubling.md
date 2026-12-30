# Doubling the X07 exponent in eleven decimal additions

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperX07NextExit](../../../lean/registry.d/PaperX07NextExit.json), [PaperX07PalindromicSources](../../../lean/registry.d/PaperX07PalindromicSources.json), [PaperX07Predecessors](../../../lean/registry.d/PaperX07Predecessors.json), [PaperX07Renewal](../../../lean/registry.d/PaperX07Renewal.json), [PaperX07Rigidity](../../../lean/registry.d/PaperX07Rigidity.json), [PaperX07SecondDivisors](../../../lean/registry.d/PaperX07SecondDivisors.json). See the [statement-level coverage evidence](../../verification/recent-statement-audit.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

## 1. What can repeat?

**PAPER PROOF.** Let $S(n)=n+\operatorname{rev}(n)$ use ordinary decimal reversal. Put $M_h=10^h-1$ and $H=10^h$. A guarded state at exponent $h\ge1$ has the form

$$
N=M_hq,\qquad 0<q<H,\qquad q\equiv2\pmod 9.
$$

Count a return from the last guarded input before an exit, including the exit addition. Require every term through the endpoint to avoid palindromes. The endpoint must be guarded at some $k>h$.

**Doubling.** For every even $h\ge42$ there is an explicit last guarded input satisfying

$$
S^{11}(M_hq)=17039\,M_{2h}.
$$

The construction also works at smaller widths, starting with $h=14$. For example, $q=90799309992953$ gives

$$
9079930999295209200690007047
\ \xrightarrow{\ 11\ }\ 170389999999999999999999999982961.
$$

**Rigidity.** Every three-addition return, regardless of its source, has $k=h+1$ and quotient $11H/10$. The [earlier first-exit theorem](repunit-quotient-three-step-return.md) proves that three additions are minimal and supplies examples at every $h\ge3$.

**Consequence for iteration.** After either return, follow the guarded steps at its new exponent to the very next exit. Neither a three-addition return nor the doubling construction of Section 2 can start there. Other routes remain open, including other eleven-addition families. This gives no infinite decimal orbit.

### Guarded steps

Let $m$ be the ordinary digit length of $q$, let $A=10^m-q$, and let $R_m$ reverse exactly $m$ digits, including leading zeroes. Read from the left, $N$ consists of the digitwise nine-complement of the padded block $A$, then $h-m$ nines, then $A$. The first block represents $q-1$ with $m$ digits since $q$ cannot be a power of ten. A palindrome would force $A\equiv-A\pmod9$, whereas $A\equiv8$. Reversing the blocks proves the [X07 identity](scalar-repunit-quotient-renewal.md)

$$
S(N)=M_hF(q),\qquad F(q)=q+1+R_m(A)=10^m+1+R_m(A)-A.
$$

Thus $q<F(q)<2\cdot10^m$ and $F(q)\equiv2\pmod9$. A step is guarded when $F(q)<H$. An **exit** requires $F(q)\ge H$, hence $m=h$. At an exit $\delta=R_h(A)-A$ is a nonnegative multiple of nine. The case $\delta=0$ gives the palindrome $M_{2h}$, so a return requires $\delta>0$.

## 2. Constructing the input

Use digits in order from least to most significant, starting at index zero. For any positive integer $N$ of length $n$ with digits $d_i$, put

$$
P_i=d_i+d_{n-1-i},\qquad S(N)=\sum_{i=0}^{n-1} P_i10^i .
$$

The symmetric coefficient word $P$ determines the entire next integer. A single odd entry proves that the current integer is nonpalindromic. When $m=h$, the first half of $P$ is $9+r_i$ with $r_i=A_i-A_{h-1-i}$. In particular $r$ is the negative of its reversal.

### A family of signed differences

Juxtaposition below denotes concatenation, a superscript on a word denotes repetition, and a tilde reverses a word. Define

$$
D=(7,-5,-2),\qquad E=(0,-6,-9,9,6,0),\qquad B(a)=(7)\,E^{a+1}\,(-7).
$$

Take any nonempty palindromic list $(a_1,\ldots,a_b)$ of nonnegative integers. Set

$$
r=D\,B(a_1)\cdots B(a_b)\,(-\widetilde D),\qquad
h=6+8b+6\sum_{j=1}^b a_j .
$$

Each $B(a)$ equals the negative of its reversal. The list symmetry gives $r=-\widetilde r$. Start with $A_i=\max(r_i,0)$, which realizes every prescribed difference.

To obtain the correct residue, write $s=\sum A_i$. Add the same amount to both digits in a mirrored pair. Use the pairs at indices $1$ and $2$, whose capacities are $4$ and $7$, respectively. Split the least nonnegative residue of $5(8-s)$ modulo nine between the pairs, filling the first as far as possible. This is feasible since the total required is at most eight. The digit sum becomes $8$ modulo nine because $2\cdot5\equiv1\pmod9$.

The padded $A$ starts in zero and ends in seven. Thus $q=H-A$ has length $h$, satisfies the guard, and gives $\delta>0$. Any other realization of the same differences satisfying the guard has the same first sum.

### Widths covered

Take $u$ zeroes, then $v$, then $u$ zeroes as the list, with $u\in\{0,1,2\}$ and $v\ge0$. The resulting widths $14+16u+6v$ run through progressions starting at $14,30,46$, respectively. Their residues modulo six are $2,0,4$. The first covered even widths from $42$ onward are $42,44,46$, so every even $h\ge42$ is covered.

## 3. The carry calculation

Each symbol from 0 through 9, then A through I, represents one coefficient from 0 through 18. A dash is the empty word. In row $t$ form the left half

$$
L_t X_t^{a_1}Y_t X_t^{a_2} \cdots Y_t X_t^{a_b} R_t .
$$

Here $Y_t$ separates consecutive powers, so there is no separator for $b=1$. Append the middle symbol $m_t$ if present, then the reversed left half. In row zero this is exactly the word from Section 2. Indeed $9+E$ reads 930IF9. The cut splits it after 930I, so each extra copy inserts F9930I. The separator inserts F9, then 2G for the signed pair $(-7,7)$, then 930I.

    t   L         X       Y         R         m   g u v z
    0   G47G930I  F9930I  F92G930I  F92BE2    -   1 1 1 9
    1   7BBE6D39  F59D39  F5C96D39  F5C477    4   0 0 1 0
    2   F349E689  AC9689  AC49E689  AC49EE    8   1 0 1 0
    3   697E4BEI  042GEI  047E4BEI  047E4AD   -   0 1 0 0
    4   CIF8A3AH  185DAH  18F8A3AH  18F8A18   -   1 1 0 7
    5   3CFE9449  99D959  99EE9449  99EE929   G   0 0 1 0
    6   75C99999  9969C9  99999999  9999969   C   0 1 0 0
    7   EB499999  99E949  99999999  99999E9   4   1 0 1 0
    8   576E9999  9944EE  99999999  9999944E  -   0 1 0 0
    9   AED89999  999999  99999999  99999999  -   1 0 0 9
    10  169CHIII  IIIIII  IIIIIIII  IIIIIIII  I   0 1 1 0

**Base check.** Omit all $X,Y$ blocks. Normalize each row of length $n$ from $c_0=0$ by $10c_{i+1}+d_i=P_i+c_i$ with $0\le d_i<10$. The last columns are $g=c_n$, $u=c_8$, $v=c_{n-8}$ and $z=g\,d_{n-8}$. Append a leading one if $g=1$. Folding these digits into pair sums gives the next row for $t<10$. The last row yields the digits 17038, then 23 nines, then 82961.

**Insertion check.** Insert $B=X_t$ or $Y_t$ immediately after $L_t$ and its reversal at the mirrored cut. Normalize $B$ from carry $u$ to obtain digits $p$. Normalize its reversal from $v$ and reverse the resulting digits to obtain $q^*$. Both outgoing carries equal their incoming carries. When $g=1$, the last digit of $q^*$ equals $z$. The added block in the next left half therefore has entries

$$
p_j+q^*_{j-g},\qquad q^*_{-1}=z .
$$

The extra leading digit shifts the partner by one when $g=1$. The last digit of $q^*$ replaces the displaced partner exactly. Thus all old entries and both cut conditions persist. For $t<10$ the formula gives the corresponding block in row $t+1$. In row 10 both digit lists consist entirely of nines.

For instance, row zero on $X_0$ gives $p=(6,0,0,4,0,8)$ and $q^*=(5,9,9,3,1,9)$. Both outgoing carries are one. Prefixing nine and dropping the last nine in the second list makes the sums $(15,5,9,13,3,9)$, exactly F59D39 in row one.

These 11 base checks and 22 insertion checks prove the transitions for arbitrary concatenations by induction. Every $L_t$ contains an odd entry. All mirrored insertions in the last row extend the central run to $2h-5$ nines, giving $17039\,M_{2h}$. The final quotient is $2$ modulo nine, so the endpoint is guarded.

## 4. Classifying every three-addition return

Let $Y=S(N)$, $Z=S(Y)$ and $W=S(Z)$. Assume $\delta>0$ and $W=(HT-1)Q$, where $T=10^{k-h}\ge10$, $0<Q<HT$ and $Q\equiv2\pmod9$. Write $[x]_h$ for the padded width-$h$ decimal block. From the exit formula,

$$
Y=(H-1)(H+1+\delta)=1\,[\delta-1]_h\,[H-1-\delta]_h
$$

where the rightmost expression is concatenation. Put $U=10^z$ for the exact power of ten dividing $\delta$, $K=H/U$, and $d=R_h(\delta)$. The last $z$ digits of $A$ and $R_h(A)$ agree, hence their first $z$ digits agree too. At least two inner digits differ. Consequently $h\ge2z+2$, both $\delta,d$ are positive multiples of $U$ below $K$, and $d\ge K/10$.

Subtracting one from $\delta$ gives $R_h(\delta-1)=d+H-11K/10$. Reverse the displayed blocks of $Y$ and add. With $P=10d-\delta$ and $C=11K-P$ this gives

$$
Z=11H^2-(H-1)P-11K=H(11H-P)-C.
$$

Here $0<P<10K$ and both $P$ and $C$ have exactly $z$ trailing zeroes since $100U$ divides $K$. Write $C=\ell H+c$ with $0<c<H$. Then

$$
Z=aH^2+bH+H-c,\quad aH+b=11H-P-\ell-1,\quad 0\le b<H.
$$

Since $H^2<Y<Z<11H^2$, it follows that $1\le a\le10$. Let $t=10$ for $a<10$, $t=100$ for $a=10$, and $\bar a=\operatorname{rev}(a)$. Reversing the blocks of $Z$ gives $W=HJ-G$, where

$$
J=(a+t)H+b+1-t-tR_h(c-1),\qquad G=c-\bar a-tR_h(b).
$$

Comparing with $(HT-1)Q$ gives an integer $r$ with $Q=G+rH$ and $TQ=J+r$. Since $9\mid Z$, $G\equiv1\pmod9$. For $s=b\bmod10$ this gives

$$
r\equiv1\pmod9,\qquad r\equiv-1-s\pmod{10}.
$$

**One-digit head.** If $t=10$, then $W<20H^2$, $Q<3H$ and $-1<r<13$. Only $r=1$ or $r=10$ is possible. The first requires $s=8$, hence $10R_h(b)\ge8H$ and $r>7$, a contradiction. This forces $r=10$ and $s=9$.

**Two-digit head.** If $t=100$, then $Q<10H$ by the guard for $T=10$ and by $W<111H^2$ for $T\ge100$. Since $sH/10\le R_h(b)<(s+1)H/10$ and $\bar a=1$, the bounds give $10s-1<r<10s+20$. The two congruences select exactly $r=19+9s$.

## 5. Removing both trailing-zero ambiguities

**Case $U>1$.** Here $\ell=0$ or $1$, with $1$ possible only at $U=10$. Since $P\le10K-U\le H-U$, we have $a=10$, $b=H-P-\ell-1$, $s=9-\ell$ and $r=100-9\ell$. Use $R_h(b)=H-1-R_h(P)-\ell H/10$ in Section 4 to obtain

$$
\begin{aligned}
Q&=11K-P+99+100R_h(P),\\
TQ&=11H-P+100-10\ell+100R_h(H-c).
\end{aligned}
$$

Thus $Q\ge11K+99+U$ since $R_h(P)\ge K/10$. Also $U\mid TQ$. Indeed $U\mid10\ell$, and for $z>2$ the bound $c<11K<100K$ makes $H-c$ begin with at least $z-2$ nines. Hence $U$ divides $100(1+R_h(H-c))$ in all cases. As $Q$ ends in nine, $T\ge U$.

Now $H-c\equiv P\pmod K$, so their reversals differ by at most $U-1$. Subtracting the displayed equations yields

$$
(U-1)(11K+99+U)\le(T-1)Q\le11(H-K)+1+100(U-1).
$$

The lower bound exceeds the upper by $(U-1)^2-1>0$. This rules out $U>1$.

**Case $U=1$.** Let $f=\delta\bmod10\in\{1,\ldots,9\}$. The leading digit of $d$ is $f$, so $10-f<C/H<12-f$. Thus $\ell\in\{10-f,11-f\}$, $c\equiv f\pmod{10}$ and $aH+b=\ell H+c-\ell-1$.

If $a=10$, then $\ell=10$, $f=1$, $s=0$ and $r=19$. But $Z$ begins in 10 and ends in nine, so $W\ge100H^2$. This forces $T\ge100$ and $Q<2H$. Since $R_h(b)<H/10$, we get $r<12$, impossible. Hence $a<10$, $r=10$, $s=9$. This implies $f\equiv\ell\pmod{10}$, forcing $f=\ell=5$. Since $C\equiv2\pmod9$ excludes $c=5$, we have $c>5$, $a=5$ and $b=c-6$.

Write $c-5=Vx$ with $V=10^v$, $v\ge1$, $10\nmid x$, and put $x'=R_{h-v}(x)$. Using $R_h(b)=H-H/V+x'-H/(10V)$ and $R_h(c-1)=4H/10+x'$ gives

$$
Q=11H/V+Vx-10x',\qquad (T-1)Q=11(H-H/V).
$$

Write $\delta=10y+5$. Then $Vx=H-10(R_{h-1}(y)-y)$. For $V\ge100$ the difference in parentheses is divisible by ten, so the outer digits of padded $y$ agree. Its magnitude is below $H/100$, giving $Vx>0.9H$. Thus $0.9H<Q<1.11H$, impossible for either $T=10$ or $T\ge100$ by the second equation.

Therefore $V=10$. Now $Q>H/10$ forces $T=10$, giving $Q=11H/10$ and $x'=x$. In particular $x=H/10+y-R_{h-1}(y)$ is a palindrome of length $h-1$.

## 6. Which inputs can follow a guarded run?

**After a three-addition return.** We have $h\ge3$. For $h=2$, the required final digit five forces $\delta=45$ and $C=605$, contradicting $\ell=5$. At the new exponent $h+1$ put $L=H/10$ and $p(t)=11t(L-1)+110$. The guarded recurrence gives

$$
11L\longrightarrow p(1)\longrightarrow p(2)\longrightarrow p(4)
\longrightarrow p(8)\longrightarrow p(16).
$$

Indeed $R_{h+1}(89L)=98$. For $t=1,2,4,8$, the digits of $100L-p(t)$ are two copies of $9-t$, then $h-3$ nines, then $t-1,t$. Reversal gives $11t(L-1)-1$. The first exit is $p(16)=176L-66$ with $\delta=76L-67$ ending in three. Section 5 requires a final five. The four guarded steps before this exit also exclude the doubling construction by the test below.

### A finite test of earlier guarded steps

For a quotient of length $m$ use the signed differences of $A=10^m-q$ as in Section 2. Suppose a guarded step changes the length to $m+g$, $g\in\{0,1\}$. Its new complement is

$$
A'=A-R_m(A)-1+9g\,10^m.
$$

The low $m$ digits come from subtraction with initial borrow one and final borrow $g$. For $g=1$ the extra leading digit is eight. To recover every possible four-pair prefix of a predecessor, begin with $(l,u,z)=(1,g,8)$ for the low incoming borrow, high outgoing borrow and delayed digit.

For each required difference $w$ in order, try $r\in[-9,9]$ and a high incoming borrow $j\in\{0,1\}$. Omit $r=-9$ at the first pair because $A<9\cdot10^{m-1}$. Put $a=r-l$ and $b=-r-j$. Retain exactly the choices with

$$
[b<0]=u,\qquad
w=(a\bmod10)-
\begin{cases}
b\bmod10 & g=0,\\
z & g=1 .
\end{cases}
$$

Here brackets indicate zero or one. The next state is $([a<0],j,b\bmod10)$. This follows column by column from the subtraction. Leaving both inner borrows unconstrained can only add possibilities. Use this test for predecessor lengths at least eight so the four pairs are disjoint.

**Doubling input.** The prefix $(7,-5,-2,7)$ has just one possible predecessor prefix, $(-1,-7,-6,9)$ at $g=0$. That prefix has no predecessor for either value of $g$. Thus two prior guarded steps already rule out the construction at any of its widths, including after a three-addition return.

### A bound on the preceding return

Suppose a return in $t$ additions from $h$ to $k$ gives a quotient of length $d$. Before the next exit at $k$, at most $c=1$ guarded step can intervene if it starts this doubling family. For a three-addition return at $k\ge21$, Section 7 gives $c=12$ since $k-13\ge8$.

The arrival has $k+d$ digits. Each addition gains at most one digit, so $k+d\le2h+t$ and $d\ge k-c$. Thus any preceding return must satisfy **$2(k-h)\le t+c$**.

## 7. Why doubling cannot restart either return

The doubled state has exponent $2h\ge28$ and a five-digit quotient. Its next exit needs a full-length quotient, so at least $2h-5\ge23$ guarded steps intervene. The last two exclude a doubling input by Section 6. To exclude a three-addition return, it suffices to examine the last thirteen.

### Necessary outer pairs for a three-addition return

At any candidate exit of width $m\ge8$, write $H=10^m$ in the formulas of Section 5. Since $\delta=R_m(A)-A>0$ ends in five, the units digit of $A$ exceeds its leading digit by five. Thus the first signed difference is five. Test the $19^3$ choices for the remaining three differences as follows.

1. For a prefix $r=(5,r_1,r_2,r_3)$, subtract for $\delta$ from the low end with coefficients $-r$ and initial borrow zero. At the high end use the reversed list $r$ in increasing place order. Try both inner borrows, requiring final borrow zero.
2. Drop the units digit of $\delta$ to get $y$. Take the three low and three high digits of $y$ from the preceding step, each in outside-to-inside order. Let $e$ be the low list minus the high list, entry by entry.
3. Compute the low three digits of $y-R_{m-1}(y)$ from $e$ with initial borrow zero. Compute the high three from the reversed list $-e$ with either inner borrow, requiring final borrow one since $0<x<H/10$. Require nonzero units and reversed equality of the two output triples, as $x=H/10+y-R_{m-1}(y)$ is palindromic.

The surviving prefixes are $(5,0,-5,0)$, $(5,0,0,-5)$ and $(5,0,0,0)$. Starting with their union, apply Section 6 for both growth choices and merge equal prefixes at each depth. The set sizes at depths zero through thirteen are

$$
3,\ 7,\ 12,\ 26,\ 8,\ 8,\ 12,\ 4,\ 6,\ 15,\ 8,\ 5,\ 4,\ 0.
$$

For a full-width exit at $2h$, those thirteen predecessor widths are at least $2h-13\ge15$, so all the pairs used are disjoint. The empty last set rules out a three-addition return. Together with Section 6 this proves the stated restriction on consecutive returns.

### Reproduction and scope

**COMPUTED.** Run the [Python checker](../../../calculation/new_structures/dynamics/repunit-quotients/exponent-doubling/renewal_identity.py) from the repository root.

    python3 calculation/new_structures/dynamics/repunit-quotients/exponent-doubling/renewal_identity.py

It checks the local carry table and both predecessor calculations without a state cap. A second implementation checks the backward transitions by forward subtraction on all $18\cdot19^3$ possible outer prefixes with either inner borrow. Separate tests cover all 127 block strings of length zero through six, all 480 even widths from 42 through 1000, and all 61,000 nonpalindromic exits from guarded inputs at widths one through six, including 120 three-addition returns. The next-exit formula is tested at every original width from 3 through 1000. No Lean verification is claimed.
