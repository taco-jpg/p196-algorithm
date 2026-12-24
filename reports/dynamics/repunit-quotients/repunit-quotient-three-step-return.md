# A sharp three-step return to the X07 guard

<!-- organization:coverage start -->
> **Correction notice:** Historical broad interval claim refuted; repaired current actual-exit claims have separate Lean mappings. Evidence: [Y13_CORRECTION](../../obstructions/synthesis-2026-10-31/repunit-factor-correction.md), [PaperProofRecentAudit](../../verification/paper-coverage/recent-statement-audit.md).
>
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperX07NextExit](../../../lean/registry.d/PaperX07NextExit.json), [PaperX07Predecessors](../../../lean/registry.d/PaperX07Predecessors.json), [PaperX07Rigidity](../../../lean/registry.d/PaperX07Rigidity.json), [PaperX07SecondDivisors](../../../lean/registry.d/PaperX07SecondDivisors.json), [PaperX07ShortReturns](../../../lean/registry.d/PaperX07ShortReturns.json). See the [statement-level coverage evidence](../../verification/paper-coverage/recent-statement-audit.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF · base 10 · all widths.** This repairs [#478](https://github.com/taco-jpg/p196-algorithm/issues/478).
The [2026-10-31 counterexample](../../obstructions/synthesis-2026-10-31/repunit-factor-correction.md) to the original interval argument remains valid.

Write $M_j=10^j-1$, $H=10^h$ for $h\ge 1$. Let $R_j$ reverse exactly $j$ digits, padding on the left with zeroes.
Use ordinary, unpadded reversal in $S(n)=n+\operatorname{rev}(n)$.

Start with an [X07](scalar-repunit-quotient-renewal.md) input $N=M_hq$ with $0<q<H$, $q\equiv2\pmod 9$.
Write $Y=S(N)=M_h F$. Call this step an **exit** if $F\ge H$. Only the last guarded input matters, regardless of how it was reached.

| Step | Complete list of cases with a divisor $M_k$ for some $k>h$ |
|---|---|
| Exit $Y$ | $Y=M_{2h}$, a palindrome. These are exactly the palindromic exits. |
| $Z=S(Y)$ after a nonpalindromic exit | Only $h=3$, $Y=1494504$, $Z=5549445=M_4\cdot555$, $k=4$. |

The exceptional quotient satisfies $555\equiv6\pmod9$. Thus a palindrome-free return to a **larger X07 exponent with quotient 2 modulo 9** requires at least three additions counting the exit. **Three suffice at every $h\ge3$** (Section 5). The explicit construction returns to the guard once. Its next exit falls outside the construction.

## 1. Why actual exits matter

For $k>h$ put $g=\gcd(h,k)$. The standard identity $\gcd(M_h,M_k)=M_g$ gives
$M_k\mid M_h f$ exactly when $D=M_k/M_g$ divides $f$.
Since $g\mid k-h$, the geometric sum $D$ exceeds $10^{k-g}\ge H$.
This rules out larger factors below the guard. For $H\le f<2H$ a hit forces $f=D$, but the product equals
$M_k(M_h/M_g)$. For example, $99\cdot111=999\cdot11=10989$. Even the residue restriction alone cannot fix this. At $h=10$, $k=11$, $f=11111111111\equiv2\pmod9$ gives a nonpalindromic product divisible by $M_{11}$.

Let $m$ denote the digit length of $q$. Use $[x]_m$ for the decimal block of width $m$ representing $x$.
With $a=10^m-q$, the digits of $N$ are $[M_m-a]_m$, then $h-m$ nines, then $[a]_m$.
The first block represents $q-1$ with no leading zero, since $q\equiv2\pmod9$ rules out powers of ten.
Reversing exchanges the two complementary blocks, replacing $a$ by $M_m-R_m(a)$.
The reversed integer therefore equals $M_h(1+R_m(a))$, giving the X07 formula
$F=q+1+R_m(10^m-q)\le 2\cdot10^m-1$.
An exit therefore requires $m=h$. Set

$$
A=H-q,\qquad \delta=R_h(A)-A,\qquad F=H+1+\delta.
$$

Since $9\mid\delta$, the exit condition reduces to $\delta\ge0$.
Equality gives $Y=M_{2h}$. Suppose $M_k$ divides $Y$ for $k=h+j>h$. Write $T=10^j$, $Y=(HT-1)P$.
Reducing modulo $H$ gives $P\equiv F\pmod H$. As $0<P<F<2H$, necessarily $P=F-H=1+\delta$.
Substitution gives

$$
(T-1)P=H-1.
$$

Hence $j\le h$. If $j=h$, then $P=1$. If $j<h$, reduction modulo $T$ gives $T\mid\delta$.
Thus the last $j$ digits of $A$ match those of $R_h(A)$. By reversal their first $j$ digits match too.
This forces $\delta<H/T$. Yet $P=(H-1)/(T-1)>H/T$, so integrality gives $\delta=P-1\ge H/T$.
This proves the first row's factor claim.

For $\delta>0$, expanding $Y=(H-1)(H+1+\delta)$ gives the following decimal concatenation.

$$
Y=1\;[\delta-1]_h\;[H-1-\delta]_h.
$$

A palindrome would end in 1, forcing $\delta=10v+8$.
Its digits would then read $1\;[v]_{h-1}\;7\;[M_{h-1}-v]_{h-1}\;1$.
Reversal of the two flanking blocks would give $v\equiv-v\pmod9$, contradicting $v\equiv1\pmod9$.
Here $h\ge2$ since a one-digit reversal difference vanishes.

## 2. The next addition, including trailing zeroes

Assume $\delta>0$. Let $z$ count its trailing zeroes, $U=10^z$, $d=R_h(\delta)$.
Matching the outer $z$ digits as above leaves at least two inner digits for a nonzero difference.
Thus $h\ge2z+2$. The last $z$ digits of $\delta$ vanish by definition. The first $z$ vanish because the matching leading digits give $\delta<H/U$.
Reversing preserves these two properties, so $0<d<H/U$ with $U\mid d$.
Subtracting 1 from $\delta$ changes its final $z$ zeroes to nines while decreasing the preceding digit by 1. Therefore

$$
R_h(\delta-1)=d+H-11H/(10U).
$$

Reversing the three blocks gives $\operatorname{rev}(Y)=10H(H-1-d)+10R_h(\delta-1)+1$.
Put $B=\delta-10d$, $C=11H/U+B$. Adding $Y$ gives

$$
Z=11H^2+(H-1)B-11H/U=H(11H+B)-C.
$$

Suppose $Z=(HT-1)Q$ for $T=10^{k-h}\ge10$. Then

$$
C-Q=rH,\qquad r=11H+B-TQ.
$$

Since $U$ divides $B$ as well as $H/U$, it divides $C$, hence $Z$.
As $HT-1$ is coprime to $U$, this forces $U\mid Q$, so $U\mid r$.
The bounds on $\delta,d$ imply $0<C<12H/U$. Also $Z<12H^2$ gives $0<Q<2H$.
If $U\ge10$, these bounds force $r=0$. Substituting $Q=C$ gives $(T-1)Q=11(H-H/U)$.
As $T-1$ is coprime to 10, $H/U\mid Q$, hence $H/U\mid B$.
This contradicts $B/U\equiv\delta/U\not\equiv0\pmod{10}$ since $10U\mid H/U$.

## 3. The only possible second-step multiplier

Now $U=1$, so $Z=(H-1)C$. Then $0<Q<C<11H$ because $d\ge H/10$.
Thus $1\le r\le10$. Substitution gives $(T-1)Q=r(H-1)$.
Modulo 10 this yields $r\equiv Q\equiv C\equiv\delta$. Since $10\nmid\delta$, $r\in\{1,\ldots,9\}$ gives the leading digit of $d$.
Use $Q=r(H-1)/(T-1)$ in $C=rH+Q$, then $rH/10\le d<(r+1)H/10$ in $C=11H+\delta-10d$. This gives two bounds.

$$
rH<C<\tfrac{10r}{9}H,\qquad (10-r)H<C<(12-r)H.
$$

The intervals are disjoint for $r\le4$ or $r\ge6$, leaving $r=5$.
The outer digits of $A$ differ since $\delta$ ends in 5. Since $R_h(A)>A$, the units digit exceeds the leading padded digit by 5.
Thus $\delta>0.4H$. With $d<0.6H$ this gives $Q=C-5H>0.4H$.
Since $Q=5(H-1)/(T-1)$, only $T=10$ remains. In particular

$$
Q=5M_h/9,\qquad C=5M_{h+1}/9.
$$

Each power of ten contributes 1 modulo 9, while $9\mid B$ by reversal. Thus $5(h+1)\equiv C\equiv2\pmod9$, so $h\equiv3\pmod9$.

## 4. Why the width must be three

Write $D_n(u)=R_n(u)-u$. For $n\ge2$, let $v$ be the inner block of $u$ after stripping its two outer digits. Then

$$
D_n(u)=e(10^{n-1}-1)+10D_{n-2}(v),
$$

where $e$ equals the last digit minus the first. Set $D_0(0)=0$.
For a positive difference ending in a nonzero digit $a$, the outer digits differ. Hence $e>0$, so $e=10-a$ by reduction modulo 10.
In particular $D_n(u)<(e+1)10^{n-1}$.

If $h>3$ then $h\ge12$. Put $n=h-1$, $\delta=10u+5$.
Substituting $d=5H/10+R_n(u)$ into the formula for $C$ gives

$$
D_n(u)=(4\cdot10^n+5)/9.
$$

This ends in 5. Removing the outer pair with $e=5$ gives $D_{n-2}(v)=-5M_{n-2}/9$.
Reverse $v$ to negate the difference. The resulting positive difference ends in 5 again.
Removing another pair with $e=5$ gives a difference of width $s=n-4$ equal to $(5\cdot10^s+4)/9$.
It ends in 6, forcing $e=4$, yet exceeds $5\cdot10^{s-1}$. This contradicts the bound above.

At $h=3$ the middle digit cancels, giving $\delta=5(100-1)=495$.
For example, $q=965$ gives $964035\to1494504\to5549445$.
All five inputs follow by writing $A$ with digits $(a,b,a+5)$, $0\le a\le4$.
The condition $2a+b+5\equiv8\pmod9$ yields $b=3,1,8,6,4$ respectively.
Thus $q\in\{965,884,713,632,551\}$.

## 5. Three additions suffice at every width $h\ge3$

Put $L=10^{h-1}$, so $H=10L$. Choose $[A]_h$ starting with 0, ending in 5, with a palindromic interior of digit sum 3 modulo 9.
For the interior, take zeroes except for a central 3 at odd width or a central 66 at even width.
Then $A\equiv8\pmod9$, so $q=H-A$ qualifies for X07. Since $[A]_h$ begins with 0 but $A>0$, the first digit of $N$ equals 9 while the last equals 5.
The interior cancels from the difference, giving

$$
\delta=5(L-1),\qquad d=6(L-1),\qquad
Y=(H-1)(15L-4),\qquad Z=(H-1)(55L+55).
$$

Here $U=1$. The following table expands the two products. Inside the digit column $b^{[j]}$ means $j$ copies of the digit $b$, including an empty run at $j=0$.

| Integer | Decimal digits from left to right |
|---|---|
| $Y$ | $14\,9^{[h-2]}\,45\,0^{[h-2]}\,4$ |
| $Z$ | $55\,0^{[h-3]}\,494\,9^{[h-3]}\,45$ |
| $\operatorname{rev}(Z)$ | $54\,9^{[h-3]}\,494\,0^{[h-3]}\,55$ |
| $S(Z)$ | $10\,9^{[h-1]}\,89\,0^{[h-1]}$ |

Adding the middle two rows gives $S(Z)=(100L-1)11L=M_{h+1}\cdot11L$.
All four orbit terms $N,Y,Z,S(Z)$ avoid palindromes (compare the first two digits of $Z$ with those of its reverse).
The new quotient satisfies $11L<100L$ with $11L\equiv2\pmod9$.
For $h=3$ this gives the explicit shortest return

$$
999\cdot965=964035\ \to\ 1494504\ \to\ 5549445\ \to\ 10998900=9999\cdot1100.
$$

**The next exit.** The output coincides with $N_{h-1}$ in [Report 202, Section 5](../../bands/complementary/arithmetic-conditions-paper.md).
At exponent $h+1$, set $p(t)=11t(L-1)+110$.
The scalar formula sends $11L$ to $p(1)$ since $R_{h+1}(89L)=98$.
For $t=1,2,4,8$ it sends $p(t)$ to $p(2t)$, using

$$
R_{h+1}(100L-p(t))=11t(L-1)-1.
$$

Indeed $100L-p(t)$ starts with two copies of $9-t$, followed by $h-3$ nines, then the digits $t-1,t$.
The quotients through $p(8)$ are guarded. The next exit gives $p(16)=176L-66$, so the new difference is $76L-67$, ending in 3.
The construction requires a difference ending in 5. A repeatable return remains open. In fact, the $h=3$ example reaches the palindrome $49985258994$ ten additions after $10998900$ (Report 202, equation 23).

## Reproduction

Run `python3 calculation/dynamics/repunit-renewal/first-exit-rigidity/first_exit_rigidity.py` from the repository root.
The controls exhaust all guarded inputs at $h=1,\ldots,6$, then check the constructive family at every $h=3,\ldots,100$.
The proof above applies to every width. No Lean verification or decimal Lychrel certificate is claimed.
