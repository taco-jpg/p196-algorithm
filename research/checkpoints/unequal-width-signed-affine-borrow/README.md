# Signed affine unequal-width coupling: mandatory borrow renewal

**Status:** analytic obstruction and exact reduction, not a decimal Lychrel witness. No Lean kernel check is claimed. This is the pivot beyond [direct prefix/suffix embedding](../unequal-width-direct-embedding/README.md). It allows a bounded signed difference from a decimal power multiplier, without assuming the shorter word is an exact prefix.

## Statement

Let $x_t,y_t$ be two positive finite-root orbits of the original $T(n)=n+R(n)$. Suppose on a tail that for a fixed $d\ge1$, $B=10^d$,

$$y_t=Bx_t+r_t,\qquad -(B-1)\le r_t\le B-1,$$

and their true widths are $L_t$ and $L_t+d$. Write $e_t=0$ if $r_t\ge0$, and $e_t=-1$ otherwise; write $b_t=r_t-Be_t$, so $y_t=B(x_t+e_t)+b_t$, $0\le b_t<B$.

The following are necessary for an indefinitely maintained relation:

1. At every negative-offset clock, the trailing-zero count $h_t=v_{10}(x_t)$ is less than d.
2. At all sufficiently late clocks, $10^{L_t-d}\mid(y_t-x_t)$. The actual shorter word has a d-periodic interior with a low block defect $e_t\in\{0,-1\}$ and a high **reversed-block** defect $g_t\in[-2,1]$.
3. Infinitely many clocks must have both $e_t=-1$ and $h_t\ge1$. In particular d=1 is completely excluded. A bounded signed perturbation that only changes one units digit, without genuine borrow propagation, cannot renew.

These conclusions do not assume palindrome avoidance, a particular center parity, a calendar of G/F events, or a finite simulation bound.

## 1. Exact borrow arithmetic and height

Let $D=y-x$, $L$ the true width of x, $q=R_d(b)$, where padded reversal is used only for the indicated finite block. For $e=0$,

$$R(y)-R(x)=10^Lq.$$

For $e=-1$, x-1 has the same true width L (otherwise y cannot have width L+d). If $h=v_{10}(x)$, subtracting one replaces the h low zeros by nines and reduces the next digit. Hence, exactly,

$$R(y)-R(x)=10^{L-h-1}\bigl(10^{h+1}(q+1)-11\bigr).$$

This includes h=0, for which the difference is $10^Lq-10^{L-1}$. Since the actual next signed offset is r',

$$(B-1)R(x)=R(y)-R(x)+r-r'.$$

At a negative-offset clock b is nonzero, so $q\ge1$. Put $M=10^{L-h-1}\ge1$. Since $R(x)<10M$ and $|r-r'|\le2(B-1)$, if $h\ge d$ then

$$10(B-1)>10^{h+1}(q+1)-11-2(B-1)/M\ge18B-9,$$

a contradiction. Thus $h<d$. Each difference increment $D_{t+1}-D_t=R(y_t)-R(x_t)$ is divisible by $10^{L_t-d}$. On a tail with no negative-offset trailing-zero borrow, it is even divisible by $10^{L_t-1}$.

## 2. Arbitrarily many forced low digits of D are zero

This proves that the signed defect cannot hide a nonzero persistent low difference. For each fixed k, at sufficiently late clocks D is divisible by $10^{kd}$ (in fact by a slightly larger power in the negative case).

### Nonnegative offset

If q=0 then b=r=0 and the exact equation forces $R(x)=1$, so x is a power of ten and D is divisible by $10^{L-1}$. If q=B-1 then b=r=B-1 and $R(x)\ge10^L$, impossible. Otherwise $1\le q\le B-2$. For sufficiently large L the usual exact geometric-sum identity yields

$$R(x)=10^{L-kd}q(1+B+\cdots+B^{k-1})+
\frac{10^{L-kd}q+r-r'}{B-1}.$$

The last term is strictly between 0 and $10^{L-kd}$, for example whenever $10^{L-kd}\ge10B$, despite the signed error bound $2(B-1)$. Reversing the first kd padded digits shows

$$x\equiv b(1+B+\cdots+B^{k-1})\pmod{B^k}.$$

Thus $D=(B-1)x+r\equiv0\pmod{B^k}$.

### Negative offset, including genuine borrow

We have $0\le h<d$, and $M=10^{L-h-1}$. The exact equation is

$$(B-1)R(x)=M P+r-r',\qquad P=10^{h+1}(q+1)-11.$$

Split the padded d-digit q into its first h+1 digits A and remaining digits v:

$$q=A\,B/10^{h+1}+v,\qquad P=AB+10^{h+1}(v+1)-11.$$

Since $M\le R(x)<10M$, and d is fixed, sufficiently late negative-offset clocks have $1\le A\le9$. Indeed A=0 gives $P\le B-11<B-1$, and A>=10 gives $P>10(B-1)$ (A>=10 is possible only for h>=1). Both violate the width bounds as $M\to\infty$. Set

$$s=10^{h+1}(v+1)+A-11.$$

Then $P=A(B-1)+s$, and $1\le s\le B-2$. The only possible s=0 case is h=0, A=1, v=0; it has b=1, $r=-(B-1)$ and $R(x)\le M$. Equality is necessary, but $R(x)=10^{L-1}$ with x of true width L is impossible for L>1.

For fixed k and sufficiently large L, expand $s10^{L-h-1}/(B-1)$ as in the preceding case. The first h+1+kd padded digits of R(x) are exactly h zeros, A, and k copies of s. Writing $c=R_d(s)$, reverse these blocks:

$$x\equiv A10^h+10^{h+1}c(1+B+\cdots+B^{k-1})
\pmod{10^{h+1}B^k}.$$

Crucially the bounded signed error cancels, rather than merely converging to an unknown low constant. Since

$$s=10^{h+1}v+(10^{h+1}+A-11),$$

the last h+1-digit block of s reverses to $A10^h-1$. Also b has low h+1 digits $A10^h$, by the definition of A from q. Therefore

$$10^{h+1}c=B(A10^h-1)+b-A10^h,$$

and consequently

$$(B-1)A10^h-10^{h+1}c+r=0.$$

Using the geometric sum, $D=(B-1)x+r\equiv0\pmod{10^{h+1}B^k}$, as claimed. The argument includes h=d-1 (the remaining block v is empty).

### Pull the divisibility back to every late clock

Fix a late t. Choose k with $kd\ge L_t-d$ and a future u sufficiently late for the preceding conclusions (or the power-of-ten case). Then $10^{L_t-d}\mid D_u$. All increments from t to u are multiples of $10^{L_t-d}$ by Section 1 and nondecreasing true widths. Thus $10^{L_t-d}\mid D_t$. If the tail has no genuine negative borrow, choose $kd\ge L_t-1$ instead and use the stronger increment divisibility to get $10^{L_t-1}\mid D_t$.

## 3. Physical block defects and exact low carry equation

The shorter word and longer word now share their low L-d digits. For L sufficiently larger than d, b is exactly the low d-digit block of x. Since subtracting 1 at a negative offset has borrow height h<d, $x+e$ differs from x only inside its low d-digit block. The identity $y=B(x+e)+b$, combined with the common low L-d digits, gives all shorter interior digits from position d through L-d-1 by repeating the d-block $b+e$. The shorter high d-block is free.

Let a be the padded reversal of that high d-block, and A be the padded reversal of its d-periodic continuation from the interior. Define $g=A-a$. In particular x has low block b, periodic low block b+e; its reversal has low block a, periodic low block a+g. For $L\ge4d$ both operands' second and third base-B blocks are exactly periodic. The actual output x' has its second and third blocks equal to $b'+e'$ by the same relation. Let $c_1,c_2$ be the actual carries into the second and third base-B columns. Their raw sums are both $(b+e)+(a+g)$, so equality of their output digits forces $c_1=c_2$ (binary carries). The output first and second blocks are therefore respectively

$$b'=b+a-Bc_1,\qquad b'+e'=b+a+e+g+c_1-Bc_1.$$

In particular

$$e'=e+g+c_1,\qquad g=e'-e-c_1\in[-2,1].$$

This exact low carry equation applies even at actual growth and borrow clocks. It does not yet give an all-time renewal for genuine borrow.

## 4. Exclusion of a tail without genuine negative borrow

Suppose on a tail every negative-offset state has h=0. By the strengthened divisibility of Section 2, x and y share their low L-1 digits. Since subtracting 1 now changes only the units digit, the same comparison gives a d-periodic interior of x at *all* digit indices 1,...,L-2, not merely d,...,L-d-1. Its only possible defects relative to the periodic continuation $p_i$ are

$$x_0=p_0-e,\qquad x_{L-1}=p_{L-1}-g.$$

The g here equals the reversed-block defect of Section 3: only the leading digit of the high block differs from its periodic continuation, so reversal turns this difference into a units difference. In particular $g\in[-2,1]$, and $e+g=e'-c_1\in[-2,0]$.

Work units first, using actual decimal carries. Define the d-periodic interior raw sums $s_i=p_i+p_{L-1-i}$. Actual raw sums are $s_i$ at every interior position, and both end sums are $s_0-e-g$.

The output x' also has a d-periodic interior. Whenever both i and i+d belong to the old and new interiors, their equal raw sums and equal output digits imply equal incoming carries. For sufficiently large L, the actual carries at positions 1 through L-2 therefore agree with a d-periodic binary carry profile $\gamma_i$. The profile obeys the interior column maps, including across the period boundary, since actual $c_{d+1}=c_1$. Applying the last interior column map also gives actual incoming carry at L-1 equal to $\gamma_{L-1}$. At column d, the profile carry into the column is $\gamma_0$, and after it is $\gamma_1=c_1^{\rm decimal}$, the actual carry from the true low boundary. Comparing actual output position 0 with interior position d gives

$$e'=e+g+\gamma_0.$$

Here $\gamma_0$ is also the actual base-B carry from Section 3.

Write f for the actual high overflow bit. The actual old high-column output is $s_0-e-g+\gamma_{L-1}-10f$, whereas its periodic interior prediction is $s_0+\gamma_{L-1}-10\gamma_L$.

- If f=0, the position remains the high cap, so $g'=e+g-10\gamma_L$. Since both $e+g$ and $g'$ lie within [-2,1], necessarily $\gamma_L=0$, and $g'=e+g\le g$.
- If f=1, the old high position becomes interior. Its output must equal the periodic prediction, giving $e+g+10(1-\gamma_L)=0$. Thus $\gamma_L=1$, $e+g=0$, and $e'=\gamma_0=0$ (since e' is nonpositive). The next state's low equation forces $g'\le0$.

If any growth step produced $g'<0$, every subsequent nongrowth step would keep g negative or decrease it. Another growth step would be impossible because it requires $e+g=0$ with $e\le0$. This contradicts unbounded true widths of the positive x orbit. Thus every growth produces $e'=g'=0$. At least one growth occurs; thereafter every nongrowth preserves these zeros, and every growth also preserves them.

The shorter word is therefore fully d-periodic at every sufficiently late clock. Its padded reversal is also d-periodic. The exact low two-block congruence now gives, with $b=x\bmod B$ and $a=R(x)\bmod B\ge1$,

$$(B+1)(b+a-b')\equiv0\pmod{B^2}.$$

Since $\gcd(B+1,B^2)=1$, $b+a< B^2$, and $0\le b'<B$, we obtain $b'=b+a>b$. This is impossible forever. QED.

## Remaining construction target

The signed affine escape is not a witness: it would require infinitely many negative-offset borrow events with $1\le h<d$, accompanied by the exact $e'=e+g+c_1$ cap law, and must preserve the real high cap through every growth. For d=1 the height bound already excludes such events. For d>=2 this proof leaves a genuine changing high/low cap resource problem, not a finite-head scan. The next target is a real finite regenerative signed-borrow family whose all-time palindrome visitation count can be bounded; no such family is claimed here.

All identities above use the original ordinary decimal addition, canonical widths, and actual low incoming carry zero. No change to the original Lean definitions, and no new unverified declaration in the active Lean build. The paper proof still requires Lean 4.19 formalization and independent verification.
