# Unequal-width correlated orbits: direct embedding obstruction

**Status:** complete paper proof of a restricted all-time obstruction, not decimal Lychrel existence. No Lean kernel check is claimed. The ordinary map is exactly $T(n)=n+R(n)$, with canonical decimal reversal $R$ dropping leading zeros in the reversed result. Zero-padded strings below are used only for exact arithmetic identities, never as orbit states.

## Theorem (direct prefix/suffix, asynchronous widths)

Let $x_t=T^t(x_0)$, $y_t=T^t(y_0)$, with positive finite roots. Let $L_t$ be the true decimal width of $x_t$, and suppose $y_t$ has width $L_t+d_t$, $d_t\ge1$, on a tail of ordinary clocks. At every clock of that tail suppose the canonical decimal word for $x_t$ is either a prefix or a suffix of the canonical word for $y_t$ (the choice may change arbitrarily).

**Such a tail is impossible if eventually $d_t<L_t$.** In particular, no bounded positive width gap works, even with asynchronous true growth, phase-dependent embedding side, arbitrary palindromic visits, arbitrary initial widths, and no assumptions on center parity or carries. The same obstruction excludes sublinear width gaps and any width ratio eventually bounded strictly below 2. If suffix embedding occurs infinitely often, the stronger condition of a single overlap suffices.

This supersedes the initial one-third-gap version by deriving exact synchronization of the overflow bits on overlapping two-sided words and a usable suffix at a prefix stutter.

## 1. Exact identities

Write $R_L(z)$ for reversal of the L-position zero-padded decimal word for $0\le z<10^L$. If z has true width L, this equals $R(z)$. For a d-digit padded block b, write $B=10^d$ and $q=R_d(b)$. Reversal of the full word $y=Bx+b$, where $0\le b<B$, is exactly

$$R(y)=10^Lq+R(x).$$

Thus, with $D_t=y_t-x_t$, a direct prefix relation (P) at t implies $D_{t+1}-D_t=10^{L_t}q_t$. A direct suffix relation (S) is equivalent to $10^{L_t}\mid D_t$; P is equivalent to $10^{L_t}\mid (R(y_t)-R(x_t))$. The latter equivalence follows by reversing the padded length-L suffix of the reversed longer word, including zeros.

Widths never decrease and grow by at most one on each step: $0<x<T(x)<2\cdot10^L$ for positive x of width L. In particular $L_t\to\infty$, since $x_t\ge x_0+t$. An overflow's new leading digit is exactly 1.

## 2. A prefix stutter forces complete low blocks

Suppose P at t and t+1, with $d_t=d_{t+1}=d\ge1$, and suffix blocks b,b'. Subtract the exact two addition equations, retaining the true old width L:

$$(B-1)R(x)=10^Lq+b-b',\qquad q=R_d(b).$$

Here $1\le q\le B-2$: q=0 would give b=0 and $R(x)\le0$; q=B-1 would give b=B-1 and $R(x)\ge10^L$. Both contradict positivity/canonical width.

For any integer $k\ge1$ with $kd\le L$, set $Q_k=q(1+B+\cdots+B^{k-1})$ and $M=10^{L-kd}$. Exactly,

$$R(x)=MQ_k+\frac{Mq+b-b'}{B-1}.$$

The second term lies strictly between 0 and M if

$$M\min(q,B-1-q)>B-1.$$

Consequently the first kd digits of the padded reversal of x are k copies of q. Reversing those blocks gives

$$x\bmod B^k=b(1+B+\cdots+B^{k-1}),\qquad B^k\mid D_t.$$

Two important exact cases of the inequality are:

- **Ordinary long stutter:** $L\ge(k+1)d$, so $M\ge B$ and the minimum is at least 1.
- **Good stutter:** k=1, $L\ge d+1$, and the units digit of y (equivalently the first digit of padded q) lies in 1,...,8. Then $\min(q,B-1-q)\ge B/10$ and $M\ge10$.

These are exact integer identities, not approximate repeating-decimal assumptions.

## 3. Asynchronous prefix growth supplies good stutters

Let the gap increment be $d_{t+1}-d_t\in\{-1,0,1\}$. On a P-only tail an increase means only y grows; a decrease means only x grows. When exactly one grows, the non-growing output has leading digit 1, since the two outputs share their leading digit and the growing output leads with 1.

In any non-growing step with leading output digit 1, the leading input digit must be 1, the units input digit 0, and the incoming carry into the leading column 0: their sum is 1. The output units digit is then exactly 1, since the low incoming carry is 0. (A one-digit positive input cannot have non-growing output 1, so this case creates no exception.) The following step cannot grow, and its leading digit is at least 2 because the leading raw sum is now 2. The other orbit cannot grow on that following step either, since its output would then lead with 1, violating P.

Thus **every asynchronous transition is followed immediately by a stutter**.

If only x grew on the asynchronous transition, the resulting y begins and ends in 1, and the stutter is good. If only y grew, the resulting x begins and ends in 1, and y begins in 1 and ends in u. Necessarily $u\ne9$: otherwise y would grow on the next step, contradicting the stutter just proved. If $1\le u\le8$, the immediate stutter is good. If u=0, the immediate stutter produces a y whose units digit is 1 and whose leading digit is 1 or 2; meanwhile x has units 2 and leading digit at least 2. By P the two leading digits agree and therefore are 2. The following step cannot grow in either orbit (leading raw sum plus carry at most 5), so this second stutter is good.

Hence infinitely many asynchronous transitions imply infinitely many good stutters. If there are only finitely many asynchronous transitions, d is eventually fixed, and all later transitions are ordinary stutters. This uses the real low and high carry bounds, not a fixed-head graph.

## 4. Reduction to two-sided embedding

First suppose S occurs infinitely often. If S holds at t+1, then $10^{L_t}\mid D_{t+1}$. At t at least one of P or S holds. Since $D_{t+1}=D_t+(R(y_t)-R(x_t))$, either premise gives the other. So both P and S hold at t. Propagating backward from arbitrarily late S clocks gives two-sided embedding at every clock of the tail.

Otherwise discard the finite S events, leaving a P-only tail. Fix any clock t in that tail. The objective is a future stutter u with $10^{L_t}\mid D_u$.

- If there are finitely many asynchronous transitions, d is eventually fixed. Choose $k=\lceil L_t/d\rceil$ and a sufficiently late ordinary stutter with $L_u\ge(k+1)d$; this is possible because true widths are unbounded.
- Otherwise choose a sufficiently late good stutter u with $L_u\ge3L_t$ and $L_u\ge d_u+1$. If $d_u\ge L_t$, the good-stutter case of Section 2 with k=1 gives $10^{L_t}\mid D_u$. If $d_u<L_t$, take $k=\lceil L_t/d_u\rceil$. Then $(k+1)d_u\le L_t+2d_u\le3L_t\le L_u$, so the ordinary long-stutter case gives the same divisibility.

Section 1 shows that every increment from t to u is divisible by $10^{L_t}$. Hence $10^{L_t}\mid D_t$, which is S at t. Since t was arbitrary, both sides hold throughout this tail as well.

This is an ordinary divisibility argument at finite clocks. No infinite digit word is taken as a positive seed.

## 5. Overlapping two-sided embeddings synchronize genuine growth

At a two-sided clock the longer word has period d: for positions i=0,...,L-1 (from either end), entries i and i+d agree, because its length-L prefix and suffix coincide. The shorter word and its padded reversal also have period d. In fact the first L raw column sums of the longer word, read units first, are exactly the raw column sums of the shorter word: its low L digits are the shorter word and its high L digits are also the shorter word, so reversing its high L digits gives the shorter reversed low digits.

Write the longer word's raw sums $s_i\in[0,18]$; they have period d through its full length L+d, since both the word and its padded reversal have that period. The genuine carry map at column i on bits is

$$f_i(c)=\lfloor(s_i+c)/10\rfloor.$$

It is constant 0, identity, or constant 1. The composition across a complete period is again one of these three maps and is idempotent. Starting with the genuine low incoming carry 0, the carry after the first block is a fixed point of the block map. Consequently, within the full longer addition, $c_{i+d}=c_i$ for all $d\le i\le L$: first at i=d by idempotence, then by applying the same periodic column maps inductively. If $L\ge d$, in particular $c_{L+d}=c_L$.

The shorter addition has the same carry history as the first L columns of the longer addition, because both start at carry 0 and the raw columns match exactly. Its overflow bit is $c_L$, and the longer overflow bit is $c_{L+d}$. Therefore **the actual growth bits are equal whenever a two-sided embedding overlaps ($L\ge d$)**. This includes equality at the overlap boundary, even/odd centers, possible trailing zeros, and both overflow and non-overflow.

If two-sided embedding continues at all subsequent clocks, then a single clock with $L\ge d$ makes the positive gap d fixed forever: the next gap is unchanged and L cannot decrease. In particular the eventual condition $d<L$ from the theorem guarantees this.

## 6. Fixed-gap monotone stock

Now d is fixed and positive on a two-sided tail. Once $L\ge2d$, write $B=10^d$, $b_t=x_t\bmod B$, and $a_t=R_d(c_t)$ where $c_t$ is the first d digits of $x_t$ in their natural order. The word and its padded reversal have period d, so

$$x_t\bmod B^2=(B+1)b_t,\qquad R(x_t)\bmod B^2=(B+1)a_t,$$

$$x_{t+1}\bmod B^2=(B+1)b_{t+1}.$$

The canonical first d digits are not all zero, so $a_t\ge1$. Actual addition gives

$$(B+1)(a_t+b_t-b_{t+1})\equiv0\pmod{B^2}.$$

As $\gcd(B+1,B^2)=1$ and both $a_t+b_t$ and $b_{t+1}$ lie in $[0,B^2)$, we get the exact unwrapped equality $b_{t+1}=b_t+a_t>b_t$. The bounded integer stock cannot increase forever. QED.

## 7. Reflected-embedding pivots

### 7.1 Same-orientation two-sided reflection

At any clock allow z to be either x or its length-L reflected word (possibly padded when used as a suffix), and require z to be both the prefix and suffix of y. If this holds at every clock on a tail, allowing the orientation to change, Sections 5-6 still give an obstruction from a single overlap $L\ge d$.

Indeed y is d-periodic, as is z, hence x and its padded reversal are d-periodic. The longer raw sums on its first L columns are z plus its reflection, which is precisely x plus its reflection columnwise, in either orientation. Thus the actual growth bits synchronize. The same monotone stock of x then proves the contradiction; it does not need an orientation convention.

If the two embeddings instead use opposite orientations, and $L\ge d$, the longer word is itself a palindrome: reflection interchanges its specified prefix and suffix, which together cover the entire word. This is not an exclusion of all-time mixed-orientation switching; a finite palindrome budget or other construction remains necessary.

### 7.2 Exact one-digit gap obstruction in any of the four orientations

Every positive actual orbit eventually becomes a multiple of 11: true widths are unbounded and rise by at most one, so some width is even; an even-width word plus its reversal is 0 modulo 11. Reversal preserves divisibility by 11 at every width, so all later states remain multiples of 11.

At any such gap-1 clock, write z for x or its padded reflected word. A suffix embedding $y=c10^L+z$ with $1\le c\le9$ would force $11\mid c$, impossible. A prefix embedding $y=10z+b$ with $0\le b\le9$ forces b=0. In the reflected prefix case z must have canonical width L, hence x has nonzero units. In either prefix orientation $R(y)=w$ has nonzero units: w=R(x) for z=x, or w=x for z=R(x). Consequently the true next value $y'=10z+w$ has nonzero units. If the next gap is also 1, neither suffix orientation can hold by divisibility by 11, and either prefix orientation would again force y' to end in zero. Contradiction.

In fact a zero-suffix prefix embedding of either orientation at arbitrary positive gap cannot be followed by another zero-suffix prefix embedding at any positive gap: the same nonzero-units argument applies. This does not eliminate changing nonzero suffixes, reflected one-sided embeddings of larger gap, or signed affine differences.

## Research consequence and remaining target

No actual co-Buchi witness was produced. This is an unconditional obstruction to the specified direct-embedding family, even without requiring palindrome avoidance. A viable direct two-orbit construction must have $d\ge L$ at arbitrarily late clocks; if suffix embedding recurs infinitely, even one overlap is impossible. A viable reflected construction must leave the same-orientation two-sided overlapping family. Nonzero defects, one-sided reflected embeddings of larger gap, and signed affine differences remain available. Mere disjoint palindrome times are not enough: a finite combined visitation budget or another finite-tail argument remains necessary.

Next target: derive a genuinely renewing signed affine/defect coupling that avoids the exact high-order difference divisibility used here, with an actual regenerative finite seed. No definitions in the original Lean foundations are modified. Proof status: paper argument; Lean 4.19 formalization and independent kernel verification remain outstanding. No unverified theorem has been inserted into the active build.
