# Unequal-width correlated orbits: direct embedding obstruction

Status: complete paper proof of a restricted all-time obstruction, **not** decimal Lychrel existence. No Lean kernel check is claimed. The ordinary map is exactly (T(n)=n+R(n)), with canonical decimal reversal (R) dropping leading zeros in the reversed result. No digit is padded into the *orbit*; padded strings below are used only for exact arithmetic identities.

## Theorem (direct prefix/suffix, asynchronous widths)

Let (x_t=T^t(x_0)), (y_t=T^t(y_0)), with positive finite roots. Let (L_t) be the true decimal width of (x_t), and suppose (y_t) has width (L_t+d_t), (d_t\ge1), on a tail of ordinary clocks. On every clock of that tail, suppose the canonical decimal word for (x_t) is either a prefix or a suffix of the canonical word for (y_t) (the choice may change arbitrarily). Such a tail is impossible if eventually (3d_t\le L_t).

In particular, no bounded positive width gap works, even with asynchronous true growth, phase-dependent choice of embedding side, arbitrary palindromic visits, arbitrary initial widths, and no assumptions on center parity or carries. The same obstruction excludes sublinear width gaps. It does not exclude reflected orientations or a gap exceeding one third of the shorter width infinitely often.

## 1. Exact identities

Write (R_L(z)) for the value of reversal of the L-position zero-padded decimal word for (0\le z<10^L). If z has true width L, this equals R(z). For a d-digit padded block b, write (B=10^d) and (q=R_d(b)). Reversal of the full word (y=Bx+b), where (0\le b<B), is exactly

```
R(y) = 10^L q + R(x).
```

Thus, with (D_t=y_t-x_t), a direct prefix relation (P) at t implies (D_{t+1}-D_t=10^{L_t}q_t). A direct suffix relation (S) is equivalent to (10^{L_t}\mid D_t); the prefix relation is equivalent to (10^{L_t}\mid (R(y_t)-R(x_t))). The latter equivalence follows by reversing the padded length-L suffix of the reversed longer word, including zeros.

Widths never decrease and grow by at most one on each step: (0<x<T(x)<2\cdot10^L) for positive x of width L. In particular (L_t\to\infty), since (x_t\ge x_0+t). An overflow's new leading digit is exactly 1.

## 2. A prefix stutter forces arbitrarily many complete low blocks

Suppose P at t and t+1, with (d_t=d_{t+1}=d\ge1), and suffix blocks b,b'. Subtract the exact two addition equations, keeping the true old width L:

```
(B-1) R(x) = 10^L q + b - b',   q = R_d(b).
```

Here (1\le q\le B-2): q=0 would give b=0 and R(x)<=0; q=B-1 would give b=B-1 and R(x)>=10^L. Both contradict positivity/canonical width.

For any integer (k\ge1) with (L\ge(k+1)d), let (Q_k=q(1+B+...+B^{k-1})). Exactly,

```
R(x) = 10^(L-kd) Q_k + (10^(L-kd) q + b - b')/(B-1).
```

The second term is strictly between zero and (10^{L-kd}), because (10^{L-kd}\ge B), (1\le q\le B-2), and |b-b'|<=B-1. Consequently the first kd digits of the *padded* reversal of x are k copies of q. Reversing those blocks gives

```
x mod B^k = b(1+B+...+B^{k-1});
D_t = (B-1)x+b = 0 mod B^k.
```

This is exact integer arithmetic, not an approximate repeating-decimal ansatz.

## 3. Prefix-only tails must stutter infinitely often

Let the gap increment be (d_{t+1}-d_t\in\{-1,0,1\}). On a P-only tail, an increase means only y grows; a decrease means only x grows. When exactly one grows, the non-growing output has leading digit 1, since both outputs have the same leading digit and the growing output leads with 1.

For any non-growing step with leading output digit 1, the leading input digit must be 1, its units digit must be 0, and the incoming carry into the leading column must be 0: their sum is 1. The output units digit is then exactly 1 (the initial low carry is 0). The following step cannot grow because its leading raw sum plus carry is at most (1+1+1=3).

Therefore adjacent nonzero gap increments cannot have opposite signs. If stutters were finite, the increments would eventually all have the same nonzero sign. The positive sign would prevent x from growing forever; the negative sign would prevent y from growing forever (and eventually make the gap nonpositive). Both contradict unbounded true widths. Thus there are infinitely many equal-gap transitions, with no assumption that the gap is bounded.

## 4. Reduction to two-sided embedding

First suppose S occurs infinitely often. If S holds at t+1, then (10^{L_t}\mid D_{t+1}). At t at least one of P or S holds. Since (D_{t+1}=D_t+(R(y_t)-R(x_t))), either premise gives the other. So both P and S hold at t. Propagating backward from arbitrarily late S clocks gives two-sided embedding at every clock of the tail.

Otherwise discard the finite initial S events, leaving a P-only tail. Fix any clock t in that tail. Choose an arbitrarily late stutter u with (L_u-2d_u\ge L_t); such u exists because eventually (3d_u\le L_u), widths tend to infinity, and stutters are infinite. Set (k=\lceil L_t/d_u\rceil\ge1). Then (kd_u\ge L_t) and ((k+1)d_u\le L_t+2d_u\le L_u). Section 2 gives (10^{L_t}\mid D_u). Section 1 shows every increment from t to u is divisible by (10^{L_t}). Hence (10^{L_t}\mid D_t), which is S at t. Since t was arbitrary, both sides hold throughout this tail as well.

At a two-sided clock the longer word has period d: for positions i=0,...,L-1 (from either end), the entries i and i+d agree, because its length-L prefix and suffix coincide. The shorter word and its padded reversal consequently have period d.

## 5. Asynchronous two-sided transitions cannot renew when L >= 3d

Suppose a two-sided transition has old gap d and new gap (d'=d\pm1>0), with (L\ge3d). The old shorter word and its length-L reversal are d-periodic, hence their raw column sums (s_i\in[0,18]) (units first) are d-periodic. The genuine carry map on bits at column i is (c\mapsto\lfloor(s_i+c)/10\rfloor). It is constant 0, identity, or constant 1. The composition across a complete period is therefore one of the same three maps, and is idempotent. Starting with the genuine incoming carry 0, the carry at the end of the first complete block is already a fixed point of the block map. Thus the actual output digits at positions d through L-1 have period d, irrespective of the final overflow bit. Any new leading overflow digit lies outside this substring.

By two-sided embedding at the next clock the entire new shorter word also has period d'. Its substring at positions d,...,L-1 has length (L-d\ge2d\ge2\min(d,d')). A word of length at least 2p having periods p and p+1 is constant: for (0\le i<N-p-1), compare entries i, i+p+1, and i+1; this makes the first (N-p\ge p) entries equal, and period p gives the rest. Apply this with (p=\min(d,d')). The constant substring contains at least d' consecutive digits; since the entire new shorter word has period d', every digit is equal. The leading digit is 1, because one orbit grew and the outputs share a prefix. The longer word is also all 1: it has period d' and contains the all-1 shorter prefix of length at least d'.

The two actual repdigit words now both pass through repdigits 2,4,8 on the next three clocks, then at the fourth clock become (2\cdot8R_L=1\,7^{L-1}\,6), with their respective widths (here (R_L=(10^L-1)/9) denotes the repunit in this one formula). Their positive width gap is unchanged. The shorter new word is neither a prefix (its last 6 is matched with 7) nor a suffix (its leading 1 is matched with an interior 7 or final 6) of the longer new word. This contradicts the assumed all-clock direct embedding. Thus on any indefinitely maintained tail with (L\ge3d), the gap cannot change.

## 6. Fixed-gap monotone stock

Now d is fixed and positive on a tail, and both sides hold. Once (L\ge2d), write (B=10^d), (b_t=x_t\bmod B), and (a_t=R_d(c_t)) where (c_t) is the first d digits of x_t (in their natural order). Since the full word and its padded reversal have period d,

```
x_t mod B^2 = (B+1)b_t;
R(x_t) mod B^2 = (B+1)a_t;
x_(t+1) mod B^2 = (B+1)b_(t+1).
```

The canonical first d digits are not all zero, so (a_t\ge1). Addition gives ((B+1)(a_t+b_t-b_{t+1})=0\pmod{B^2}). As gcd(B+1,B^2)=1 and both (a_t+b_t\) and (b_{t+1}) lie in [0,B^2), we have the exact unwrapped equality (b_{t+1}=b_t+a_t>b_t). This bounded integer stock cannot increase forever. QED.

## 7. Reflected-embedding pivot: exact one-digit gap obstruction

This independent extension allows x or its length-L reflected word, and either embedding side, but only when the gap is 1 at two consecutive clocks. Every positive actual orbit eventually becomes a multiple of 11: true widths are unbounded and rise by at most one, so some width is even; an even-width word plus its reversal is 0 mod 11. Reversal preserves divisibility by 11 at every width, hence all later states remain multiples of 11.

At any late gap-1 clock, write z for x or its padded reflected word. A suffix embedding (y=c10^L+z) with (1\le c\le9) would force 11|c, impossible. A prefix embedding (y=10z+b) with (0\le b\le9) forces b=0. In the reflected prefix case z must have canonical width L, hence x has nonzero units. In either prefix orientation (R(y)=w) has nonzero units: w=R(x) for z=x, or w=x for z=R(x). Consequently the true next value (y'=10z+w) has nonzero units. If the next gap is also 1, neither suffix orientation can hold by divisibility by 11, and either prefix orientation would again force y' to end in zero. Contradiction.

In fact a zero-suffix prefix embedding of either orientation at arbitrary positive gap cannot be followed by another zero-suffix prefix embedding at any positive gap: the same nonzero-units argument applies. This does not eliminate changing nonzero suffixes, reflected embeddings of larger gap, or bounded signed affine differences.

## Research consequence and remaining target

No actual co-Buchi witness was produced. This is an unconditional obstruction to the specified direct-embedding family, even without requiring any palindrome avoidance. A viable two-orbit construction must leave that family, e.g. maintain reflected embeddings with nontrivial defects, a gap comparable to the whole shorter width, or a different affine relation that is not a complete prefix/suffix match. Mere disjoint palindrome times are not enough: a finite combined visitation budget or another finite-tail argument remains necessary. Next useful target is a signed affine/defect coupling that does not have the exact high-order difference divisibility used here, with an actual regenerative finite seed.

No definitions in the original Lean foundations are modified. Proof status: paper argument; Lean 4.19 formalization and independent kernel verification remain outstanding. No unverified theorem has been inserted into the active build.
