# Rootless accepted-growth reset targets at arbitrary width

2027-01-02. Exact obstruction to using the universal one-growth reduced-D inverse grammar as an unrestricted recursive predecessor cover. **Not** a global Lychrel obstruction or an existence proof.

Use the original reverse-and-add step A. The existing growth-reset result and its [inverse grammar](INVERSE_GRAMMAR.md) (paper blob `bf5dfa5baad81aa7cb645320f5229f76371bea36`, independently replayed local Lean in main `1448e2594473eb169297b7f82c590d963f93ccce`) give the following: if a positive true width-M N grows to Y=A(N), then A(Y)=11D, where D has true width M. With symmetric old raw q_i and actual carry e, e_0=0,e_M=1,

    d_i=q_i−9 e_(M−i).

For the ordinary mirrored pair (x,y) in D, exterior port (l,h) and next port (L,H), the raw is q=x+9h=y+9L and both real output digits q+l−10L, q+H−10h lie in [0,9]. The initial port is 01.

## An all-width mature-target exclusion

Let M>=4 so two distinct ordinary mirrored pairs exist. Suppose an accepted reduced target D has **equal outer digits r** and **equal second digits 9**, where r is even, 2<=r<=8. The interior and actual center may be arbitrary accepted ones.

At the outer pair the exact equation r=r+9−9L gives L=1, old q_0=r+9. At the second pair low incoming is therefore1. The common raw is q=9+9h=9+9L, so L=h. If h=0, then q=9 and the low literal digit q+1−10L=10 is impossible. Hence h=L=1, old q_1=18. Consequently **every** literal growth parent N of D (all possible digit splits) has folded prefix

    (q_0,q_1)=(r+9,18),  q_0 in {11,13,15,17}.

No such positive N can have **any original predecessor**.

Proof: suppose A(X)=N with X positive. The true width of X is M or M−1; original addition strictly increases and grows width by at most one. If X grows, N has actual leading digit1 and units at most9, so its outer folded pair is at most10, contradicting r+9>=11.

If X does not grow, use its two ordinary mirrored pairs, old raw s_0,s_1 in [0,18]. At the exterior, low incoming0 and high outgoing0; let next cut be (L_1,H_1). Its two literal emitted digits have sum 2s_0+H_1−10L_1=q_0. Since high outgoing0, s_0+H_1<=9, hence s_0<=9 and L_1=0. Because q_0 is odd, H_1=1. Thus the next source cut is exactly 01. At that cut both physical directed equations remain mandatory. High outgoing1 forces s_1>=9. If s_1=9, high incoming must1, low outgoing0, and its emitted pair sum is9. If s_1>=10, both outgoing carries are1, and its emitted pair sum is 2s_1+H_2−20<=17. This contradicts q_1=18. No parity or borrow choice at the real center changes this local contradiction; M>=4 ensures the second pair is ordinary. A zero predecessor is also impossible for positive N.

Therefore every original occurrence of this D as a genuine growth-reset output (N→Y→11D) must start that reset at the initial root, not at any positive age. In particular, every growth-reset D of every orbit whose growth source is itself reached at positive age avoids this outer matched-even/second9 prefix. This is a chronological exclusion, not an exclusion of literal occurrences of 11D by other kinds of histories.

## Accepted targets at unbounded true widths, with actual finite safe roots

The restriction is nonvacuous at every M>=4, both parities. Let P=10^(M−1) and r in {2,4,6,8}. Define literal

    D = r 9^(M−2) r = (r+1)P+r−10,
    N = 9^(M−1) r = 10P−(10−r).

N has true width M, is nonpal (leading9, units r), and its full reflected raw tape is r+9 at both endpoints and18 elsewhere. Ordinary carry is e_0=0 and e_i=1 for i>=1: r+9 starts the carry and 18+1 continues it. At the actual even terminal the two directions both have bit1; at an odd center the raw is18, the actual N center digit9, and the reduced center9 has the required odd parity. Thus D is truly accepted, has true width M, and has an actual original growth parent, without any unproved compactness or padded leading zeros.

Literal reversal of N is (r+1)P−1. Therefore

    Y=A(N)=(r+11)P+r−11 = 1 r 9^(M−2) (r−1).

The actual outer digits follow from this expression: Y has true width M+1, leading1 and unit r−1. For r>2 these differ; for r=2 the next high digit2 differs from next low9, so Y is nonpal too. Reversing the displayed literal Y gives 10rP+10r−99, so a second actual step gives

    W=A(Y)=11[(r+1)P+r−10]=11D.

W has true width M+1 (second step genuinely flat) and its leading digit r+1 and units r differ. All three rows are nonpal. The second clock is exactly the reset output, not an extra hypothesized trajectory.

However, the preceding theorem proves that **every** possible growth parent of this same D is rootless. Since a reduced D always has true width M in the existing inverse grammar, a different growth reset with the same 11D cannot select another source width. Hence these arbitrarily large accepted targets cannot serve as an inverse-total family with bounded roots via repeated actual growth reset ancestors: the only possible initial root of a direct reset to each such target has width M. Any recursive tower that permits intervening real flat steps must still supply a predecessor to the final growth source; that predecessor is impossible here. A tower may try a narrower invariant class or a different time-skew endpoint relation; neither is excluded.

## Verification and scope

The companion `RootlessReducedGrowthPrefix.lean` proves the exact local inverse pair forcing, true growing-head bound, flat odd-head port, opposite-port bound, no-flat/no-growth prefix predecessor, all-width raw symmetry, carry, reduced digits, terminal and odd center, and polynomial identities. Strict local Lean4.19 and official kernel replay are documented in `ROOTLESS_PREFIX_REPLAY.md`. The physical original-operation adapter and chronology above are paper proofs using the existing growth-reset theorem; this standalone source does not import an original reverse-add theorem.

`rootless-prefix-check.js` independently tests the forced local pair situations, every flat arithmetic edge consistent with the selected outer heads, and 36 explicit literal original two-clock cases (both parities, max width201). These are controls, not the proof of the unbounded family or of rootlessness.

There is no all-time safe finite seed established. This rejects the **unrestricted accepted-D inverse-cover strategy**, not every restricted backward class, every actual orbit, or the decimal Lychrel conjecture.
