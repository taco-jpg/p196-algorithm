# Exact delayed anti-factor overlap macro

Scope: two genuine finite decimal reverse-and-add families and their exact coalescent time gain. This is **not** an all-time Lychrel proof.

## Disjoint factor evolution

Write (Q=10^k) and (N=C(Q-1)), where (1<C≤Q), (D=C-1), and (l\) is the decimal length of (D). Then (N=DQ+(Q-1-D)). The high block is (D), and the low block is its padded nine-complement. Their exact reversal is
[
\operatorname{rev}(N)=(Q-1)(10^l-\operatorname{rev}(D)).
]
Thus one original step gives the new quotient minus one
[
D'=D+10^l-\operatorname{rev}(D).
]
In particular (D'≡1\pmod9). A disjoint state (N) is palindromic iff (D+\operatorname{rev}(D)=10^l-1), requiring (D≡0\pmod9); hence every disjoint step with (D≡1\pmod9) is nonpalindromic. At its first genuine overlap (D'=Q+E), one has (E=D-\operatorname{rev}_k(D)), an antisymmetric digit value.

## Delayed growth from a one-pulse overlap

Let (P=10^m), (m≥3), (Q=10P), and (E=5(P-1)). The actual starting integer is
[
N_0=(Q+E+1)(Q-1)=(15P-4)(10P-1)=150P^2-55P+4.
]
All normalized decimal blocks below have length (m), except the displayed small leading block. The normalized blocks of (N_0) are (149,P-55,4) (the last padded). Their reversed blocks give exactly
[
\operatorname{rev}(N_0)=400P^2+550P-59,
\qquad N_1=550P^2+495P-55.
]
For (N_1) the normalized blocks are (550,494,P-55), so
[
\operatorname{rev}(N_1)=550P^2-506P+55,
\qquad N_2=1100P^2-11P=11P(100P-1).
]
These follow directly by reversing (P-55=(P-1)-54), whose padded reversal is (55P/100-1); the other short blocks are reversed and padded.

Set (Q'=100P=10Q). The disjoint quotient minus one beginning at (N_2) evolves exactly under the preceding formula:
[
11P-1 \to 11P+98 \to22P+87 \to44P+65 \to88P+21 \to176P-67.
]
For the first five values (D<Q'); all are (1\pmod9). The last is the next genuine overlap with (E'=76P-67). Each reversal is immediate from the displayed two leading and two trailing digits, padded by zeros (or nines in the first value). Thus the actual full seven-clock macro is
[
N_0 \overset{7}{\longmapsto} (176P-66)(100P-1).
]
The ending width is two digits larger than the starting width. The new overlap residual is
[
E'=7(Q'/10-1)+6(Q'/100-10).
]
(N_0,N_1) are nonpalindromic by their distinct exact reversals; (N_2,...,N_6) by the disjoint formula; (N_7) has a strict odd folded coefficient (13) at the second ordinary pair (leading digits `175...`, trailing `...933` of (E') in the displayed overlap representation), hence is nonpalindromic as well.

## Second genuine route, time gain two

For (P=10^m\), (m≥5), set (Q=100P) and (E=Q/10-1+5(Q/100-10)=15P-51). The actual start is ((115P-50)(100P-1)). Exact first three original steps give

| time | polynomial |
|---|---|
|0| (11500P^2-5115P+50) |
|1| (16500P^2+53735P-539) |
|2| (33000P^2-2530P+22) |
|3| (55000P^2+4950P-55) |

Their reversed values are respectively (5000P^2+58850P-589), (16500P^2-56265P+561), and (22000P^2+7480P-77). These use exact padded blocks: ((11499,P-5115,50)), ((16500,53734,P-539)), ((32999,P-2530,22)). Reversal of a complemented block uses (\operatorname{rev}_m(P-B)=P-1-\operatorname{rev}_m(B-1)). All leading blocks have five digits. At time3 this route equals the primary route at time1 with (P) replaced by (10P), as a **whole literal integer**. Since the intervening original rows are nonpalindromic, finite first-hit delays differ by exactly two clocks.

The resulting overlap class ((7,6)) has no currently established return to either starting class. Exact sparse-phase coefficient/coalescence diagnostics did not find a regenerative cycle; no claim about beyond-symbolic-contact ancestry or all-time safety is made.

Run `node check.js` for literal original arithmetic checks over a range of independent block widths. The decimal-block derivation above, not the finite samples, gives the identities for all indicated (m).

## Independent replay receipt
Root independently checked primary block exponents m=3..30 (196 genuine original transitions, 224 safe rows) and alternate m=5..40 (108 genuine original steps, 144 safe rows), including exact reversed polynomials and whole-integer equality to primary time1 with P replaced by 10P. Both passed. The standalone checker below replays a larger finite range; the all-k formulas are analytic, not inferred from samples.
