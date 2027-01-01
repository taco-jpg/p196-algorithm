# Two genuine reciprocal cross-sign rank skips (all parameters)

Fix k≥2, B=10^k. Reverse-and-add F(n)=n+rev(n) is literal unpadded decimal arithmetic. These are exact finite protected bridges with arbitrary large ranks and slack. They are not a closed alternating recurrence.

## Minus to plus, m≥3

Put p=2mk and Q=B^(2m). Let s=(1,0,1,−1,1,−1,…), length m (indices j≥2 use (−1)^j), and extend by negative reversal to length2m. Define the actual p-digit cap D using high-to-low base-B blocks (B−1)max(s_j,0) of the extended signed sequence. Its exact skew is

E=D−rev_p D
 =(B−1)(Q−1)/(B+1)+(B−1)(B^(2m−2)−B).

Then n=(D+1)(Q−1) is a genuine disjoint-minus numeral of width2p. Its starting numeral is safe: D+rev D≠Q−1 because a mirrored pair of complete zero blocks is present (index1 and its reflection). Literal next is the genuine G to

N=(Q−1)(Q+E+1)=1|(E−1)_p|(Q−1−E)_p.

The base-B blocks of E, by direct signed normalization, are

```
[B−1,0] · [B−2,1]^(m−3) · [B−2,0,B−1,1].
```

In particular E units1, N head9 and center0. Ordinary source q_i=9+e_(i−1)−e_(p−1−i), i≥1, where e_i are E's high-to-low padded decimal digits. At i=jk+h,1≤h<k, both compared digits lie in opposite-parity block prefixes (even blocks have 9^(k−1), odd blocks0^(k−1)); their difference is +9 for j even and−9 otherwise. At i=jk the compared block-end digits are equal, since the first2m−1 block ends [9,0,(8,1)^(m−3),8,0,9] are a palindrome. Hence the exact full ordinary raw row and doubled center are

```
q=([9]18^(k−1)[9]0^(k−1))^m, c=0.
```

Its prefix of length a=(2m−1)k+1 is palindromic, then terminal0^(k−1), center0. Take literal cap A of length a whose mirrored digit sums are this prefix. To construct explicitly, on each outer/inner pair with required sum x choose digits max(0,x−9), x−max(0,x−9), except leading pair choose1,8 (sum9). If there is a middle digit, its required raw value is0 or18, so take0 or9. Then M=(B^(2m+1)+1)A is a real disjoint-plus numeral of exactly width2p+1 with the same full folded row as N. Both are nonpalindromic (raw9 implies an unequal digit pair).

Its cap reverse-and-add positional sum uses the high/low blocks [9]18^(k−1) and [9]0^(k−1), with unnormalized values 11B/10−2 and9B/10, alternating m high and m−1 low, then final9. Thus

A+rev A=11(B−1)Σ_(j=0)^(m−1) B^(2j)=11(Q−1)/(B+1).

Consequently the true next integer of N is exactly

V=(B^(2m+1)+1)·11(Q−1)/(B+1).

This new plus cap has length (2m−1)k+2 and leading1,last9 (since B≥100), so V is nonpalindromic, same literal growth flag G, and genuinely disjoint with slack2k−2. Rank has increased by k and factor sign has changed.

Example k2,m3 (decimal, original arithmetic):
n=990099000000009900999999,
N=1990098009900009901990098,
A=19000990998,
M=1900099099800019000990998,
V=10891089108900108910891089.

## Plus to minus, m≥1 and (k even or m even)

Put r=(2m+1)k, Q=B^(2m+1). Choose actual cap A_0 of width r with full symmetric unnormalized digit sums

```
[18^k 9^k]^m 18^k.
```

Construct by split9+9 at an 18 pair, 0+9 at a nine pair (outer pair18 thus leading9); if a true center exists it lies in a high18 block precisely under the stated parity condition, so choose center9. The cap is nonpalindromic by ordinary odd pair9. It has a genuine growth summing all raw columns≥9: the low carry becomes1 at the least significant raw18 and passes through all remaining columns. Thus

A_0+rev A_0=Q+E,
E=(B^(2m+2)−1)/(B+1)−1,

with base-B E blocks (B−1,0)^m,(B−2), units8. The genuine safe plus-disjoint source is n=(Q+1)A_0, and its literal G successor is N=(Q+1)(Q+E)=1|(E+1)_r|E_r. The shifted prefix mirrored sums give exact q

```
([9]18^(k−1)[9]0^(k−1))^m · [9]18^(k−1), c=18.
```

To verify: non-boundary positions compare two E block prefixes of the same parity, yielding18 or0. Boundary positions compare block-end digits from the first 2m blocks, alternating9/0 and paired oppositely, yielding9. The head is1+8=9, center doubled18. Thus N nonpalindromic.

The prefix a=2mk+1 is anti-palindromic, followed by terminal18^(k−1) and center18. Hence it admits a genuine disjoint-minus representative of rank r+k with same fold, using the mirrored skew differences q_i−9 as a cap digit skew of length a. Explicitly, for each high/low cap mirrored pair choose digits max(d,0),max(−d,0) with d=q_i−9 (orientation matching the positive high coefficient), except the leading pair (d=0) choose1,1 to ensure width; middle choose0. Distinct digit sums q=9 ensure N safe.

Alternatively directly compute the original next numeric from the raw baseline nine prefix, center high blanket, and signed anti perturbation. With R=B^(2m+2), baseline term is (R−1)(10 B^(2m)+1), and the prefix deviations contribute (R−1)(B−10)(B^(2m)−1)/(B+1). Thus the original next of N is

V=(R−1)·11(B^(2m+1)+1)/(B+1).

It is genuine disjoint-minus (cap length2mk+2, slack2k−2); cap C≡2 mod9, so D=C−1≡1 mod9, which excludes a literal disjoint-minus palindrome (would require D+rev D=R−1≡0). The two clocks are true growths, width2r→2r+1→2r+2.

## Conditional alternating role ladder and unresolved gate

The output caps have the simple alternating form C_−(m)=11(B^(2m−1)+1)/(B+1) at rank2mk and C_+(m)=11(B^(2m)−1)/(B+1) at rank(2m+1)k. If their actual disjoint cap trajectories reached the source contact classes above at each rank, this would be a growing sign/rank ladder. They have not been shown to do so. In fact literal fixed k=2 and3 diagnostics reach first overlap with different skew/prefix patterns, not the direct reciprocal pattern. Thus neither bridge alone, nor combining their formulas without an actual contact, proves recurrence.

For k=2 the two cap modes reach their first overlap in seven actual cap clocks (small-parametric diagnostics), and their long periodic body and head synchronize briefly with complementary inner caps before the plus releases to zero and minus retains an opposite-nine wire. The longer actual role reset is open. No all-time claim.

## Replay

The companion JS checks the explicit formulas, true widths, full mirrored sums, literal original steps and nonpalindromicity for k=2…10 and m=3…7 in the first direction, and k=2…10,m=1…7 meeting the center parity condition in the second. These finite diagnostics are supplementary to the exact algebraic all-parameter derivation. No Lean claim.
