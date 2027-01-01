# Balanced singleton release: new disjoint-minus rank after five clocks

Extends singleton-payload-rank-retention.md (the exact arbitrary binary palindrome with singleton outer active runs and even p≥4). All notation and true N0→N4 are as there. This is a further finite all-parameter role transfer, not a closed recurrence.

## Exact release at the failed coefficient gate

At N4=(Q−1)K V one has K=K2=cQ+T, c=9, units(T)=1, T+c<Q, and the tens digit of T is 3 (p4) or 4 (p≥6). Thus the same-payload map's gate t>c fails.

As before, H=KV−1 has literal blocks low T−1, active starts T, continuation T+c, singleton marker c after each run, zero deep in gaps, and top partial c. Its reversal still satisfies the exact identity

    rev(H) = (10 rev_p(T)+c)V + 10 J Z − Q^m,

where J=rev_p(T+c)−rev_p(T)−c Q/10 and Z is the adjacent-active-pair mask.

Define two ordinary binary masks of the SAME payload width m (outside positions zero):

- S has a one at each singleton active run, including the two outer active singletons.
- G has a one at each singleton internal zero gap, i.e. a zero between two ones.

Write these masks as base-Q integers. The actual borrow corrections at this clock differ from the earlier gate in exactly the following ways.

1. The low singleton starts no borrow (the initial p raw columns are complemented). Its following marker c=9 **does** start a borrow at units, since T−1 has units0; the borrow clears at tens, since that digit is positive.
2. A later active run after a gap of length at least two starts borrow at units (previous block zero). If its gap has length one, previous block is marker9; units 9−1−b is nonnegative and borrow starts at tens instead. Thus exactly one units borrow bit is missing at the first block after each singleton gap.
3. At the first continuation T→T+c of a longer active run, the units1 becomes0, and tens increases by1. The incoming borrow clears at units and resumes at tens; all further equal blocks preserve it. This is exactly the earlier addition-carry correction. The outgoing marker after such a longer run adds the one missing units bit back (units0−9−1 negative, tens positive clears).
4. A singleton active run has no continuation correction but its outgoing marker adds one units borrow bit (units1−9−1 negative, tens positive clears). This includes the high singleton ending at the leading partial digit9; its borrow clears at the next high-tail tens digit of T. All remaining high-tail digits have no borrow and the product's top digit9 is nonzero. Thus H has true width mp+1 and N4 has true width mp+p+1.

Relative to the aligned contribution from all active blocks except the initial low singleton and the usual adjacency correction 10J Z, the remaining reversed borrow bits are exactly extras at outgoing markers of singleton active runs and missing units at the first blocks after singleton gaps. Reflection of the palindrome sends the former positions to the same singleton active mask S, and the latter to the singleton gap mask G. Their weights have the identical decimal offset Q/10. The complete exact identity, not merely a residue condition, is therefore

    99 W = (Q−1)[11Q V − 11Q^m + 10J Z] + (99Q/10)(S−G).

Applying the actual stride-borrow reversal to N4 now, the adjacency terms cancel. With K3=11Q+K−rev_(p+1)(K), the genuine next ordinary integer is

    N5 = (Q−1)K3 V + (99Q/10)(S−G).

No arbitrary carry, clock, or rounding is used.

## True next growth and nonpalindromicity

The earlier exact coefficients give K2 starts97 and ends31 for p4, or starts96 and ends41 for p≥6. Thus K3 begins19, more precisely 19Q<K3<19.5Q, and its units digit is 2 (1−9 modulo10). Because V starts10 and ends01, V lies between Q^(m−1) and Q^(m−1)(1+1/(Q(Q−1))). Both singleton masks have magnitude at most (Q^m−1)/(Q−1). Hence the magnitude of the extra correction is at most (99Q/10)(Q^m−1)/(Q−1), negligible relative to Q^(m+1); the displayed formula bounds N5 strictly between 10 Q^(m+1) and 20 Q^(m+1) for Q≥10^4. Its true width is mp+p+2 (one more than N4) and leading digit1. Its units is 8 because the correction is divisible by ten. Thus N5 is nonpalindromic for every allowed payload, regardless of balance. Together with the previous family, all six original rows N0,...,N5 are safe.

## Doubled rank retained under exact balance

If S and G contain the same number of ones, S−G is divisible Q−1 (sum of its base-Q coefficients is zero). They are both palindromes of even block width m, so S and G are separately divisible Q+1. Since Q is even, gcd(Q−1,Q+1)=1, hence Q²−1 divides S−G. The first term in N5 also has factor Q²−1, because V is even-width palindrome. Therefore the doubled rank R remains a genuine divisor at N5, despite failure of the earlier coefficient gate.

## A larger, actual disjoint-minus rank

For any k≥1 and r≥1 choose the special binary palindrome

    V = (10)^k · 1^(2r) · (01)^k.

Its two outer active runs are singleton. All gaps are singleton and exactly one central active run is nonsingleton, so there are 2k singleton active runs and 2k singleton gaps. Put X=R^k, Y=R^r, S_j=(R^j−1)/(R−1). Direct geometric sums give

    V = (QX+1) S_(k+r),
    S−G = (Q−1)(XY−1) S_k.

Consequently the fifth actual output is EXACTLY

    N5 = (P−1) C,
    P = XY = 10^(2p(k+r)),
    C = K3 + (Q−1)(Q K3 + 99Q/10) S_k.

This is a genuinely **disjoint** minus-factor representation at a rank much larger than Q²: C>1 and C<20 Q^(2k+1) (use S_k=(R^k−1)/(R−1), K3<19.5Q, Q≥10^4), and rank length of P is 2p(k+r)≥(2k+2)p. Thus C−1<P for every p≥4,r≥1. Moreover C≡K3≡2 modulo9, since each coefficient update K'≡11Q≡2 modulo9, and Q−1 divides the added term. Accordingly the disjoint cap D=C−1 has residue1 modulo9, and the literal protected cap rule D→10^len(D)+D−rev(D) applies up to first overlap. The source and N5 both remain positive and nonpalindromic, and the cap residue prevents any disjoint-minus palindrome before the crossing. This is a real finite high-rank reset. The first non-disjoint contact of this new cap remains open; no infinite recursion has been proved.

## Exact replay

The companion JS includes the previous singleton payload checker and the full new fifth-clock signed borrow identity, true widths, nonpalindromicity, balanced rank proof, and special-factor formula. It defaults to 378 arbitrary palindromic payload instances (114 balanced), plus 45 special (p,k,r) instances, 2115 original transitions, 2538 nonpal rows, 295962 actual carry columns.

Example p=4,k=1,r=2, V=10111101 in base Q:

    N5 = 19394250574951999999999980605749425048
    P  = 1000000000000000000000000
    C  = 19394250574952.

No Lean proof is claimed. The finite diagnostics supplement the all-parameter arithmetic proof.
