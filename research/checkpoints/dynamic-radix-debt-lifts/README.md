# Exact dynamic two-binary-layer lift obstruction

This rules out one specific same-carry base-2 embedding into decimal, including a dynamic integer debt layer that can realize the actual new leading digit 1. It does not rule out other binary embeddings, time-rescaled lifts, independent carries or decimal Lychrel existence.

## Exact code and admissible debt

At each literal binary digit a_i in {0,1}, encode a decimal digit

    d_i=5 a_i+4 e_i

with an integer auxiliary debt e_i. Decimal digit validity is equivalent to
- a_i=0: e_i in {0,1,2};
- a_i=1: e_i in {−1,0,1}.

Suppose the actual decimal addition has exactly the same carry bits c_i as the binary reverse-add (with initial c_0=0, true width and true center). Then ordinary binary digit output is a'_i=a_i+a_(w−1−i)+c_i−2c_(i+1). The corresponding decimal output must satisfy

    e'_i=e_i+e_(w−1−i)−c_i.

Indeed the decimal column sum minus its outgoing carry is 5(a_i+a_ref+c_i−2c_(i+1))+4(e_i+e_ref−c_i). Conversely if every encoded output digit is in 0..9 and the appended leading digit is correct, these equations realize the exact desired binary/decimal carry agreement by uniqueness of ordinary decimal carrying.

At a growth, the new binary leading digit is 1 and the new decimal leading digit is also 1. Therefore its new debt is forced to −1, which is in the expanded allowed range. The argument does not presume a fixed affine digit map with e nonnegative, nor ignore the growth guard.

## Perpetual endpoint restrictions

Let the current binary leading digit be 1 (true positive word), its units bit be u, and s=e_hi+e_lo. For a flat clock F the most significant inward carry is 0 if the leading pair sum is 1. For a growth clock G it may be 0 or 1, but if that leading pair sum is 1 it must be 1.

If u=1, the leading/units binary pair sum is 2, so the binary and decimal clock must G. The new units bit is 0 with debt s, requiring s in {0,1,2}; the appended leading bit is 1 with debt −1. The new endpoint debt sum is s−1.

If u=0 and the binary clock G, the leading pair sum is 1 and the inward high carry is 1. The actual low output has bit1/debt s; the old high output has bit0/debt s−1. Validity simultaneously requires s in {−1,0,1} and s−1 in {0,1,2}, hence s=1. The new leading bit/debt is (1,−1), units bit/debt (1,1). The next G is forced and gives units bit/debt (0,0), leading debt −1, so the new endpoint debt sum is −1. That state cannot G by the condition just proved. Its obligatory F gives both endpoint bits1 and both debts−1, and the following obligatory G cannot output a valid bit0/debt−2. Thus no perpetual valid lift can ever take G with u=0.

The remaining possible perpetual calendar is strict alternation F,G: u=0 must F, giving both endpoint bits1; u=1 then must G, giving u=0. At an F with u=0, both endpoint output debts equal their source sum s. The following G therefore requires 2s in {0,1,2}, i.e. s in {0,1}. The next F-state endpoint sum is 2s−1. To remain in {0,1} indefinitely necessarily s=1 always.

Consequently every perpetual lift would have decimal endpoints (leading,units)=(1,8) at its F states (leading debt−1, units debt2) and (9,9) at its G states (both endpoint debts1). The leading raw folded sum is respectively 9 and18. This conclusion is independent of every interior auxiliary value and independent of which binary orbit was chosen.

## Actual decimal second-column contradiction

Once the width is at least4 (inevitable under alternating real growth), write q0,q1 for the first two genuine folded raw sums from the ends. At a G state q0=18, the low outgoing carry of the first cell is1. The next q0 is 9 (new leading digit1, units8). Write h1 for the inward high carry into the first cell. The next second folded raw sum is

    q1' = ((q1+1) mod10) + 8 + h1.

The next clock must F with q0'=9, so the actual inward high carry into that first pair must be0, and hence q1'≤9. Necessarily (q1+1) mod10≤1, so q1∈{0,9,10}. The case q1=10 forces h1=1 and gives q1'=10, impossible. Thus q1∈{0,9}, and q1' is 8 or9.

At the next F, q0'=9 gives zero low outgoing carry. Its inward high carry is also0. Therefore the ordinary emitted digits from the second pair sum to 2q1'+h2, where h2 is its own inward high carry; if q1'=9 then h2=0. Consequently the following G state has second folded raw sum in {16,17,18}. But every G state in the perpetual endpoint cycle must have q1∈{0,9} by the previous necessary gate. Contradiction.

This uses true physical leading bits, all permitted debt values, the actual leading digit at growth and the actual carry equations. Center and arbitrary inner behavior cannot repair the head contradiction. It is a scoped analytic obstruction, not a general impossibility of decimal arithmetic simulations of binary reverse-add.

# Variant: exact dynamic base-4 lift with an outgoing-carry debt term

A different coefficient pattern d_i=3a_i+2e_i, with base-4 digit a_i in {0,1,2,3}, admits a superficially more favorable exact same-carry equation:

    e'_i=e_i+e_(w−1−i)−c_i+c_(i+1).

This follows by subtracting three times the base-4 output a'_i=a_i+a_ref+c_i−4c_(i+1) from the decimal column output. Allowed integer debts are:
- a=0: 0..4;
- a=1: −1..3;
- a=2: −3..1;
- a=3: −4..0.

A growth again forces the new leading a1,e−1, encoding true decimal digit1.

## Independent exact base-4 family

Let k≥1, X=4^k, and use base-4 words. The following six states form a true cycle up to the parameter increment k→k+1:

| age | base-4 word | integer value |
|---:|---|---|
|0|10 3^k 23 0^(k+1)|320X²−20X|
|1|11 0^(k−1) 312 3^(k−1) 01|320X²+220X−15|
|2|22 0^(k−1) 131 3^(k−1) 12|640X²+120X−10|
|3|10 3^(k+1) 23 0^(k+1)|1280X²−20X|
|4|11 0^(k−1) 3222 3^(k−1) 01|1280X²+940X−15|
|5|22 0^(k−1) 2111 3^(k−1) 12|2560X²+600X−10|
|6|10 3^(k+1) 23 0^(k+2)|5120X²−80X|

Each value follows directly by concatenation, using the value 4^j−1 of j copies of digit3. Reversing the respective source words gives values

    240X−15,
    320X²−100X+5,
    640X²−140X+10,
    960X−15,
    1280X²−340X+5,
    2560X²−680X+10.

Adding these to their corresponding source values gives exactly the next displayed state, and age6 equals age0 with X→4X. Width grows precisely at clocks2 and5 (calendar FFGFFG). Ages0 and3 are nonpalindromic by differing endpoints; ages1,2,4,5 have differing second mirrored digits (1 versus0 in ages1,4 and 2 versus1 in ages2,5). Thus this explicit family is genuinely infinite nonpalindromic in base4 and is independently verified, not assumed to solve decimal.

## Decimal endpoint feasibility and exact obstruction

At the initial base-4 head pair (high 1, units 0), let s be its total debt. The first F outputs base digits1/1, both debts s; the second F outputs base digits2/2, both debts2s. The G then outputs base digits0/0 at those old endpoints (one now just inside the new leading digit), both debts4s+1. Validity requires s=0. The new leading debt −1 and units debt1 again sum to zero. Thus the leading decimal q would follow 3,6,12 then3, so a superficial endpoint test does not reject this candidate.

The actual second pair, however, gives a direct contradiction in the very first FFG independently of any inner debt choices. The explicit base-4 words above have the following actual paired digits and carries at their second folded pair (lo,hi), counting from the outside:

| age | base digits (lo,hi) | low (in,out) | high (in,out) |
|---:|---|---|---|
|0|(0,0)|(0,0)|(1,0)|
|1|(0,1)|(0,0)|(1,0)|
|2|(1,2)|(1,1)|(0,0)|

These carry bits can be read directly from the next displayed word: at ages0,1 the second high output increases by one while the low output is unchanged; at age2 the new leading1 shifts the old high second output to the third digit (3), and the low second output is 0 from raw3 plus low incoming1. No center assumption enters.

Let x be the sum of the two initial second-pair debts, an integer. The exact auxiliary recurrence gives successive debt pairs

    (x,x−1),
    (2x−1,2x−2),
    (4x−3,4x−3).

At the last G, the low second base output digit is 0, so its debt must be at least0. The old high second base output is the third leading digit3, so its debt must be at most0. Their equal debts must therefore be0. This requires 4x−3=0, impossible for an integer.

Thus the specified dynamic d=3a+2e same-width, same-carry embedding of this explicit base-4 nonpalindromic family cannot execute even its first three physical decimal clocks. It is not an exclusion of all base-4 encodings or time-rescalings. No cap range, coefficient range or arbitrary radix was swept.
