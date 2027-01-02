# Run27 exact forward pump and compulsory proportional rank jump

2027-01-02. Follow-up to run27.md and run27_witness.py (immutable graph update d97ea3118915fa98ebe2ab18804841db26aa53d2). The original product-state pump is not re-searched. This is an exact arbitrary-repetition physical description through the already supplied endpoint Vnext, and a chronological lower bound for a proposed return to a higher member of that specific accepted pumped word, not an impossibility for all accepted graph words.

## Actual raw word and the three simultaneous stocks

Write N_k for any positive realization of the Run27 source raw tape, Y_k=T(N_k), Z_k=T(Y_k), V_k=T(Z_k), T the original ordinary reverse-and-add. In Run27, P,U,V are the listed label words, h=20+4k, s=44+8k, u=s+1, and true source width L=3s−2=130+24k. The source raw q is the literal coefficient sum of (1+x^u)p, p=a|(4,14,4)|reverse(a), with a=A labels,7,reflected B labels. All actual forward results only depend on this raw q, not the chosen digit split or whether every realization has the signed factor.

Use ordinary folded coefficients zero-indexed from the units end. The folded source word has an exact alternating collar/pump expression

    C0 W1^k C1 W2^k C2 W3^k C3,

where the collar lengths are 7,27,18,13 respectively and

    W1=(4,4,4,4), W2=(10,0,10,9), W3=(14,4,14,13).

Derivation: the first W is the four A labels of U; the second is the reversed four B labels. The overlapped third raw block is A_j+B_(j+1), including B_h=7. Every U edge gives the four values14,4,14,13, using the common B=9 at the first label of U and V. The fixed C2 includes the junction (4,14,4,b_0) and the first overlap coefficient13. The residual collars are given literally by the base0 list in Run27ForwardGuard.lean: insert the three pump copies at cuts7,34,52 of that base. Thus the third source interval is [52+8k,52+12k−1], and all its coefficients are nonzero modulo9. The source width is genuine even and its reflected raw word is legal. A canonical mirror split (high=min(9,q), low=q-high) has leading9 and units1 and is nonpalindromic. Where the original signed N realization is required, its admitted alias has this identical q; the forward integer Y is exactly identical by the original definition.

## Exact all-k forward transport, through V only

At each folded column use real ascending input l, descending outgoing h, actual emitted low/high digits A,B. F emits A_i+B_i. G emits A_i+B_(i−1) with initial pending high1, the literal added leading digit. The even or odd terminal is determined from the actual center and merging carries. The existing physical homogeneous/periodic insertion lemma applies to a repeated block if the two carry bits at its exit equal those at its inlet; on G the pending high digit must also return.

The k=0 base normalization gives the fixed collar outputs base1,base2,base3 (literal lists in the accompanying Lean source). At cuts7,34,52 the actual (ascending, descending, preceding-high-digit) ports are:

| source | flag | first cut | second cut | third cut |
|---|---|---|---|---|
| N | G | 0,0,4 | 1,1,0 | 1,1,4 |
| Y | F | 0,0,7 | 0,0,1 | 0,1,9 |
| Z | F | 1,1,5 | 0,0,2 | 1,0,7 |

The pending digit is irrelevant on F. The exact four-column transformation table is:

| folded row | W1 | W2 | W3 | actual doubled center | true width |
|---|---|---|---|---|---|
| N | 4^4 | 10,0,10,9 | 14,4,14,13 | absent | L |
| Y | 8^4 | 1^4 | 9^4 | 16 | L+1 |
| Z | 16^4 | 2^4 | 9^4 | 14 | L+1 |
| V | 14^4 | 4^4 | 9^4 | 8 | L+1 |

For the G second pump at inlet (1,1,0), the low emitted digits are (1,1,0,0), high emitted digits (0,1,1,0). Its shifted sums are all1, and its two carries and pending high return. For the third pump inlet (1,1,4), the low digits are (5,5,4,4), high=(4,5,5,4); shifted sums are all9, and its entire port returns. The first pump simply emits4 on each direction. The F loops are constant bulk digits with fixed bit ports: the 9-pump in Y has opposite 01 ports, and that in Z opposite10. Thus by simultaneous insertion of any number of copies at all three physical cuts, the base collar and true-center calculations continue unchanged, with the **same genuine flags GFF**. This proves the arbitrary k statement without extrapolating a finite seed replay. The three insertion positions remain 7,34+4k,52+8k because none consumes a retained ordinary column near the cuts; the only physical width gain is the first growth and its genuine new center. The first third-pump coefficient in each displayed row is at 52+8k.

The true Y is nonpalindromic (head1, units0). Both F steps have strict high coefficients in the fixed collars, so they have nonzero carries and their actual outputs Z,V cannot be palindromes by the known exact F palindrome criterion. Source N canonical split already nonpalindromic. The existing product-state signed source and ancestor work is untouched. The controls replay only these existing three forward clocks for k0,1,2; no longer ordinary trajectory is used.

## Arbitrary-time necessary rank jump

Suppose a positive integer W=T^t(V_k) shares an actual next integer with the same-next class of the fixed Run27 source N_(k+d), d>=1. This target common next Y_(k+d) has genuine width L+24d+1, leading1 and units0 (raw head10 grows). Any W with this same next must have width L+24d or L+24d+1. The second possibility implies actual F. Its output leading1 would require raw head1 and incoming high0, so the actual units digit would be1, not0. Thus W has true width L+24d, and by exact equal-width same-next rigidity its entire symmetric raw tape is exactly the accepted fixed pump tape at k+d. This excludes using an alternative digit split or a longer F alias to bypass the retained-core gate. It does not claim this target is the only graph-accepted path.

Let g count genuine growths between V_k and W. Since V_k has width L+1, the exact width condition gives g=24d−1 and t>=g.

Recall the all-width homogeneous core law (also in multistock-coalescent-rank-transfer-20270101/README.md §4). If the source full raw word contains a homogeneous interval [a,b] of value x, its F output on [a+1,b−1] is homogeneous, and its G output on [a+1,b] is homogeneous. On these intervals each directional carry is settled (or a nine run transmits one fixed bit). A settled single emitted digit is x−9c, so the new homogeneous residue modulo9 is 2x. The proof uses actual reflected indices L−1−i or L−i and includes the true width change. Iteration along any genuine calendar gives the retained interval [a+t,b−t+g], homogeneous with residue 2^t x mod9, whenever that interval is nonempty. Since the length decreases at each clock, a nonempty final interval implies all its predecessors are nonempty. No statement about post-depletion material is made.

In V_k the third pump is the homogeneous nine interval

    a=52+8k, b=52+12k−1.

Any nonempty retained core has residue zero mod9, independent of time and of the actual intervening flags. Since t>=g=24d−1>=8d, every coordinate of that retained interval lies inside the third pump of the target fixed source:

    [a+t,b−t+g] ⊆ [52+8(k+d),52+12(k+d)−1].

But every coefficient of that target pump (14,4,14,13) has nonzero residue mod9. Thus this core MUST disappear before any such common-future arrival. Necessarily its signed remaining length is at most0:

    4k−2t+g <= 0.

Together with g=24d−1 and integral t this gives t>=2k+12d. This is a source-linked contact requirement, not a cap or horizon test. The fixed pump cannot be restored while a single core cell survives. The k0=0 case has an initially empty stock; its resulting inequality is already implied by width.

There is also an elementary global bound on actual flat bursts. At an F the genuine outer raw coefficient H>=1 has H<=9, and the next head is 2H+b with b∈{0,1}. Four successive F clocks from any positive head yield a head at least16, forcing the next clock G. Therefore at most four flats can lie between growths (and at most four at either end of any finite interval). Exactly g growths in t clocks imply t<=5g+4. Combining with the necessary contact time:

    2k+12d <= t <= 5(24d−1)+4 = 120d−1
    2k+1 <= 108d.

This is a **compulsory proportional rank jump** for the fixed Run27 pumped source class, even with a variable contact time and arbitrary intervening ordinary clocks/aliases: d is at least ceil((2k+1)/108). No bounded additive k increase can work uniformly at arbitrarily large k. It does not rule out a genuinely multiplicative or variable-word return, nor does it forbid safe continuation beyond the lost homogeneous core. It is also not a new statement of the earlier fixed-period obstruction; the retained source stocks here occur at moving macroscopic positions in an exact nonuniform accepted product word.

## Verification scope

Run27ForwardGuard.lean contains the exact base and three full-port insertion tables plus local arithmetic and rank-jump implications. Whole-word insertion and retained-core adapters are the paper argument above. Local strict/kernel verification pending. Checker uses the immutable P/U/V label word and the original integer operation, checks the exact folded collar/stock and genuine center table at k0,1,2, verifies local port loops independently, and verifies only the stated GFF path. No graph pump search, no trajectory past V, no all-time Lychrel existence claim.
