# Asymmetric borrow-colored rank re-entry and robust cap-charge barrier (2027-01-01)

**Status:** exact paper derivation and symbolic finite-macro certificate, not a decimal Lychrel existence proof. Lean arithmetic draft is not kernel-checked (no local Lean executable). Original semantics are `Lychrel196.reverse10`, `step`, `orbit`, `IsLychrel` in `lean/P196/Foundations/LychrelDigitSums.lean`. Prior sources: 0d237a9eba7e0b8f5964f753d7000260e340a21a, and `research/checkpoints/nonuniform-crossed-cap-markers-and-borrow-wall-debt-20270101.md`. The latter already proves the separated signed-anchor formula and fixed-seam exhaustion; those are used, not claimed anew.

## 1. Robust asymmetric cap charge (any number of signed moving markers)

Choose a true decimal partition with p>=1, B>p, P=10^p, Q=10^(B-p), and N=A P Q-C+P I. Here A,C,I are integers, I may be a sum of arbitrarily many signed packets at variable anchors, -P<C<=P. Let c,d in {0,1} satisfy D=-C+c P in [0,P), M=I-c+d Q in [0,Q), H=A-d in [P/10,P). Then N is exactly the canonical decimal concatenation H|M|D of widths p,B-p,p. No artificial center or leading padding is used. If N is a palindrome, H and D are padded reversals of each other, so
    A+C = c+d (mod 9).
Consequently A+C outside residues {0,1,2} excludes every allowable boundary-borrow assignment. This is stronger than assuming symmetric caps or a particular borrow pattern. Arbitrary signed +99*10^i corrections confined to the interior (p<=i<B), and signed cap corrections divisible by 9, do not change the charge. This assertion requires that the resulting true cap-width/range hypotheses hold; a carry that transfers stock across a cut must be accounted for separately.

Let R_r denote padded r-digit reversal. Direct reversal of H|M|D gives the exact signed update
    A0=A+R_p(D)+c,
    C0=C-R_p(H)+d P,
    I0=I+R_(B-p)(M)+d-c Q.
Indeed the signed reversal terms are (R_p(D)+c) P Q, P(R_(B-p)(M)+d-c Q), R_p(H)-d P; their boundary terms cancel. Reversal preserves residue modulo 9, hence
    A0+C0 = 2(c+d) (mod 9).
For c=d=1 the new charge is 4. In that case 1<=C0<=2P, 2-2Q<=I0<=0. Normalize C1=C0-alpha P with alpha in {0,1} chosen to give 1<=C1<=P. Then I1=I0-alpha. Normalize I2=I1+beta Q and A1=A0-beta with beta in {0,1} chosen to give 1-Q<=I2<=0. Exact value is unchanged, normalized debts are again 1,1 if the top cap has true width p. In particular
    A1+C1 = 4-alpha-beta (mod 9).
At most one repayment gives residue 3 or 4 and is robust against either allowed target debt. Simultaneous repayment gives residue 2, so the robust obstruction no longer applies. If true top width increases, one must also reblock to the actual p or transfer rank and account for cap charge. No all-time bound on these events has been proved. This is the precise closure target, not a proof by ignoring correction terms.

## 2. Exact re-entry without a single-marker power-of-ten ratio

At a positive physical seam write N=U+L where U is a positive multiple of 10^e and 0<L<10^e. Choose B>e, set S=ceil(U/10^B), Z=S*10^B-U, V=L+S. Require 0<Z<10^B, 0<V<10^e. Necessarily N=S(10^B-1)+V-Z. Let W be the actual length of N and p=W-B>=2. Require 10^p | V. Then S is in (10^(p-1),10^p]. Choose A=1, h=floor(S/10), x=10h-S in [-9,0]. The signed cap copies x,-h,-x,+h are at positions 0,1,B,B+1. If x=0 the top normalized chunk is h-1; if x<0 it is h. Its precision is p-1, so this split has true top width p, and its cap pair has complementary borrow flags. For p=2 and x<0 this is just four unit signed cap digits, as used in the certificate.

Allow V and Z to be encoded in arbitrary signed unit packets on disjoint intervals [p,e) and [e,B), respectively. For each of the two *virtual positive* words, start incoming debt b=1, end debt 0. Given normalized digit d of V/10^p-1 or Z/10^e-1 (padded to the corresponding interval length), choose next debt t in {0,1}; a=d+b-10t must lie in [-9,9]. This is equivalent to a signed expansion of V or Z because summing the normalizations telescopes (initial borrow 1, final 0). The actual upper word uses -a, with complementary physical debts. For nonzero a, outgoing debt is exactly [a<0]; a zero propagates the incoming debt.

**Exact matching criterion:** the two virtual words must have the same multiset of colors (a,b), ignoring a=0. This is necessary and sufficient for a pairing into opposite signed unit packets with complementary incoming debts. No condition requires their physical distances to be identical or their positions to be reflection-symmetric. For a paired packet with virtual digit d, physical opposite digit is 9-d. Its two reversed signed coefficients are rho=d+t-10b and rho'=(9-d)+(1-t)-10(1-b)=-rho. Thus every pair cancels exactly in signed coefficient sum under true reversal, even if many different marker offsets are present. Original and reflected anchors can overlap on addition: the resulting polynomial still represents the exact integer, but a new separated representation must be proved before the next use.

There is a stronger precision-independent necessary filter: counts of each digit 1,...,8 in V-1 and Z-1 must match. Indeed a matched pair of arbitrary equal-precision opposite packets with complementary incoming debts gives identical normalized *virtual* blocks in the two positive words. Gaps and zero packets contribute only digits 0 or 9. Removing the trailing 9s from V-1 and Z-1 due to their common powers of ten does not change these counts. For |a|<10^r one can refine a packet of precision r into signed unit digits of its own sign with zeros; complementary borrow states are preserved through the refinement. This filter is not sufficient on its own. The exact color test is a two-state path feasibility problem with one count equality per nonzero color; no cap-coefficient scan is needed. It also accommodates mixed-sign central markers, unlike a positive-amplitude histogram or a single power-of-ten quotient.

## 3. Four genuine exact rank re-entries from the existing crossed seed

For every integer H>=100, start the finite positive integer
    N_H=11(10^(5H)-10^(H+2))+169400(10^(2H)-10^(3H-6)).
Its old crossed cap distance is 4H-2. At the following *physical original* clocks, the same actual integer admits a complementary-borrow representation with the specified new crossed distance and independent signed marker pairs:

| clock | new B | seam e | S | nonzero marker pairs |
|---:|---:|---:|---:|---:|
|17|5H+6|3H-6|92|26|
|38|5H+16|3H-7|11|47|
|54|5H+22|3H-8|46|68|
|69|5H+29|3H-9|11|78|

At each contact W=B+2, A=1, x=-S%10 in the sense x=-(S mod 10), h=floor(S/10), so x<0. Both signed cap copies are real nonzero unit digits. The new signed marker distances are not constrained to one common gap. All four representations are exact integer polynomial identities in X=10^H (coefficients finite decimal rationals), and their actual reversal polynomials agree with the exact original next step. The JSON contains signed unit markers (j,k,a,b) denoting a*10^(jH+k) and incoming virtual debt b. The checker verifies affine disjointness for all H>=100, exact polynomial equality, both actual normalization debts, equal color counts, and the reversal. The certificate search used integer optimization; verification requires only Python standard library and exact fractions, not an optimizer.

The original 70 transitions are verified symbolically: split the six exact coefficient functions into normalized finite decimal blocks, prove all position inequalities for H>=100 by affine slope and endpoint comparisons, use the known nonuniform signed-anchor reversal formula, and prove nonpalindromicity by an isolated low modulus at each source. No scan over H substitutes for that symbolic argument. Independent literal replay at H=100,101,123,150,200 gives 355 safe states (including clock 70, whose safety is only replayed at those five values). The first two contact certificates were found at H=60, later two at H=100; all four are checked symbolically for H>=100. At t=54 S=46 satisfies S=1 mod9, so the simple symmetric outer cap residue is not enough there; the isolated physical low witness proves safety instead.

**Limitation:** these are actual rank re-entries with exact carry-consistent reversal, not a self-renewing orbit family. The wider cap distance is a valid new decomposition, but we have not proved that its independent marker geometry remains separated after subsequent additions. All four contacts occur before the old positive central seam is exhausted for sufficiently large H; the proof does not replace that seam with an indefinitely renewable one. H cannot be chosen after an unbounded horizon to obtain one finite seed. Need a true contact transfer that creates fresh physical stock and renews the charge/colored-word hypotheses through arbitrary width growth and double repayments. No existence theorem, no Lean-verified certificate, no task scheduling.
