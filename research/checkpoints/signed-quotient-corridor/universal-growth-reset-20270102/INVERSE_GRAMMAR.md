# Exact inverse grammar of the universal growth reset

2027-01-02. Companion to the existing author's universal-growth-reset paper and Core.lean at immutable main commits 8ef3c2aed03ec0b3257aeb882b6a9fe041bbfa00 and 786881dd1f2be0959cc070a1da99fbb9a37ad488. This is an exact **one-growth inverse** and independent hit-test audit. It is not a growth-to-growth renewal or a finite Lychrel witness.

Let A(n) be the repository's original decimal reverse-and-add, N>0 have true width M, and Y=A(N) have true width M+1. Write the old symmetric raw digits LSD-first as q_i=n_i+n_(M-1-i), with old carry e_0=0, e_(i+1)=floor((q_i+e_i)/10), e_M=1. The existing universal reset proof yields A(Y)=11D, where the M reduced digits are d_i=q_i−9e_(M-i). Each is in 0..9. This identity holds without a divisibility assumption on N or Y.

## Exact inverse, including the real center

For i<j=M−1−i, put x=d_i,y=d_j, cut (l,h)=(e_i,e_(j+1)), next cut (L,H)=(e_(i+1),e_j). All cuts are bits. The common old raw value q is necessarily x+9h=y+9L. Physical legality is precisely

    0≤q≤18,
    0≤q+l−10L≤9,
    0≤q+H−10h≤9.

Elimination of q gives the following **necessary and sufficient** local grammar. Any component not constrained in the row may be either bit.

| Reduced pair (x,y) | Exact cut rule |
|---|---|
| equal d, 1≤d≤8 | L=h; H free |
| (0,9) | 01→01 only |
| (9,0) | 10→10 only |
| (0,0) | any l with h=0→0H, or 11→11 |
| (9,9) | 00→00, or any l with h=1→1H |

No other pair is permitted. The notation 01 means (low incoming 0, high outgoing 1). This is an inverse grammar for the reduced digit tape, **not** the full original folded-state inverse relation with output digit sums.

The initial cut must be 01, exactly expressing growth, not an arbitrary outer carry. For M even, the terminal cut has l=h (the two directed sweeps meet). For M odd, the actual center raw q=d+9h must be even and its physical outgoing bit h determined by low incoming l. These conditions simplify exactly to d mod 2=h, independently of l: if h=0, the even d is at most8, so no outgoing carry; if h=1, odd d is at least1, so q is even in 10..18 and the outgoing carry is1. The q center represents the actual digit q/2.

**Whole-tape converse.** Given any accepted tape and cuts, reconstruct q_i=q_j=x+9h on each ordinary pair; at an odd center use the preceding formula. The two local equations give every real carry e_i, and the terminal condition joins them without overlap. The initial cut gives e_0=0 and e_M=1, and q_0≥9. Choose MS-side digit min(9,q_i) and LS-side digit q_i−min(9,q_i), with the true center q/2 if odd. This is a positive actual width-M integer N (at M=1 the center condition gives q_0≥10). Its literal addition has exactly the reconstructed carries, actual growing width M+1, and the desired D under the existing growth-reset identity. The grammar is thus exact for the **set of all possible reduced tapes D**, not only necessary and not dependent on any fixed earlier cap. If M≥2, the initial pair rule also forces d_(M−1)≥1. At M=1, d_0 is odd because h=1. Thus D always has true width exactly M (stronger than merely at most M).

The grammar permits repicking old raw values on matched cells, but backward choice at a growth reset does not imply a previous growth-reset relation. The missing recurrence is an unbounded sequence of these reduced tapes connected by actual intervening 0..4 flats and the next growth, from one finite root. Arbitrary accepted tapes at unbounded widths do not establish it.

## Independent signed reset and palindrome test audit

The author's theorem 2 is sound. In its notation the two reflected original column equations imply
R_i+R_(i+1)=11(C−E0−d+f), and the signed next normalization input equals q+f+10(C−E0−d−b). The remainder q−9f is a literal digit, so its next signed carry is C−E0−d−b+f. Initialization R_0=0 uses a_(M−1)+c_M=1 and e_M=1, and R_(M−i)=−R_i under exact reflection gives all T_i=0. These identities are unchanged at the true center and require Y divisible by11 only for the signed quotient variables.

Here is a direct independent proof of the nontrivial direction of the author's theorem 3. Suppose W=11D=A(Y) is a palindrome. Its true width is at least M+1 because W>Y, at most M+2. If it had width M+2, its leading digit would be1, hence units d_0=1. Then q_0=10 (using e_M=1), e_1=1, d_(M−1)=1. Such a D cannot give a product of width M+2. Consequently W has true width M+1. For the original product in this width, write its outgoing multiplication carry tape C (M bits, final extra carry absent). Its digit polynomial is (1+X)D(X)+(X−10)C(X); reflection in true width M+1 yields

    rev(W)=11 rev_M(D)−99 C*,

where C* is the reflected carry tape. Hence palindrome W gives D−rev_M(D)=−9C*. Since the symmetric old raw q implies d_i−d_(M−1−i)∈{−9,0,9}, write t_i=(d_i−d_(M−1−i))/9. We obtain

    Σ (t_i+c*_i)10^i=0.

All coefficients belong to [-1,2]. A zero finite decimal encoding with these signed coefficients forces every coefficient zero, by reducing modulo10 and stripping the first digit repeatedly. Thus t_i=−c*_i≤0, and the exact antisymmetry t_(M−1−i)=−t_i forces t_i=c*_i=0. All multiplication carries vanish. No unproved equality of raw digit representations is invoked.

**Stronger independent converse and carry-count bound.** At every asymmetric reduced9 (d_i=9,d_(M−1−i)=0), the local grammar forces e_i=e_(i+1)=1 and e_(M−i)=e_(M−1−i)=0. Therefore i>0 and the preceding raw p=q_(i−1) satisfies p+e_(i−1)≥10, so p≥9. The reflected incoming carry at this preceding raw column is e_(M−i)=0. If p=9, its reflected outgoing bit is0 and d_(i−1)=9; if p≥10, its reflected outgoing bit is1 and d_(i−1)=p−9≥1. In either case d_i+d_(i−1)≥10, so multiplying D by11 forces an outgoing carry at column i regardless of its own incoming multiplication bit. Different asymmetric9 indices force distinct carries. Hence

    number of multiplication carries in columns 0..M−1 of 11D
       ≥ number of unequal reflected digit pairs of D.

This bound is on carry count, not merely existence of a carry. If all multiplication carries are zero, D has no unequal reflected pairs, so D is a literal palindrome. In that case the carry-free adjacent-digit addition for 11D is symmetric in width M+1, and W is a literal palindrome. This establishes the equivalence without appealing to a maximal-run decomposition. In particular, a single asymmetric reduced digit pair is a physical nonpalindrome certificate for A(Y). It does not say that a later growth epoch must preserve that pair or replace it.

Every actual GG ends in a nonpalindrome: the second step would have width M+2, which the above palindrome argument rules out. The original author's adjacent-sum hit test follows, since zero carries at all multiplication columns is exactly adjacent sums at most9 (the single exterior digit at each end cannot trigger an initial carry).

## Verification and current bottleneck

InverseGrammar.lean proves the exact local pair/odd-center arithmetic, leading-digit positivity, pointwise asymmetric9 carry bound and signed decimal uniqueness/antisymmetric cancellation. The whole physical reconstruction and original polynomial identities are established above as paper adapters, not imported original Lean theorems. The source was prepared for strict Lean 4.19.0; compilation and official kernel replay must be documented only once actually run.

inverse-grammar-check.js independently checks the complete **local** integer pair relation (1600 cases, 76 valid edges) and all 40 odd-center cases, plus eight named literal original examples, including the two linked counterexamples below. Multiplication carry count there counts only columns 0..M−1 (a possible additional final carry is not counted). This is not a trajectory/cap scan or a substitute for the unrestricted proof.

The constructive lane remains blocked: a reduced tape with unequal pairs gives a usable positive carry resource, and every physical growth resets the signed compensation, but the intervening real flats and next true-width growth may erase all such pairs; a carry from a matched pair can also disappear. The failure is explicit, without a parameter search. The two consecutive genuine growths 891→1089→10890 have reduced tapes D=990 (one unequal pair) and D′=1881 (zero unequal pairs). The separate actual path 59→154 (G, D=55 and one multiplication carry in old columns)→605 (F, nonpalindrome)→1111 (G, actual palindrome)→2222 gives D′=202 with zero multiplication carries. Thus neither positive unequal-pair count nor positive multiplication carry count alone is a forward-invariant resource of the induced growth-to-growth map. No preserved stronger positive count, anchored packet, or exact recursive finite-root return is established. The inverse grammar alone is surjective only across the local reset relation, not the full dynamically gated growth-to-growth map.
