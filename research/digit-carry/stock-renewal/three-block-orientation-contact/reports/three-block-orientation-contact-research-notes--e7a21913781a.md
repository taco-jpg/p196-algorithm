# Three-block orientation contact and separated palindrome-payload transfer

2027-01-01. Paper proof and BigInt differential checks, not Lean-certified. No all-time witness. Original definitions are in [LychrelDigitSums.lean](../../../lean/P196/Foundations/LychrelDigitSums.lean). Read the [affine-run checkpoint](../affine-run-existence-20261231/README.md) and current results including commit 29ade731f2862be49c880485fdc7c37999e8dfda (cyclotomic three-block rank obstruction) and 30235383e336eede96c337c18bd31410f4d23c76 (long-borrow migration rigidity). This lane changes the orientation of the complemented chamber instead of trying a literal one-clock rank increase within the old chamber.

## Complete flat contact classification

Let Q=10^p, p>=1, Q/10<=A<Q, 0<=B<Q, and R_p denote padded reversal. Use the two literal geometries

    L(A,B)=A | (Q-1-B) | B,
    H(A,B)=A | (Q-1-A) | B.

All blocks have p digits, first nonzero. Ordinary reverse10 drops leading zeros but the padded positional expression is numerically identical. Put S=A+R_p(B), T=B+R_p(A), M=2Q-2-B-R_p(B). The physical low-block carry is c0=floor(T/Q), middle carry c1=floor((M+c0)/Q). Both are 0 or 1. Exact output is

    (S+c1) Q^2 + (M+c0-c1 Q) Q + (T-c0 Q).

Flat means S+c1<Q; the true width is 3p (never decreases). The true center is in the actual middle block, a single digit if p odd and no central digit if p even; no padded phantom center enters the addition.

For flat L-to-L, set delta=R_p(A)-R_p(B). Equality of the middle block with the complement of the low block gives delta=1-c0+(c0+c1-1)Q. Carry pairs 00 and 11 would require delta=1-Q and Q respectively, impossible since R_p(A)>0. Pair 10 requires delta=0, hence A=B and S=T>=Q, contradicting flatness. Pair 01 requires delta=1; incrementing R_p(B) cannot propagate through its units9, since the leading digit of A would become zero. Thus exactly A=B+Q/10 and S+1<Q. These conditions also force c0=0,c1=1 and are sufficient. The offset Q/10 is preserved.

For flat L-to-H, the middle complement condition gives Q-1+A-B+c0+c1=c1 Q. Since A>=Q/10, c1=0 is impossible. For c1=1 exactly A-B=-c0. Thus the complete two disjoint cases are
* A=B and S+1<Q (c0=0);
* B=A+1, T>=Q and S+1<Q (c0=1).
The latter conditions force c1=1 since B+R_p(B)=S+1<Q. In this latter case A ends in 9: otherwise R_p(B)=R_p(A)+Q/10, contradicting T>=Q and S+1<Q. If A ends in exactly k nines, 1<=k<p, then R_p(A)-R_p(B)=Q-11*10^(p-k-1). Therefore the new high-minus-low defect is exactly 11*10^(p-k-1). In the first case the defect is 1. Neither output is simultaneously in the L geometry. This classification does not cover nonflat outputs or other middle-block species.

## Constructive two-clock transfer, arbitrary separated payload

Choose j>=1, k>=j+1, and any integer a with 10^(j-1)<a<10^j and a not divisible by 10. Let K=10^k, J=10^j, Q=JK, p=j+k, b=R_j(a), D=11*10^(j-1). Set A=aK-1, B=aK. The original seed n=L(A,B) has width 3p, ends in zero, and is nonpalindromic. Exact reversal gives R_p(B)=b and R_p(A)=Q-J+b-10^(j-1), so the physical carries are both 1: T>=Q and S+1=aK+b<Q. The first step is

    n1 = H(X,Y), X=aK+b, Y=X-D.

Both X and Y are actual p-digit palindromes. X follows by separation. For Y, write Y=(a-1)K+(K-D+b); a-1 has j digits. The low k-digit block is the complement of D-b-1=J-1-(b-10^(j-1)). Hence its padded reversal is a*10^(k-j)-1; R_j(a-1)=b-10^(j-1). Combining the reversed blocks proves R_p(Y)=Y. Because X-Y=D>0, n1 is nonpalindromic (the reflected outer blocks are different).

Put U=X+Y=2X-D, V=2(Q-1-X). The second original clock is exactly

    n2 = U(Q^2+1)+VQ.

There are three disjoint regimes, all safe:

1. a<J/2: separation gives X<Q/2, U<Q-1, V>=Q. The canonical blocks are U+1 | V-Q | U. Palindromicity would imply U+1=R_p(U), impossible modulo 9.
2. a=J/2: the nonzero-units guard forces j=1,a=5. Here X=Q/2+5, U=Q-1,V=Q-12. Thus n2=Q^3-11Q-1, literal word 9^(2p-2)88 9^p, nonpalindromic for p>=3. A third safe clock is n3=2Q^3-11Q^2/100-11Q-2, whose leading digit is 1 and units digit 8.
3. a>J/2: separation gives U>=Q and V+1<Q. The true width is 3p+1, with blocks U | V+1 | U-Q (high block p+1 digits). Palindromicity requires equality modulo 9 of the high p+1 digits and reflected low p+1 digits, forcing (V+1) mod10 =1, since Q=1 mod9 and the units digit of V+1 is odd. It also requires units of U equal the leading digit 1. For j>=2, U is even, contradiction. For j=1, a=6..9, U units equal 1 only for a=6, but V+1 then ends in 7. Thus this growth case is safe.

This is a genuine forward chamber-orientation transfer with an independently variable gap and arbitrary prefix payload, rather than a freely chosen same-next representative. It creates two separated actual palindromic blocks with a nonzero signed defect between them. It provides two guaranteed safe clocks (three on the special middle face). It does NOT provide a regenerative return or any lower bound on eventual nontermination.

## Verification and next obligation

[audit.js](audit.js), committed in 5f6636c49338be585966f174aae8c705f857b66f: executed exact BigInt arithmetic with the same loop and assertions; 9,090 exhaustive flat classification controls (p=1,2), 49 L outputs and 48 H outputs including 8 borrow switches; 1,200 constructed payload controls, 595 lower, 5 central, 600 growth. All 2,400 constructed original transitions and all tested palindrome/width conditions passed. The special third-clock identity is a paper derivation, not part of this audit. These finite tests are regressions, not the unrestricted proof. Lean/lake unavailable in the local environment; no kernel result asserted. Serotine not used.

Decisive next obligation: use the postgrowth U | V+1 | U-Q geometry to transfer back to a chronologically admissible orientation-contact source with increasing independent stock. The low block is now shifted by Q and the true reflection split by one digit. The flat classification cannot be iterated after this contact; a new bridge is necessary. In the special sparse face, the next contact has two reflected defect positions; an exact rank-increasing transfer, not further finite survival, is needed.
