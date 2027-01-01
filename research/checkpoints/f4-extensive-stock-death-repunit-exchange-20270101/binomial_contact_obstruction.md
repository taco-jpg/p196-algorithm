# No safe increasing binomial-factor renewal at physical contact

This supersedes the open variable-k direct-repunit-exchange target in README.md in this checkpoint. Paper proof, no Lean execution. No Lychrel existence asserted.

## 1. Mirrored subtraction obstruction (all finite widths)

For a nonnegative integer B written in exactly M digits (leading zeros allowed), let D=B-rev_M(B)>0. Since D<10^M, write its M digits e_i, least significant first. Let delta_i=B_i-B_(M-1-i), so delta_i+delta_(M-1-i)=0 and -9<=delta_i<=9. Ordinary subtraction with borrow bits b_i in {0,1}, b_0=b_M=0, gives

    delta_i = e_i - 10 b_(i+1) + b_i.

Indeed recursively divide delta_i-b_i by 10 with remainder in 0..9; the quotient is 0 or -1, which is -b_(i+1). The final borrow is zero because the represented difference is nonnegative. Summing mirrored columns at j=M-1-i yields

    e_i+e_j + b_i+b_j = 10(b_(i+1)+b_(j+1)).

If every mirrored digit sum e_i+e_j<=7 (in particular if all digits of D belong to 0..3), the left side is <=9. The right side is a nonnegative multiple of 10, so all outgoing borrows vanish. With b_0=0 this forces every e_i=0, contradiction. Thus every positive reversal difference has a mirrored digit sum >=8. This holds at the true padded width, irrespective of trailing zeros of B or leading zeros of its reversal.

## 2. No safe direct increase of a minus factor to a minus factor

Let R_M=10^M-1, n=A R_M, 1<=A<=10^M. As in README.md, n'=A'R_M with A'=A+10^a-rev_a(A-1), a=digits(A-1) (0 if A=1). Suppose R_(M+k) divides n', k>=1. By gcd of repunits and A'<2*10^M, necessarily k|M and A'=Q=1+10^k+...+10^M. In particular A'>10^M and a=M (if a<M, A'<=2*10^(M-1)). Put B=A-1. Then

    B-rev_M(B)=A'-10^M-1=sum_{j=1}^{M/k-1} 10^(jk).

If k<M, the right side is positive and all digits are 0 or 1, contrary to section 1. If k=M, A'=10^M+1 and n'=R_(2M), a palindrome. Hence there is no safe direct increase of the minus exponent anywhere in its separated physical range, even at an arbitrary variable k.

## 3. No safe direct increase from a plus factor to either binomial factor

Let S_M=10^M+1, n=A S_M, 1<=A<10^M. Its true decimal word is A followed by a zero gap followed by A, hence rev(n)=rev(A) S_M (the width of A and padding are respected, including trailing zeros). The genuine successor is n'=A'S_M with A'=A+rev(A)<2*10^M. A palindromic coefficient A or A' in [1,10^M) gives an original palindromic integer.

For N=M+k, k>=1, let g=gcd(M,k). Standard integer binomial gcd identities:
- gcd(S_M,S_N)=10^g+1 if M/g and N/g both odd, otherwise 1;
- gcd(S_M,R_N)=10^g+1 if M/g odd and N/g even, otherwise 1.

They follow by writing 10^g as x, using coprime exponents and Bezout; a common divisor is odd, so x^u= -1 and x^v= +/-1 imply x is 1 or -1 modulo it, with inconsistent parity forcing divisor 1. The corresponding 10^g+1 divides both when the stated parity holds.

If gcd=1, the necessary quotient S_N or R_N exceeds 2*10^M. If gcd=10^g+1 with g<k, the necessary quotient >=(10^(M+k)-1)/(10^g+1)>2*10^M. Thus g=k is necessary. But this makes M/k and N/k consecutive, so S_M to S_N is impossible.

For S_M to R_N, g=k and r=M/k odd are necessary. Put Q=R_N/(10^k+1). In base 10^k,

    Q = (10^k-1) * (1+10^(2k)+...+10^((r-1)k)).

Its ordinary M-digit word is alternating blocks of k nines and k zeros, starting and ending in k nines. It is palindromic and lies between 0.9*10^M and 10^M (inclusive at lower bound). Since 3Q>2*10^M, A'=Q or 2Q are the only possibilities. If A'=Q, n' is palindromic. If A'=2Q, A must have M digits: a shorter A cannot yield A'>=1.8*10^M. The raw coefficient word of A+rev(A) is symmetric with coefficients 0..18. The word of 2Q represented without carry as twice the digits of Q is also symmetric of length M. The fixed-width injectivity theorem in README.md forces equality of these two raw words. Therefore every mirrored digit sum of A is either 0 or 18, forcing both digits respectively 0 or 9. Thus A=Q, so n itself is palindromic.

Conclusion for a valid plus-factor state: no genuine step can safely acquire any strictly larger binomial factor 10^(M+k)+/-1. The final minus-to-plus case is also excluded in section 5 below. This does not exclude an orbit which leaves the factor ranges and later acquires a new factor after unrestricted dynamics, a decreasing-scale change, or a genuinely multivariate denominator/factorization.

For a concrete exchange with a palindromic source, 9009=91*(10^2-1) -> 18018=18*(10^3+1) -> 99099=99*(10^3+1), which is a palindrome. (General k=1 minus-to-plus example behaves analogously.) This is an illustrative exact integer transition, not an existence claim.

## 4. Lean status

The companion isolated MirroredBorrowDraft.lean states the all-width local balance implication with only natural arithmetic. It is a source draft, not compiled or imported into the active project. Full bridge from original digit subtraction and the binomial gcd and fixed-width injectivity lemmas remains unformalized. No sorry/admit/native_decide is used.

Next viable analytical direction: genuinely multivariate Laurent factors where no single binomial factor must survive the contact; or unbounded-time stock replacement with growth and true center accounted for. The direct two-binomial increasing-factor route is closed, not decimal Lychrel existence.


## 5. Final case: minus to plus is also necessarily unsafe

Let n=A R_M, 1<=A<=10^M, n'=A'R_M as above. Suppose S_(M+k) divides n', k>=1. The mixed-sign gcd formula and the same quotient bound force k|M and r=M/k even. Put

    Q = (10^(M+k)+1)/(10^k+1)
      = 10^M - 10^(M-k) + ... - 10^k + 1.

Here 0.9*10^M <= Q <10^M, so A'=Q or 2Q. Put B0=Q-1. Its ordinary M-digit word is alternating k nines and k zeros, starting with nines and ending with zeros. Thus rev_M(B0)=R_M-B0 and Q R_M is a palindrome: its two M-digit halves are B0 and the complement of B0, which is exactly the reversal of B0.

If A'=Q, the successor is palindromic. If A'=2Q, this is a crossing and a=M, so with B=A-1,

    B-rev_M(B)=2Q-10^M-1=B0-rev_M(B0).

The signed mirrored digit differences delta_i of B and B0 must be identical. Proof: their difference polynomial D has coefficients of absolute value <=18 and is anti-reciprocal at fixed length M, D(x)=-x^(M-1)D(1/x). If D(10)=0 and D is nonzero, as in the symmetric proof D is an integer multiple of primitive 10x^2-101x+10; a maximum coefficient of the quotient forces a coefficient of D of magnitude >=81, contradiction. Every signed mirrored digit difference of B0 is +9 or -9, so these equalities force every digit of B itself to equal B0. Therefore A=Q and the source n is palindromic.

FINAL THEOREM: for either sign, if n=A(10^M+/-1) is in its valid physical coefficient range (1<=A<=10^M for minus, 1<=A<10^M for plus) and both n and its genuine reverse-add successor are nonpalindromic, the successor cannot be divisible by 10^N+/-1 for any N>M. This is a one-step all-width obstruction to all four direct binomial factor transfers. It is not an obstruction to later reentry after unrestricted intermediate dynamics or to other factor types.
