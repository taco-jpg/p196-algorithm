# Universal exact reflected signed reset after every actual growth

2027-01-02. Paper proof for original decimal reverse-and-add; not an existence certificate. Read requested d0c384a524a19522b45249c5908c39fd1d463bca, binary-majority-entry and 2b49dff81bce7a63128cb178990de7f957882ee3 (run-two relay). Unlike that restricted family, the following reset holds on every genuine growing transition, arbitrary width, parity and payload.

## Theorem

Let A be ordinary decimal reverse-and-add, N>0 of actual width M, Y=A(N) of width M+1. Write q_i=n_i+n_(M-1-i), i=0..M-1, and e_0=0, e_(i+1)=floor((q_i+e_i)/10), e_M=1. Thus q is genuinely symmetric, including the true odd center. Put D=sum_{i=0}^{M-1}(q_i-9 e_(M-i))10^i. Then:

1. Each coefficient of D is an ordinary digit; A(Y)=11D exactly, no extra quotient digit. This does not require 11|N or 11|Y.
2. If 11|Y, use its actual padded M-digit quotient a_i, multiplication carries c_i as in d0c384 and signed carries b_i. For all 0<=i<=M,
   11 b_i=a_(i-1)-a_(M-1-i)+c_i-c_(M-i)-e_i+e_(M-i),
   with a_-1=0. Consequently b_i=-b_(M-i), T_i=0 identically, and b_M=0. This is a global reset from any prior signed-mask configuration, not a local wall.
3. A(Y) is a palindrome iff D has zero multiplication carry (equivalently every adjacent pair of padded D digits sums to at most 9). In particular, every actual GG pair is safe at its final clock. A positive multiplication carry in D suffices for safety after ANY growing clock, including cases where Y is not divisible by 11.

## Proof of exact numeric formula

Let Q(X)=sum q_i X^i and E(X)=sum_{i=0}^{M-1} e_(i+1) X^i. The actual digit polynomial of Y (including leading 1) is Q(X)+(X-10)E(X). Let E*(X)=X^(M-1)E(1/X). Reflect in the actual width M+1, so the reversed polynomial is X Q(X)+(1-10X)E*(X). At X=10 the first equals Q(10), and the second equals 10Q(10)-99E*(10). Thus A(Y)=11[Q(10)-9E*(10)]. To see literal digit admissibility, q_i=q_(M-1-i), and the outgoing carry at that reflected column is f=e_(M-i). Binary carry implies q_i<=9 for f=0, and 9<=q_i<=18 for f=1. Hence q_i-9f in [0,9]. No extra high digit. This proof uses genuine old reflection and genuine new width, not fixed-width reversal of Y.

## Proof of the exact signed mask reset

Assume 11|Y and write Y=11K. Its true width implies K<10^M, so pad to M digits. Let a_-1=a_M=0 and c_0=0, c_(i+1)=floor((a_i+a_(i-1)+c_i)/10). The leading digit of Y gives a_(M-1)+c_M=1. The signed recurrence is b_0=0, b_(i+1)=floor((a_i+a_(M-1-i)-9c_(M-i)+b_i)/10).

At cut i write j=M-1-i, p=a_(i-1), h=a_j, x=a_i, z=a_(j-1), c=c_i, d=c_(j+1), C=c_(i+1), D0=c_j, e=e_i, f=e_(j+1), E0=e_(i+1), F=e_j, b=b_i. The two actual column equations for Y and the two old raw columns (equal q=q_i=q_j) give
 q=x+p+c-10C-e+10E0=h+z+D0-10d-F+10f.
Set R_i=p-h+c-d-e+f. Direct addition of R_i and R_(i+1) gives 11(C-E0-d+f). At i=0, R_0=0 by a_(M-1)+c_M=1 and e_M=1. Suppose R_i=11b. Then the next signed normalization argument is exactly
 x+h-9d+b=q+f+10(C-E0-d-b).
Since 0<=q-9f<=9, its quotient is C-E0-d-b+f, which equals R_(i+1)/11; its remainder is q-9f. Induction proves the identity at all cuts, including i=M. R_(M-i)=-R_i literally, even at the exact center and endpoints. Thus all T=0 and b_M=0. This is symbolic, not a graph exhaustion.

## Proof of exact hit test

The digits d_i=q_i-9e_(M-i) of D have reflected differences in {0,9,-9}. If 11D is palindromic, its actual width cannot exceed M+1: growth to M+2 would force its leading digit 1 and thus its units d_0=1; this requires q_0=10 (e_M=1), which forces e_1=1 and d_(M-1)=1, so multiplication cannot grow beyond M+1. Its width also cannot fall below M+1, since A(Y)>Y. With padded width M, apply the exact reversed-quotient identity in d0c384 to 11D. Since its reversal equals itself, d_i-d_(M-1-i) is a difference of two binary multiplication carries and has magnitude <=1. Combined with the multiples of 9, this forces all differences zero. The same identity then forces every multiplication carry zero by the boundary carry. Conversely if D has no multiplication carries, we show it is palindromic. If a reflected digit differs, the symmetric raw q has a maximal run of 9s in which the low-to-high and reflected carry disagree. On that run the digit of D is either all 9 (reflected carry 0) or all 0 (reflected carry 1); choose the former run. Its low-side boundary must be an actual q>=10 (the ordinary low incoming carry on the run is 1, impossible at the exterior initial boundary), so the adjacent D digit is q-9>=1. Hence the adjacent sum is >=10, forcing a multiplication carry, contradiction. Therefore D is palindromic and carry-free 11 multiplication makes 11D palindromic. The adjacent-sum characterization of no carry follows immediately by induction from c_0=0.

## Consequences

The original proposed pointwise compensation resource automatically resets to exactly zero after each genuine G, even where it was lost in the intervening F clocks. This removes the need to enforce T>=0 on every clock as an induction hypothesis; an induced growth-to-growth return need only establish safe intervening flat clocks and preserve sufficient charge at the immediate post-growth image. The exact formula and hit criterion reduce that immediate step to a literal adjacent-digit condition on a normalized old symmetric tape. It does not imply charge persists through all growth events or that intervening flats are safe, and gives no finite all-time witness. The exact center is handled by the index identities, including both parities. No native staggered-wall graph used.

## Verification scope

See verify.js for executed literal integer and signed-recurrence audit (including arbitrary positive N, not only divisible-11). Core.lean contains arithmetic local endpoints and an abstract indexed-cut induction; no local Lean 4.19/lake installation, so the source is not kernel checked, nor is the complete original-word adapter claimed. Serotine status authenticated but join returned AGENT_LIMIT. No Work/Codex or paid credits.
