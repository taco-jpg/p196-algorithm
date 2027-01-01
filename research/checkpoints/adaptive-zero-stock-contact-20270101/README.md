# Adaptive zero-stock cuts, exact mixed predecessor grammar, and safe passage through low-only overflow

2027-01-01. Unrestricted paper identities and executable differential regressions; no Lean kernel run and no Lychrel existence witness. Read current main [original foundations](../../../lean/P196/Foundations/LychrelDigitSums.lean), [affine-run checkpoint](../affine-run-existence-20261231/README.md), [prior zero-gap checkpoint](../zero-gap-cap-contact-renewal-20270101/README.md), and recent main commit summaries (including 691250f7b9d2ffb45b295274141bddab30581804 and d35c58a15d09f34f18500199c1b4a228e2fca413). The original definitions are unchanged.

## 1. Exact adaptive cut, including the genuine simultaneous-contact face

Use padded reversal R_w on w digits. The positive actual integer is A | 0^r | M | 0^r | B, where h is the equal cap width, 10^(h-1)<=A<10^h, 0<=B<10^h, 0<M<10^m, r>=1. The middle is normalized: its two endpoint digits are not both zero. Set H=10^h, J=10^m, P=A+R_h(B), S=B+R_h(A), T=M+R_m(M). The exact integer step is

    P*10^(h+2r+m) + T*10^(h+r) + S.

Define g=floor(P/H), l=floor(S/H), b=floor(T/J), all binary. Since r>=1 the true decimal growth flag is g. Instead of fixing the cut on a low-only overflow, take

    a=max(g,l), d=a+max(0,b-g).

For r>=d the exact tuple is

    A'=P*10^(a-g), B'=S, h'=h+a,
    M'=T*10^(d-a), m'=m+g-2a+2d, r'=r-d.

This uses equal cap width even when a=1,g=0. Direct substitution shows every positional exponent agrees: the high term's exponent plus a-g equals h+2r+m, the middle's exponent plus d-a equals h+r, and the low term is S. The cap bounds follow from a>=g,l and the leading digit of P. The middle fits since d>=a+b-g. The actual output width is 2h+2r+m+g. If b=1 the padded M' starts with 1; if b=0, the source middle endpoint sum is between 1 and 9 (a sum >=10 would force b=1), so T ends with a nonzero digit and d=a. Thus M' is normalized. This handles both true center parities without a virtual digit.

The only case r<d is r=1,g=0,l=b=1. Its exact contact tuple is

    A'=10P+1, B'=S, h'=h+1,
    M'=T-J, m'=m, r'=0.

Indeed T=J+(T-J), and the extra 1 is absorbed at the units position of the extended high cap. This includes a zero middle, which is allowed on the contact face. Here g=0 and the width is unchanged. All caps and the padded middle fit. If r=d the regular formula gives a distinct exact zero-reserve face.

In particular the low-only overflow classified as immediate contact at a fixed cut in the preceding checkpoint need not exhaust the geometric reserve: moving the cut one digit into both caps absorbs that carry. For r>=3 it leaves positive reserve even if the middle also overflows.

## 2. Exhaustion even with cap release

Allow additionally any re-cut within the common zero border, including shrinking a cap pair when the last digit of A and padded first digit of B are both zero. Such a re-cut preserves K=h+r and the numerical value of B. During the regular adaptive clock K'=K+a-d<=K, while B'=S=B+R_h(A)>B. This remains true after any such re-cut because only leading zeros of B are removed or appended. Hence for every sequence of these adaptive clocks and re-cuts starting with finite K0, B is strictly increasing but B<10^K0. It cannot remain in the separated chamber indefinitely. In particular recycling a reserve by merely releasing matching cap zeros, without a genuine contact changing the low block arithmetic, cannot supply all-time closure. This argument needs neither cap equality nor monotonicity of A after re-cutting.

## 3. Complete local flat inverse grammar for a 9 stock

For a reflected source coefficient q in 0..18, let l,k be incoming low/high carries at that pair, and u=floor((q+l)/10), v=floor((q+k)/10). The outer boundary state is (l,v), inner state (u,k). The resulting reflected coefficient is (q+l)%10+(q+k)%10. It equals 9 only when q=4,9,14 and l+k=1: use 2q+l+k-10(u+v)=9 and then check carries. The exact six edges are

    00 --4--> 01 --14--> 11 --14--> 10 --4--> 00
    01 --9--> 01
    10 --9--> 10.

This is the complete same-width local inverse grammar, not a growth inverse. It includes the independent alternating precursor cycle, with arbitrarily many q=9 loops at either mixed carry state.

For any nonempty word q in the regular language (9 | 14 14 9* 4 4)*, start and finish its folded border in state 01. Set the true central digit to 9, so incoming low carry 0 gives center output 8 and outgoing high carry 1, as required. Choose actual cap digits 45 and 00, and realize q using left digit min(q,9), right digit q-min(q,9) in reverse order. The low cap raw sum is 54, carry 0; high raw sum 45 plus the middle carry 1 gives 46. Thus the first original step has caps 46,54, all middle outer reflected coefficients 9, center 8, and no growth. At the second clock the low cap sum is 54+64=118, the high raw sum is 46+45=91. Carry 1 passes through the entire lower 9 border, center 8 gives 17, and carry 1 passes through the upper 9 border. The exact result is

    92 | 0^r | 7 | 0^r | 18

where r=length(q), arbitrary positive. Both intermediate carries and the true center are fixed. All three physical integers are nonpalindromic by comparing cap A to R_h(B): 45 != 00, 46 != 45, 92 != 81. For example the subfamily q=(14 14 4 4)^k has literal source

    45 | (9944)^k | 9 | (0055)^k | 00

and exact first output

    46 | (5445)^k | 8 | (5445)^k | 54.

This birth is genuinely ancestral, with mixed arbitrary precursor words, not a chosen representative at the output. Unlike the prior 19/20 birth, its cap dynamics avoid synchronization through the following specified safe calendar.

## 4. Exact disjoint reserve regimes and survival through old contact

Starting at the birth row, use t=0 there (two original clocks after the seed). Let D_t be cumulative debit d. The following exact cap/payload table follows by substituting the adaptive recurrence, independent of initial r when all earlier debits fit. Each line satisfies A != R_h(B). All values are actual padded-width blocks.

    t A B h M m D_t
    0 92 18 2 7 1 0
    1 173 47 3 14 2 1
    2 913 418 3 55 2 1
    3 1727 737 4 110 3 2
    4 9097 8008 4 121 3 2
    5 17105 15917 5 242 4 3
    6 89056 66088 5 2662 4 3
    7 177122 131186 6 5324 5 4
    8 858253 352957 6 47674 5 4
    9 1617506 705815 7 95348 6 5
    10 6802576 6762976 7 938938 6 5
    11 13595252 13515062 8 1778777 7 6
    12 39646783 38774593 8 9557548 7 6
    13 79194566 77539286 8 180151070 9 7
    14 147488143 144088483 9 250302151 10 8
    15 532368584 485973224 9 1762332671 10 8
    16 954748168 971836459 9 3524665342 10 8
    17 1909386347 1833683918 10 5960329595 11 9
    18 10103249728 9270523009 11 65552636545 12 10
    19 100135757018 92064753110 12 611188892105 13 11
    20 111493217308 902822284111 12 5624177703265 13 11
    21 2229754455170 1706534678222 13 112472554175300 15 13

For initial stock r=1,...,11, the first zero-reserve faces are respectively at t=1,3,5,7,9,11,13,14,17,18,19, with the table values. These are eleven disjoint singleton regimes.

For r=12, the clock t=20->21 has g=0,l=b=1 and r-D20=1, so the simultaneous-contact formula applies exactly:

    2229754455171 | 1247255417530 | 1706534678222.

This integer is nonpalindromic by cap mismatch. For r=13 the regular last line gives the distinct exact contact face with r'=0. For every r>=14 the last line retains positive reserve r-13 and is safe. In fact for every r>=13 the two-step ancestral birth followed by these 21 clocks has no palindrome, including both endpoint seeds and the genuine old low-only overflow. No bounded scan of original seeds is the basis of these statements: the finite table proves the same transitions for every parameter in the corresponding exact regimes via the algebraic identity.

## Verification and next obligation

[audit.py](audit.py), commit 8a813a46ad5b51494053858c570ff06065dab46c, was executed in local Python 3:
- complete local q'=9 carry edge enumeration;
- 29,795 adaptive integer controls across all eight carry triples, including 324 simultaneous-contact controls;
- 2,000 original integer transitions for 1,000 mixed grammar inputs;
- 4,086 original integer transitions for the calendar and disjoint contact faces, checking exact width and nonpalindromicity.
These are finite regressions, not an all-time certificate. No Lean or lake executable was present; no Lean 4.19 kernel claim. Serotine not used.

The next decisive obligation is now a genuine contact that resets the monotone low-cap resource, with changed exterior or payload geometry, and returns to a safe family at larger effective K. Low-only overflow by itself is not sufficient: it may merely move the cut, and the monotone B theorem excludes any closed cycle obtained only by adaptive isolation and cap-zero release. The mixed predecessor grammar supplies a precise target for a regenerative return; its existence is not established.
