# General adjacent-width alias chronological descent (agent 1043, 2027-01-01)

Status: exact arithmetic and executable coefficient checks; NOT Lean-verified, NOT DecimalLychrelExistence. The current runtime has no Lean binary and GitHub DNS is unavailable from the calculation container. No new proof is claimed accepted by the strict kernel.

Let W be the original n + reverse10(n). For every k>=0, the decimal words
x_k = (1221)^k 1221977887780221 (1221)^k
y_k = 1 (2112)^k 211088877889111 (2211)^k 1
are genuine nonpalindromic adjacent-width alias targets, with
W^5(x_k)=W^3(y_k)=9 (2937)^k 29198062708019 (3729)^k 28.
Here concatenation is decimal word concatenation, not multiplication.

The short G and long F parents respectively are:
x: (9990)^k 999977790000222 (0222)^k
   (1221)^k 1220999987790000 (0000)^k
y: (9999)^k 9999888700001112 (2112)^k
   1 (1912)^k 1909979880900200 (0200)^k

All parents, both trajectories, and their common endpoint are nonpalindromes. Widths of x and y are 16+8k and 17+8k. Parents have widths 15+8k,16+8k and 16+8k,17+8k. Clocks are FFFGF and FFF, respectively. Thus if finite first palindrome hit times exist, tau(x_k)=tau(y_k)+2. The immediate meeting parents at the final clock have equal width; the two starting integers have distinct widths and each is independently an actual cross-width collision target. This distinction is essential.

## Exact all-k check

In family_certificate.py, each row (A,P,B,Q,C) encodes A P^k B Q^k C with four-digit P,Q (leading zeros in blocks retained). Let T=10000^k, D=9999, w=10^(|B|+|C|), v=10^|C|; use lower-case letters for the integer values of the corresponding blocks, empty block value zero. D times the row's value is

    (D*a*w+p*w)T^2 + (D*b*v+q*v-p*w)T + D*c-q*v.

Reversal reverses each block and their order, exactly, including zeros. Every step follows by matching the three integer coefficients of a row plus its reversal to the next row. Canonical leading digits and lengths are fixed by the table for every k, including k=0. For every row and both parents, the coefficient triple of D*(N-reverse(N)), rewritten in U=T-1, has a strictly signed constant and same weak sign for the remaining coefficients. Hence every integer is nonpalindromic for all k>=0. This checks actual decimal integers, with all carries and true centers implicitly enforced by exact arithmetic, not finite-width simulation.

Executed: python family_certificate.py
X clock FFFGF base widths [16, 16, 16, 16, 17, 17]
Y clock FFF base widths [17, 17, 17, 17]
X alias parent base widths [15, 16]
Y alias parent base widths [16, 17]
PASS: all repetition counts, exact coefficient identities and nonpalindrome signs
No all-time closure; not an existence proof.

## General alias language method

The productive equality came from the full adjacent-width alias language, not an assumed A/B insertion cycle. Fold a target into letters 10*low+high, with a center letter 100+d for odd width. An inverse raw pair with actual digit pair (l,h), lower incoming carry a and upper outgoing carry b has unique possible interior carries c,e from
    10*c+e=h+10*b-l+a,
    q=l+10*c-a,
where c,e in {0,1} and 0<=q<=18. Long F inverse starts at (a,b)=(0,0); short G inverse starts at (0,1) and compares previous low digit with next high digit after skipping the leading overflow 1. Close even widths by equality of remaining carry ports, odd widths by checking the even raw center in [0,18]. Initial target pair is (1,1). Require a genuine digit mismatch to exclude palindrome targets. These conditions suffice: split each symmetric raw coefficient into two digits summing to q, choose the high outer digit positive, and halve any even center. This reconstructs an actual positive source at each width.

The resulting minimized nonpal target DFA has 18 states including the odd-center accept sink. Its exact forward image transducer uses incoming lower and outgoing upper carries, and saves the preceding upper digit on G. At the terminal, an even source produces one extra center on G, and an odd source emits its center plus saved upper digit as a pair on G. Safety is checked on every output word. The reverse preimage composition processes the same exact columns and flushes true centers at every clock; no width bound is imposed.

Exploratory exact regular-language closure computation: the sole safe prefix through nine clocks is FFFGFGFGF. The nonempty unequal-time image intersections among these prefixes were (5,3), (6,4), (7,5), (8,6), (9,3), (9,7). Restricting the source language to inputs with some such productive meeting gave a 799-state union. Applying the same mixed descent test again gave the empty language for each of those six clock pairs. Thus the demonstrated first descent cannot be iterated using just these six relations; no inference is made about later clocks, other classes, or positive palindrome budgets. This computational obstruction is not Lean-verified. An attempt at longer clocks encountered state growth; no arbitrary width scan or all-time inference is claimed.

Next mathematical obligation: construct a recurrent domain for a more general exact unequal-clock relation, or find a new productive meeting from the target side back into a descent domain. A one-edge unbounded family, even with exact width-changing aliases, is insufficient.
