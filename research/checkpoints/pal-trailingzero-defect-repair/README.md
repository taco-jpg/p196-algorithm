# Actual two-macro repair of a skewed pal trailing-zero FG state

This is a cofinal finite bridge, **not** a forward recurrent family or a Lychrel seed proof. It extends the pal trailing-zero FG construction: a palindromic quotient can lose its pal alias at one growth, yet recover one after the following complete actual FG macro, with the true center included.

For every integer (s\ge 2), write (P_s=\texttt{845544519}\,8^s\,\texttt{915445548}), a literal palindrome, and take (n_0=10P_s). Let (e=s-2\ge0). Here (d^j) in a word denotes j repeated copies of the single digit d (empty if j=0). The five actual literal rows are:

| t | prefix | uniform stock | suffix |
|---|---|---|---|
| 0 | 845544519 | 8^(e+2) | 9154455480 |
| 1 | 9300989718 | 7^(e+1) | 8069901028 |
| 2 | 17502089327 | 5^(e+1) | 6249791067 |
| 3 | 93521883593 | 1^e | 28647811638 |
| 4 | 177133758275 | 2^e | 68186624177 |

All leading digits are nonzero, widths follow the true calendar F,G,F,G (0,1,0,1), and every row is non-palindromic by its unequal first and last digits. In particular both parities and every true middle digit are included. The pal quotient
$
Q_s=\texttt{86232767285}\,2^{s-2}\,\texttt{58276723268}
$
has (10Q_s) of the same width as row 4, and the genuine full raw digit-sum words of these two numbers are equal. This is a same-next alias, **not** literal equality of row 4 with (10Q_s).

## Exact all-width arithmetic verification

Set (X=10^e). A word given by fixed digit strings A and B (B may have leading zeros), body digit d and body count (e+k) has the integer identity
$
9[A\,d^{e+k}\,B]=(9A+d)10^{k+|B|}X+9B-d10^{|B|}.
$
Reverse the full padded digit word by swapping and reversing A and B; the body is unchanged. A leading zero in this reversed string is harmless for its numerical value. The checker verifies the **five coefficient identities**: the four listed original reverse-add transitions, and equality of the next numerical image of row 4 and (10Q_s). These are polynomial identities in X, not extrapolations from samples.

For completeness let (U) denote the full mirrored digit sums, in units-to-high order (it is palindromic). The raw word of row 1 is
$
A_1\,14^{e+1}\,\operatorname{rev}A_1,\quad
A_1=(17,5,0,1,9,17,18,13,1,16),
$
where repetition now means repeated raw sums. Its outgoing carry bits D, starting from the true input carry 0, are not palindromic: the only skew is at index 4 and its reflected index. The raw word of row 3 is
$
A_3\,2^e\,\operatorname{rev}A_3,\quad
A_3=(17,6,11,3,2,16,15,7,11,17,5),
$
which has no 9. Therefore its outgoing carry profile is threshold-only and palindromic, and subtracting (9D) from this word gives precisely (Q_s).

The raw word of row 4 and of (10Q_s) is the same fixed cap
$
C=(8,14,8,5,5,9,13,13,9,10,13)
$
followed by the middle word [10] if (e=0), or ([7]4^{e-1}[7]) if (e\ge1), then the reflected C. These formulas follow by adding the literal strings to their own reversal position by position. They give the exact middle sum when odd (twice the actual central digit), and the full even-axis case as well. Thus the coalescence is also genuine same-folded-state equality, not a relaxed boundary match.

## Pal alias criterion and exact local defect role

Consider an arbitrary actual growth step with symmetric raw-sum polynomial (U(x)) of length m and physical outgoing carry polynomial (D(x)) of length m. The normalized result of width (m+1) is (V=U+(x-10)D). Use star for reversal of length m on U,D and a separate reversal of length (m+1) on V. Then
$
V+V^{*}=(1+x)U+(x-10)D+(1-10x)D^*.
$
A palindromic quotient (Q) with (10Q) having the same raw sums must satisfy
$
(1+x)Q=V+V^{*},\qquad Q=U-9D^*+(x-10)H,\quad (1+x)H=D-D^*.
$
If D is palindromic this gives (Q=U-9D), a palindrome with legal digits. Conversely at the first nonzero carry skew index i, the formal quotient H has (H_i=D_i-D_i^*=\pm1) and earlier coefficients zero. A skew can occur only at (U_i=9), since strict cells fix carries. Then (Q_i) is -1 or 10, an illegal digit. Thus carry palindromicity is necessary as well as sufficient for this pal alias (provided the leading digit of Q is positive, as it is in the head8 family).

This failure has a genuine nonpal repair interpretation. The signed digit vector
$
S=U+D-10D^*=Z+E,\qquad Z=U-9D^*,\ E=D-D^*
$
satisfies (xS+S^*=V+V^*). Here Z has legal digits. For an endpoint sum (U_0=U_{m-1}>9), the lead is already legal and the remaining freedom is exactly paired index shifts at (i+j=m-2). The required change in the sum of those two Z digits is (E_i+E_j=E_i-E_{i+1}). On a skewed raw9 interval E is constant (+1) or (-1), and strict cells have E=0; opposite nonzero intervals cannot be directly adjacent. Thus the changes are only unit corrections at interval boundaries. They are realizable by changing one of the two legal digits: the true pair sum is in [0,18], so a +1 change has at least one non-9 digit available, and a -1 change has at least one nonzero digit. At a self-paired center E at the two adjacent mirrored indices must be zero, so no half-integral change is demanded. This yields an exact nonpal representative (10Q) even when the palindrome representative fails, with complementary 0/9 zones and unit boundary repairs.

For an internal mismatched raw9 run (U_i=9) for (a\le i\le b), with (U_{a-1}=L<9) and (U_{b+1}=R>9), the growth raw image has (q_a=10+L), (q_{a+1},\ldots,q_b=9), and (q_{b+1}=R-10). This is obtained directly from the above full raw polynomial identity. A single skewed cell has no interior stock left after this growth; the worked family realizes its actual repair by the next F,G. The opposite orientation follows analogously.

## Scope

The bridge transfers from (P_s) to a different pal quotient (Q_s) after four actual clocks (the first pal-alias macro failed, not the actual forward trajectory). The uniform pal stock changes from 8 to 2, and loses two digits while the fixed caps grow; it does not replenish the consumed stock or close an all-time recurrence. A subsequent single FG of a suitable representative encounters a skew again, so no immediate three-macro renewal has been established. The mathematical proof is the displayed exact identities and original digit-word checks, independently replayable with the standalone JS. This packet is not a Lean kernel certificate.
