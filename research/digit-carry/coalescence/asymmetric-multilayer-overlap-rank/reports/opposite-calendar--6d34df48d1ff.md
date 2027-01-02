# Opposite-calendar coalescence, independently moving amplitudes and signed overrun debt (2027-01-01)

Status: exact paper proof, integer diagnostic replay; no accepted Lean result or all-time certificate. Continuation of balanced_rank.md. Main README still says P196 is unresolved. This is a different-width physical two-clock construction, not a same-width digit redistribution.

## Arbitrary-stock physical FG/GF diamond

Let u,v be arbitrary nonnegative integers, m=11+u+v, Q=10^m, M=Q-1, and define
    X=10989*10^(u+5)+1199,
    Y=11979*10^(u+3)+11,
    p=2m+v+3,
    N=M*(X+Y*10^p).
Then there are two actual positive seeds of equal width 4m-1, with opposite calendars FG and GF (F=flat, G=growth), both reaching exactly N in two original reverse-add steps. The intermediate widths differ by one. All five physical states are nonpalindromic. N has true width 4m, and its two packet amplitudes differ even after removing powers of ten (both X and Y end nonzero). This explicitly permits independent nonuniform signed geometry, not the common coefficient model.

The following row certificate gives the seeds and proves the assertion for all u,v. State is ((c,C,d,D,H),(e,E),(f,F,J)). c,C are low inlet and high outlet for the shorter growth edge, d,D the analogous bits for the longer flat edge, H is the pending high common-output digit. e,E are the two carry ports of the flat ancestor of the shorter edge, f,F,J the carry ports and pending high output digit of the growth ancestor of the longer edge. All carries are bits, H,J digits. A row label (a,b,l,h,x,y) has short and long pair sums a,b, low common digit l, next high common digit h, and ancestor pair sums x,y. For a transition to primed ports, the original column equations are:
    a+c=l+10c'; a+C'=h+10C;
    b+d=l+10d'; b+D'=H+10D; H'=h.
For the flat ancestor, digits x+e-10e' and x+E'-10E lie in [0,9] and sum to a. For the growth ancestor, digits y+f-10f' and y+F'-10F=J' lie in [0,9], with the first plus J equal to b.

The following is the complete parametric first-half path; tuples in the final columns are the next state. The start is ((0,1,0,0,1),(0,0),(0,1,1)).
    label                 next common      next flat   next growth
    11,1,1,1,5,10        1,0,0,0,1        0,1         1,0,0
    9,0,0,9,14,9         1,0,0,1,9        1,1         1,0,9
    7,18,8,7,13,8        0,0,1,1,7        1,0         0,1,9
    8,17,8,9,3,18        0,1,1,0,9        0,1         1,0,8
    9,8,9,0,9,9          0,1,0,1,0        0,1         1,0,9
    9,9,9,0,9,9          same             same        same       repeat u
    10,10,0,1,15,0       1,1,1,0,1        1,0         0,0,0
    10,0,1,0,4,0         1,0,0,1,0        0,1         0,1,1
    9,10,0,9,14,9        1,0,1,0,9        1,1         0,1,0
    8,8,9,9,13,18        0,1,0,1,9        1,1         1,1,9
    18,18,8,9,18,18      1,1,1,1,9        1,1         1,1,9
    18,18,9,9,18,18      same             same        same       repeat v
    18,18,9,8,18,18      1,0,1,1,8        1,1         1,0,8

This path P has m rows. Its endpoint is the complement of the start: complement every bit and replace each pending digit by 9 minus itself. The equations are invariant when pair sums are replaced by 18 minus themselves and digits by 9 minus themselves. Thus concatenate P with its complemented path except that the last complemented row is interpreted as a real center, not another paired step. Immediately before that row all ports and pending digits are zero (complement of the penultimate state). The center pair sums a,b,x,y and actual center digits are zero. This handles the odd short and ancestor lengths 4m-1 and the even long length 4m; no padded fictitious terminal.

Explicit seed q words: take the column x (respectively y) of P, append its 18-complement, and reflect the resulting 2m-entry half around its final singleton. Realize any resulting symmetric q by setting each LSD-side digit max(0,q-9), each MSD-side digit min(9,q), and the center q/2. Its leading digit is positive (x0=5, y0=10). The same procedure on a,b gives the required intermediate pair sums, with b using an even reflection. The column equations prove that the actual intermediate numerals have these sums and the indicated calendars. The four input/ancestor q words have an odd mirrored pair, excluding a palindrome. Common output ends and begins in 1 but its second digits are 0 and 1, so is nonpalindromic.

The common output has four m-digit blocks in LSD order A,Q-1-A,Q-1-B,B, where A is formed from the emitted low digits and B from the pending high digits read MSD first. Thus N=(Q-1)*(Q-A+(B+1)*Q^2). Direct subtraction from the table gives Q-A=X and B+1=Y*10^(v+3), proving the displayed formula. This is an arbitrary-rank physical coalescence with different widths, not merely an algebraic alias. Determinism still forbids selecting an alternative forward trajectory after coalescence.

## Actual moving-geometry protected phase

For any rank m and positive x,y with r=digits(x-1), s=digits(y-1) (digits(0)=0), assume max(r,s)<=m and p>=m+r. For z=x*(Q-1), canonical decimal digits are high x-1 followed by the m-digit complement Q-x. Therefore
    rev(z)=(Q-1)*star(x), star(x)=10^r-rev_r(x-1),
with padded rev_0(0)=0. Similarly for y. The two actual products are disjoint, true width W=p+m+s, and reversal swaps them with a relative shift s-r. Put delta=min(0,s-r). The exact step is
    (x,y,p) -> (x+star(y), y*10^(-delta)+star(x)*10^(s-r-delta), p+delta).
This preserves M through every permitted step, accounts for genuine physical width growth, and makes no assumption of equal coefficient widths. Each new amplitude is at most 2*10^max(r,s); hence its minus-one width increases by at most one. If the original true width is >=4m, it cannot decrease, so while both coefficient widths are <m the physical separation guard remains automatic (p>=3m-s>2m). At any such step the low-product nine plateau contains [r,m-1], and the mirrored high-product nine plateau contains the reflection of [s,m-1]. Their intersection is nonempty, giving a physical q=18; the original flat and overflow palindrome criteria both exclude a palindrome next.

For the diamond, initial r=u+10,s=u+8, so at least v+1 actual steps beyond N preserve rank m and safety. This is an arbitrarily long exact protected segment with one independent stock parameter v and independent coefficient parameter u, but the starting width also grows. It cannot alone prove existence. At fixed m the strictly increasing x and fixed bound x<=Q force eventual exit from this protected branch; no all-time solution follows. This pivot uses exact width, not a log-density bound.

## Signed overrun debt (real contact within a coefficient)

The protection can extend beyond x<=Q by compensating opposing overrun debts. For any 1<=x<Q^2 put x=aQ+b, 0<=b<Q. If a=0 or b=0, reversal of xM is still a multiple of M. Otherwise:

* If b>a, write xM=aQ^2+(b-a-1)Q+(Q-b), d=digits(a), and let K be the reversed internal m-digit carry tape of (b-a-1)+a=b-1. Then rev(xM) is congruent to +99*10^d*K modulo M.
* If 0<b<=a, write xM=(a-1)Q^2+(Q+b-a-1)Q+(Q-b), d=digits(a-1), and let K be the tape of (b-1)+(a-b)=a-1. Then rev(xM) is congruent to -99*10^d*K modulo M.

Here K=sum_{i=1}^{m-1} c_i*10^(m-1-i). This follows by reversing the three exact blocks (true width 2m+d) and the identity rev_m(A+B)=rev_m(A)+rev_m(B)-99K, plus rev_m(a)=10^(m-d)*rev_d(a). When a=1,b=1 the high block is zero and d=0, which correctly yields the two-block true width. No fake padding is used.

If both coefficients overrun, b_x,b_y>0, products still disjoint, and p>=2m+d_x, the total reflected debt modulo M is
    99*10^d_y * (epsilon_y*K_y + epsilon_x*10^p*K_x).
Thus opposite signs and aligned tapes give exact compensation through genuine overrun, without having to keep every individual packet divisible after reflection. For example m>=3, x=Q+11, y=11Q+2, p=3m: the positive tape adds 9+1, the negative tape adds 1+9, both have K=10^(m-2); the factors are aligned modulo M. Both source and actual next are nonpalindromic: the source leading digit 1 differs from units 9; the source has a mirrored nine pair (e.g. index m from LSD, both digits 9) so output cannot be palindrome. This is a genuine compensated overrun edge but no return to the protected diamond is asserted.

## Exact obstruction for the fixed-slack diamond v=0

Using signed-packet reflection from README, normalize N for v=0 as a sum of five lanes a_i*10^(i*u+offset_i), offsets (0,5,16,28,39), i=0..4. The exact coefficient vectors at successive physical clocks are:
    0: -1199,1198989011,-10999989011,1099988021,11979
    1: 96712,-96712011979,978010011979,-97801022869,22869
    2: 83534,-83534022858,857120022858,-85712044638,44638
    3: 57178,-57178044616,615340044616,-61534088176,88176
    4: 14366,-14366088132,131780088132,-13178175351,175351
    5: -932063,932062040558,-8549419040558,854941161239,838761
    6: -764225,764223190016,-6099828190016,609981421478,1578522
    7: 1494526,-1494534910924,42890988910924,-4289105353852,7353852
    8: -6921937,6921930069252,-24207022179252,2420700291207,13608793.
The sufficient strict guard for all rows and reflected differences is u>=4. The actual widths are 4u+(44,44,44,44,45,45,46,46,47), hence three growth clocks. Signed packet normalization and reversal are exact for the entire parameter range; substituting 10^u=10^-11 modulo M gives residue 0 through clock7, and 10989/100 at clock8. Since 100 is invertible modulo M, the latter is exactly 89*10^(m-2)+109, nonzero. The four small u=0..3 cases give the same residue by literal reversal. Thus the fixed v=0 branch cannot retain rank indefinitely regardless of growing u; extra stock v is required for a longer protected phase and no all-time closure is established.

## Verification and remaining work

Actual Python replays: parametric two-calendar certificate checked with u,v independently varying; exact signed overrun residue checked against 10,000 random integer products with 2<=m<=6; 98 explicit compensated overrun edges checked for m=3..100. Universal statements follow from the row equations and exact digit algebra, not replay counts. The local execution environment has no Lean compiler. No kernel acceptance, existence theorem or claim of novelty relative to every other lane.

Next target: join the *actual* exit of the two-amplitude protected recurrence to an oppositely signed overrun compensation with a new factor of larger rank, then reblock into a fresh protected family. The current explicit compensation example is not known to be reached from the diamond; same-next equality alone does not authorize a forward branch switch. Must demonstrate numerical equality, genuine width replenishment and an invariant for all intervening physical clocks. P196 remains unresolved.
