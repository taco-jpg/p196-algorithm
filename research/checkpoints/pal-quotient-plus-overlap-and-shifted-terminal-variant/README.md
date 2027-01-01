# Exact pal-quotient plus-overlap ledger and shifted-rank terminal variant
Let P=10^r, D=10^t, r>=2t, a have exactly t digits, B be an r-digit padded palindrome, and assume the decimal addition B+a carry-free. N=(P+1)(aP+B) is the literal concatenation a | (B+a) | B, true width 2r+t. Reversing these blocks gives
R(N)=(P+1)(D B+R_t(a)), N+R(N)=(P+1)(aP+(D+1)B+R_t(a)).
Here R_t is reversal padded to t digits; this block use does not pad the literal whole reverse. Put C=(D+1)B+R_t a, c=floor(C/P), B'=C mod P, a'=a+c. Top t digits of B are not all9, since B pal and low t digits plus a carry-free with nonzero a. Thus B<=P-P/D-1, hence C<D P and c<D. The unnormalized C digits are two overlapping B copies plus R_t(a) in the lower t columns; each ordinary column has at most two summands, all carries binary. Reversing the normalization at padded width r+t gives
R_(r+t)(C)=(D+1)B+aP-99W,
where W=sum of reversed carry bits with place value 10^(r+t-1-i) for carry into position i. If B' is pal, this yields exact necessary ledger
(D²−1)B+99W=(a+D c)P−D R_t(a)−R_t(c).
These are conditional all-parameter identities, no recurrence assertion.

## Exact one-digit cap obstruction and distinguished transient
t=1, a∈1..9, low B digit b0 with a+b0≤9. Write C digits c_i and multiplication carry t_i (lower column adds a, its outgoing t1=0). If B'=C modP pal, its first/last digit equality says b0+a=b0+b1+t_(r−1)−10t_r. Hence t_r=0, a'=a+b0≤9 (no coefficient digit growth in pal-preserving step), and ledger becomes
99(B+W)=(a+10b0)P−(10a+b0).
If r even, reduce mod99 to obtain b0=a (difference magnitude<11). Then B+W=a(P−1)/9. Since a>=1 and W binary, digitwise subtraction from this repdigit incurs no borrow, all B digits≤a≤4; adjacent sums≤8 imply all multiplication carries zero, W=0. Thus B repdigit a and source N palindrome, not safe. Source pal iff aP+B=10B+a, i.e. B repdigit a, by exact reversal formula.
If r odd and b0>0, ledger RHS divided99 is the padded digit palindrome b0(a b0)^((r−1)/2). Subtract binary W digitwise (all digits positive), adjacent B digit sums≤a+b0≤9, no carries, W=0. Thus B exactly alternating a,b0 and next B' repdigit s=a+b0=a'. If s<=4, actual successor palindrome. If s>=5, the next B'+a' is NOT carry-free; the admissible pal-overlap class exits, and actual successor can be nonpal. If b0=0, pal-preserving step gives a'=a, next units a>0, so a further admissible pal-preserving step ends as above. No infinite literal pal-preserving chain in t=1. These statements do not exclude leaving the class and later returning.

At t=1 a true width growth to 2r+2 can happen via a'=10 or via a'=9 and B'+9>=P. For a'=9 growth, B' units either9 (a+b0=9, t_r=0) or8 (a+b0=8,t_r=1), so B' respectively P−1/P−2; output leading blocks 10 | 0…08 | (P−1), or 10 | 0…07 | (P−2). First/last folded sums 10/8 or9/7 are unequal, excluding same-fold disjoint plus alias of rank r+1.
For a'=10, necessarily a+b0=9 and t_r=1; B' units9. Exceptional B'=P−1 gives N'=11P²+10P−1, first/last folded sums10/9, not a raw palindrome. Otherwise true output digits 10 | (B'+10) | B'. Same-fold alias to disjoint doubled block at rank r+1 exists only if full folded q palindrome (because duplicated blocks yield q_i=q_ref). First q0=10. Last q=9+((c1+1) mod10) so equality forces c1=0. Then q1=0 and q_i=c_i+c_(r+1−i) for 2<=i<=r−1. Reflection forces q_(r−1)=0, hence c2=c_(r−1)=0, then q2=0 forces c3=c_(r−2)=0 and so on. Thus B'=9. The coefficient equation becomes 11B=(b0+1)P+b0. Mod11 excludes odd r, for even r forces b0=5,a=4. Then B=(6P+5)/11 has decimal (54)^(r/2−1)55, pal only r=2. Exact unique samefold wider duplicate transient is 45955→101909 (samefold 505505)→1011010→1112111 palindrome. No infinite conclusion.

## Genuine odd alternating source bridge
For any odd r>=3 and a=1..8, b=9−a, B=b(a b)^((r−1)/2). Source N=(P+1)(aP+B) has raw 9^r, true odd center18, so is nonpal; it is an alternative arithmetic representation of the familiar centered-nine source. Carry-free source and exact ladder above give f(N)=(P+1)(10P−1), true even folded [10]9^(r−1)[8]. Literal next f²(N)=11P(10P−1). This is the shifted rank s=r+1 (NOT the older a10 input 11P(100P−1)).
To derive its exact five-clock macro, define M=10P−1. The coefficients U at f²..f⁶ are respectively 11P,11P+99,22P+88,44P+66,88P+22, literal states M U. The first four transitions F: for width w of U and shift s, signed borrow formula
f(MU)=M(U−R U)+99 sum_{i=1}^{L−1} borrow_i 10^(L−1−i),
L true width=s+w. For U0 trailing r zeros, borrow starts r and lasts s, giving contribution110M. For U1,U2,U3 units9,8,6 exceed high lead1,2,4, borrow from0 lasts s and contribution110PM. Reversals 11,99P+11,88P+22,66P+44 yield the coefficients shown. At U4, units2<leading8, tens2 clears next borrow, length s+1, contribution11(100P−1)P, while U4−R U4=66P−66. Thus true final G yields
f^7(N)=1760P²−737P+66,
width2r+4, raw [7,13,5]9^(r−3)[12,8], true even. This is a distinct terminal variant of old a7 raw [7,13,5]9^(m−3)[13,5], center4; DO NOT identify it with old a7. All 8 actual states nonpal: odd q witnesses in source, f¹, final; f² ends0; f³..f⁶ reflected second digits differ (high/low 1/0,2/1,4/3,8/7). Exact calendar 1100001, 1 growth,0 flat. No renewal established.

## One chosen wider-cap branch
For t2 a=81, B bottom two digits18, true r=2m>=4, pal top block81, candidate top carry1 gives a'=163. Pal B′ inward block graph: x_prev18,x18, low carry l0=0, high outgoing hprev1, C_i=(x+xprev+l) mod100, l'=floor(.../100), rev2(xnext)=rev2(C_i)+100hprev−rev2(x)−h, h=0/1. At start C36; h=1 gives xnext18, same state; h=0 gives xnext28 with low carry0, outgoing high0. At that state C46 and required rev2 xnext=64−82−h<0, dead. Neither original transition closes true even center (xnext=rev2 x, h=l') nor odd center (xnext pal, actual central sum pal and proper carry). Hence this single structurally selected coefficient-growth branch has no all-width pal successor. No a/t scan.

Checker provides finite arithmetic corroboration of the analytic ledger, one-digit constraints, unique transient, and 40 independent odd-r alternating plus→shifted-rank paths. These finite checks are not the all-r argument. No existence claim.


Independent root literal replay: PASS. Exact reviewed packet `1ff7c2796d9fe8d79a7cfdf4825acc41b5a8cb63`.
