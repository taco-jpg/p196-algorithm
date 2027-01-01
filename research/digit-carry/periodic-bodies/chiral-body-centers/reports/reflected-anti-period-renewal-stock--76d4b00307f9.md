# Reflected anti-period renewal: forced stock and minimal growth jump

Status: exact analytic continuation of compensated-moving-cut-period-lock.md. This is a restriction on a specific moving-seam construction, not an existence proof. The full proof below is independent of finite enumeration. No Lean execution is claimed.

## Setup

Let U and V be raw bi-infinite rows with anti-periods r and r+d respectively, d>0: U(i+r)=18-U(i), V(i+r+d)=18-V(i). Suppose both agree with the same true reflected full column word w on [0,L), with w(i)=w(L-1-i). Write k=L-r and assume k>=d+1. The new raw row V is globally reflected about the true center, V(i)=V(L-1-i); this is an explicit hypothesis, not inferred from a prefix shorter than its whole period. Assume its periodic raw ports have matched head carries l(0)=h(0)=g. If g=1 assume the compensated gate V(0)>=10 and V(-1)=9 (equivalently preceding high residue 0 with high carry 1).

The raw complement relation is carried by F and G: replacing q by 18-q and carry c by 1-c changes each digit (q+c)%10 into its nine-complement and complements the next carry. Thus the following applies at any change of half-period after a raw map, provided the old image and new representation agree throughout the physical full word. If a raw row is identically 9, the actual next number is palindromic and the row cannot be part of an all-time safe family.

## Forced d-periodic anti-reflected stock

For 0<=i<k-d, both anti-period equalities apply, so

    w(r+i) = 18-w(i) = w(r+d+i).

Consequently w restricted to [r,L) is d-periodic on that finite interval. By old anti-periodicity, the prefix w restricted to [0,k) is d-periodic as well. By actual reflection,

    w(k-1-i) = w(r+i) = 18-w(i),    0<=i<k.

Let X be the periodic extension of the first d coefficients. Since k>=d+1, the last equality gives X(i)=18-X(k-1-i) for every residue i modulo d: the new local stock has exact anti-reflection, not necessarily anti-periodicity.

The matched head carries of V transfer to X. To prove it, exclude the case V identically 9. For every period of a nonconstant raw row the carry bits are uniquely determined by the nearest non-nine reset. Complementing a raw row complements both carry bits, and reflecting V about L-1 swaps the two carries at corresponding cuts. Therefore, with h denoting high carry and l low carry,

    l(r+d) = 1-l(0) = h(L-r-d) = h(k-d).

If the whole first d stock is 9, the first k letters are 9, so h(k-d)=h(0). This contradicts l(0)=h(0). Hence the stock has non-nine resets. High carry h(0) is determined by the first d letters and agrees with the stock high carry. The last d letters of w[0,k) are the reverse complement of the first d; hence h(k-d) is the complement of the stock low carry at its cut (the last non-nine of the first d letters). The displayed identity shows that this stock low carry equals l(0). Thus the stock has the same matched head gate.

For G the additional compensated condition transfers: V(-1)=9 implies V(r+d-1)=9 by new anti-periodicity; reflection implies w(k-d)=9; anti-reflection of the old prefix gives w(d-1)=9. Also X(0)=V(0)>=10. Therefore the d-stock itself has an exactly compensated raw growth gate, including the correct delayed residue, not just a sign match.

## Minimum jump

The anti-reflection is a bijection of residues sending high (>9) letters to low (<9) and conversely. There are equally many of each, at least one of each. Matched low/high carries at the cut require the nearest non-nine on both sides to have the same sign, hence there must be at least two letters of that sign (the presence of the opposite sign ensures the two nearest sites are distinct). Therefore d>=4 at F or G.

At G the stock additionally has X(0)>9 and X(d-1)=9, so d>=5. If d=5, there are exactly two high, two low, one nine. The unique nine at d-1 is fixed by the anti-reflection; hence the immediately preceding non-nine at d-2 and the following high at 0 are reflected partners. Both would be high, impossible. Therefore d>=6 for a compensated growth renewal.

For d=6 the unique allowed sign pattern is (H,L,9,L,H,9), with anti-reflection axis 1 modulo 6. Proof: besides position 5 there is one other nine at j in {1,2,3,4}. If both nines are fixed, the axis is 4 and j=2, pairing the two required high sites 0 and 4, impossible. If they are swapped, the axis is 5+j modulo 6. j=1 fixes high site 0; j=3 fixes high site 4; j=4 pairs high sites 0 and 3. Only j=2 works, pairing 0 with 1 and 3 with 4. Thus every exact d=6 G stock has the form

    (18-a, a, 9, b, 18-b, 9),     0<=a,b<=8.

## Exact minimal-stock dynamics, and why a real defect is necessary

The ordinary raw G carry equations give the image

    (9-a,9,9+a,9+b,9,9-b).

If a=0 or b=0, either the row is uniform nine (unsafe) or the next matched physical head gate fails. For a,b>=1 the next gate is F, whose exact image is

    (19-2a,9,2a-1,2b-1,9,19-2b).

If a<=4, the next head is high. A compensated G requires b=5 to give predecessor nine; then the preceding low reset at index 2 makes the low carry zero, so this gate fails. If a=5, the head is nine and the only possibility with equal carries is a uniform-nine row (unsafe). If a>=6, the next head is low and the F gate holds only if b>=6. In that case set x=19-2a and y=19-2b, both in {3,5,7}. A further F sends this stock to the same complementary form with x'=2x+1, y'=2y+1. These belong to {7,11,15}, never nine. If x' is high the required compensated G fails (predecessor not nine). If x' is low, a matched F requires y' low as well, so x=y=3, x'=y'=7; the next F gives x''=y''=15 and G fails. Hence at most four consecutive raw gated clocks starting with the d=6 G are possible for this pure stock.

This is not a proof that a d=6 jump cannot occur once in a genuinely changing raw body: after the stock gate fails, a macroscopic phase slip or a different raw ghost predecessor can change the exterior behavior. It proves the smallest possible forced stock cannot itself serve as the indefinitely renewable compensated head. A constructive continuation must exploit a real defect (or larger stock jump) and still establish the true center and all-time safety.

The finite Python arithmetic audit in compensated-moving-cut-audit.py independently checks the unique d=6 sign pattern and all 81 exact digit parameter pairs. These checks corroborate the formulas; the proof of the minimum and the four-clock bound above is analytic.

## All periods: anti-reflection winding forbids a permanently compensated head stock

This extends the d=6 failure to every fixed anti-reflected raw stock, independently of the true center and independently of the F/G calendar.

Let Q be a periodic raw row of period P with anti-reflection about integer axis s: Q(i)=18-Q(s-i). If Q is not identically nine, uniqueness of the two periodic carry traces gives

    l(i)=1-h(s+1-i),
    u(i)=9-v(s-i),     v(i)=9-u(s-i),

where u(i)=(Q(i)+l(i))%10 and v(i)=(Q(i)+h(i+1))%10 are the exact low and high residues. These identities follow by reflecting each carry recurrence and complementing its bit. For F, the new pair row R(i)=u(i)+v(i) satisfies R(i)=18-R(s-i). For G, R(i)=u(i)+v(i-1) satisfies R(i)=18-R(s+1-i). Thus the anti-reflection axis advances by exactly one at every growth and stays fixed at flat clocks, modulo the inherited period P.

When s=-1 modulo P, the first displayed relation gives l(0)=1-h(0), which contradicts either matched F or compensated G. Cofinal growths visit every residue of s modulo P, so an all-time exact head stock is impossible, with no assumption about the terminal. Uniform-nine intermediate rows cannot evade this: the only allowed compensated head gate on such a row is F with matched zero carries, which emits uniform eighteen; the latter cannot have a compensated G head because its preceding raw letter is eighteen, not nine. If an image becomes uniform nine and the actual physical body outside the stock is nonuniform, the argument still excludes indefinitely retaining the exact stock gate, not arbitrary physical continuation.

More generally, allow arbitrary changing declared periods, arbitrary head cuts, and an independent moving interface/center. At time t assume a head domain is represented by a raw row Q_t, with an exact matched F or compensated G head; its synchronized actual pair emissions agree with the next raw head row Q_(t+1) through at least p_t+p_(t+1) consecutive head indices. By the overlap lemma in the companion moving-cut proof, the next raw sequence is exactly the old raw image globally, and every period of the old sequence persists. If even one such row is anti-reflected and the overlap condition persists thereafter, the fixed-period winding argument applies. Consequently a long bounded-period anti-reflected stock cannot be a permanent exact exterior even when a second interior interface travels and even when nominal periods and cuts change. A genuine moving-seam construction must break the head stock agreement or fail the overlap lock before the anti-reflection axis reaches the cut. This is a head-only obstruction, unlike the earlier true-center lock theorem.

No claim is made that arbitrary raw periodic rows must be anti-reflected; this conclusion applies to the forced stocks arising from the anti-period renewal construction above and other explicitly anti-reflected stocks.
