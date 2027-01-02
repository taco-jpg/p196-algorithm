# One-digit virtual rotation/prepend obstruction

**Scope.** Let F(n)=n+rev(n) in ordinary decimal, with the canonical digit width. A virtual directed edge n→m means F²(n)=F(m). Consider ordinary left or right cyclic rotation by one digit (with any leading zeros trimmed), or the width-increasing operation P that prepends a nonzero digit p and replaces the old units digit b by c (0≤c≤9). All forward directed paths using only these moves have bounded widths, hence finite length. This does not exclude other time-skew maps or prove anything about all actual decimal orbits.

For n of width L, X=10^L, leading digit a and units b, the exact P condition is
```
rev(F(n)) = 9 rev(n) + δ(X+1),  δ=p+c-b.
```
If δ>0, F(n) must grow, δ<10, and its leading 1 gives δ=a+1 with a≤8. Magnitude gives a+b≤9, and true growth forces a+b=9 with high carry1. Suppose j outer pairs already sum9, with low carry0/high1. Then rev(F(n)) ≡1 modulo 10^(j+1), so 9rev(n) ≡−a and the first j+1 leading digits of n all equal a (the inverse residue is the a-repdigit). Since its last j digits are b, the strict bound rev(F(n))<10X applied to the displayed equation gives next low digit u with 9u<10b, hence u≤b (b≤8). High carry1 requires u+a≥9, so u=b. This inducts toward the actual middle. All ordinary sums9 cannot support high carry1 at an even center; at an odd center the same constraints force center digit a≤b, so 2a≤8, again impossible. The one-digit case is immediate. Thus δ≤0.

Write d=−δ and e=p+c=b−d. If F(n) grows, leading1 / units congruence gives a=9−d, e≥1 and a+b=9+e. The intermediate Y=F(n) and Pn have the same width. At any fixed width, equality of next numeric output implies equality of folded raw sums: a symmetric zero coefficient difference with |δ_i|≤18 has signed decimal carries t_0=t_L=0, |t_i|≤2; symmetry gives 10(t_(i+1)−t_(L−i))=t_i−t_(L−1−i), so both differences vanish and induction gives all t and all coefficients zero. Thus the required P equality is exactly q(Y)=q(Pn).

If F(n) does not grow, Y=F(n) is one digit shorter than Pn and its next step must grow into the same numeric output as the flat Pn successor. A same-output G/F pair of adjacent widths necessarily has G-source head sum11 (leading1, units1 of common output) and wider F-source head sum1. Thus p=1,c=0,a+b=5, with high carry1 in the first F. For L≥2, this F-source case cannot be followed by a left rotation: q(F(Pn))_0=2 forces a=1,b=4; the common-output second high digit is1 or2, so q(Pn)_1=1+u≤2. The next required target high sum gives original second leading digit≤4, contradicting the high carry1 through original second pair (u≤1). Right rotation just removes the prepended-operation's new trailing zero, losing at least one digit. The single-digit cases are checked directly.

## Exhaustive all-width G-source P then rotation

Let original pair digits be (x_i high,y_i low). The raw row of Pn is first e, then x_(i−1)+y_i. A left rotation of Pn has first sum a+p, next x_1+c, then x_i+y_(i−1). A right rotation with c>0 has first sum c+y_1, then p+y_2, then x_(i−2)+y_(i+1). If either rotation satisfies the next virtual edge, F(Pn) cannot grow: its reversal would have L+2 digits (units e≠0) whereas the rotation difference is 9 times a signed L-digit block difference. Hence q(F(Pn)) must equal the raw sums just described.

The executable graph processes the original pair digits with complete original G and Pn F carry/delay states. The right-rotation graph retains a pending next low digit; the left-rotation graph retains previous pair and first-pair flag. Both exact odd and even terminals are checked, including the L=2 center exception. Graph reachability and coaccessibility are complete at all widths; no spatial cap. The 45 admissible left outer cases have at most 20 transient states each, total four live states accepting only n=945,936,927,918 with δ=0 and splits (p,c)=(2,3),(4,2),(6,1),(8,0). The 80 right cases have at most22 states and zero live. All four positive finite two-edge identities are independently checked with original BigInt operation. Right rotation if c=0 loses at least one digit regardless of whether it satisfies the edge.

## No consecutive width-increasing P moves

A following P from a flat-source G-P output is possible only when p+c=5 and its new split is p'=1,c'=0. A following G-P would require its new nonnegative split sum p+c−9≥1, impossible. In the F-P possibility, the second output common G/F pair requires second wider raw sum p+u≤2, where u is the original second-low digit. The previous Pn high carry1 requires a+u≥9, hence d≤u≤1. The original G/P equality at the second column forces original second-high digit x=4−d and its high carry0. Now if p+u=1, the common second high digit is1 or2; the following G-source raw sum is0 or10 (second-low digit1). But the actual F(Pn) second sum is9. If p+u=2, its second high digit2 fixes G high carry1 and following G-source raw sum11 (second-low digit2), whereas actual F(Pn) second sum is0,1 or9. Contradiction. These are ordinary second columns for L≥4; exact finite literal enumeration of all n≤999 and both prepended/split digit choices finds no consecutive P. A preceding F-P leaves units0, so cannot itself precede another P since δ would be positive.

Thus every P is followed by a rotation or ends the path. A width-preserving subsequent rotation is possible only for the four three-digit sources above, and any other permitted subsequent rotation loses the added width. Rotations never increase width. Along a virtual edge F(m)=F²(n)>F(n), so no source can repeat, in particular the four exceptional sources can each occur at most once. Widths are bounded by initial width plus five, proving no infinite directed rank chain in the stated grammar.

```
node rotation.js
```

Exact source blob `77f36f3f75b0f794d0b6368b0170ec3c12548b0b` independently replayed by root (45/80 cases, L live4, R live0). The analytical surrounding arguments are not presented as a Lean/kernel theorem.