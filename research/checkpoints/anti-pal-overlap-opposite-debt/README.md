# One-column anti-pal overlap extension and opposite Pal8 debt

**Status:** exact finite original decimal reverse-add identities, analytic proof plus selected literal BigInt controls; not Lean-compiled and not a recurrence or Lychrel existence claim. This extends the uniform rank +1 pal-overlap source of #963. The larger rank is a representation at the genuine numeric successor, not a same-component connection to a different canonical rank family.

## Exact constrained payload selector

Take even r=2t, R=10^r, and 0<A<R-1 with z=v10(A)>0. Set B=A-1, N=(R-1)(R+A+1). Its true normalized digits are `1 | B_(r) | comp_r A`, since N=R^2+AR-(A+1). The true center raw sum is 18. Write lower-first digits a_i,b_i of A,B. The full folded ordinary sums are q_0=10 and q_i=9-a_i+b_(r-i) for 1<=i<=r-1. For q_0>=10 the actual first step is G; its two-clock canonical quotient P=f^2(N)/11 has each digit q_i-9 times the reflected physical carry. The quotient has literal palindrome form A'|9|reverse(A') precisely when the carry-reflection debt vanishes and the outer digit word A' is as stated. We restrict this selector to A' being digitwise anti-palindromic (9-complement under reflection), so M_(r+1)(A'+1)=A'|9|reverse(A').

Write alpha_i for the high-first digits of A' (equivalently lower-first outer digits of P); alpha_0=1. Then alpha_i≡b_(r-i)-a_i (mod9). Anti-pal gives alpha_i+alpha_(r-1-i)=9. Subtraction gives

    alpha_i-alpha_(i-1) ≡ epsilon_i+epsilon_(r-i) (mod9),
    epsilon_i=b_i-a_i = 9 (i<z), -1 (i=z), 0 (i>z).

Thus u=min(z,r-z) and the outer word is forced into `1^u {0,9}^{r-2u} 8^u`. The ordinary two nines of the raw pair at i=t when z<t have necessarily opposite physical incoming carries: q_t=9, q_i+q_(r-i)=18 in the intervening interval, so the nearest nonnine resets about t are complementary. If no interior nonnine is present, the boundary pair is either q_z=9,q_(r-z)=8 (outer reset to high on the left) or q_z=0,q_(r-z)=17, again opposite. In either case the true q9 at t is a literal 0/9 debt in P, contradicting the demanded literal palindrome. This excludes only the stated anti-pal target, not a nonliteral quotient.

At z=t the familiar uniform outer word is `1^t8^t`. At z>t the forced top A digits are all one: the initial alpha=1 sites give a_(r-i)=1 and at i=u=r-z, q_u=9+a_z-1 has residue zero, forcing a_z=1. Then A=`1^u 0^z`, q_u=9 surrounded by high resets, the subsequent middle q18's give alpha=`1^u 0 9^(z-u-1) 8^u`. Anti-pal forces z-u=2, i.e. z=t+1, u=t-1. This is the unique extension of this literal selector to z>t.

## Source-linked finite rank gain

Now choose any u>=3, r=2u+2, R=10^r, X=10^u, A=`1^u0^(u+2)`=(R-100X)/9, and N as above. N has actual width 4u+5. Its source ordinary raw and true central doubled digit are

    q=[10]^u [9,18] [17]^u, c=18.

Every carry after the first is 1 in the G clock, including ties. Therefore

    Q = 1^u 0 9 8^u 9 8^u 9 0 1^u
    f(N)=10^(4u+5)+Q-1,
    f^2(N)=11Q=11(10^(r+1)-1)(A'+1),
    A'=1^u 0 9 8^u.

The second clock is true F (head outer sum 1), not G. The reversal of the first successor is exactly 10Q-10^(4u+5)+1 because Q is a literal palindrome ending 1. N and its first successor are nonpalindromic from unequal endpoints; Y=11Q is nonpalindromic at the pair immediately following the initial 1-stock (low digit1, high digit2). Y has width 4u+6.

The old rank is genuine; N is not divisible by 10R-1. Indeed 9N=(R-1)(10R-100X+9) and modulo 10R-1 this is -10(R-1)(10X-1). Since gcd(R-1,10R-1)=9 and 10 is coprime to 10R-1, divisibility of N would force (10R-1)/9 to divide 10X-1, impossible by magnitude. The new factor 10R-1 divides the literal Y above.

## The same selected Pal8 contact

All ordinary folds below are listed exterior to center. Starting at actual Y:

    [2] 4^(u-1) [3,9,15] 14^(u-1) [16]   even
 F  [4] 8^(u-1) [7,9,11] 10^(u-1) [14]   even
 F  [8] 16^(u-1) [15,9,3] 2^(u-1) [10]   even
 F  [17,13] 14^(u-2) [11,9,7] 4^(u-2) [5,1]   even.

These are exact run normalization: every strict nonnine fixes its carry; q9 preserves the inlet, with opposite low/high inlets at the marker. For each F the values are the sum of the two actual normalized digits, (q+l_i) mod10 and (q+h_(i+1)) mod10. The next clock is G from head17 (literal leading1, units7), then F from head8. The second folded column after G is 12, so this F has a true carry and its output is nonpalindromic, just as the preceding three F clocks all have high raw coefficients. The result is 11P where P has half-word lower-first

    H = [8,4] 5^(u-2) [2,9,7] 4^(u-2) [5,1]

and the reflected upper half is reverse(H) with the sole debt 9 replaced by 0 (equivalently MSD-first P is H with 9 replaced by 0, followed by reverse(H)). This follows directly from the G two-clock quotient q_i-9 E_ref of the displayed last even row. The q9 marker has low incoming1 and high incoming0. The two middle digits of P are1,1, with outer neighbors5,5, so multiplication by11 has no carry into their sum and the true center of 11P is raw4. Its true width is 4u+7 and head17. All seven original clocks are GFFFFGF; all eight literal values are safe.

Contrast the uniform even-r source with Q_old=`1^(u+1)8^(u+1)9 8^(u+1)1^(u+1)`. The literal Y difference is exactly -99 X (10^(r+1)-1), since Q-Q_old changes the mirrored adjacent transition digits by -1,+1. Through the same selected FFFGF contact, the old canonical lower half is

    [8,4] 5^(u-3) [6,6,0,3,3] 4^(u-3) [5,1],

with reflected 0 replaced by 9: the opposite debt orientation. For u>=5 the two final actual raw folds have the same exterior [17,5,0] 2^(u-4), the same following stock 16^(u-4) [18,12], true center4, but packets

    old [4,6,13,5,12,14]
    new [1,15,3,15,3,17].

Both packets are anti-reflected; their difference [-3,9,-10,10,-9,3] has alternating mass -44. They are not same-fold and hence not same-next at their common width. There is no direct larger disjoint minus-rank alias of these final folds: rank >=r+2 at width 2r+3 requires a centered 18 stock of positive length, whereas the real central raw is4. Nor can their next G be reinterpreted as an adjacent-width F source sharing its output, since leading1/units7 cannot be emitted by an F (its outer high normalized digit is at least its units). No later unequal-age alias is excluded.

## Scope

The checker uses only literal BigInt reversal and source/target width checks for selected u. The analytic derivation above covers all u>=3; packet contrast in the stated simple form is for u>=5. Neither old nor new orientation has a demonstrated regenerative return. No horizon beyond this selected gate is asserted.
