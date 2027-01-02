# Actual nonpalindromic complement-factor adjacent-rank edge

This is an exact safe-component edge between **particular** integers
of differing factor rank and width. Factor membership itself is not
component membership. Neither a recursive return nor decimal Lychrel
existence is asserted.

Let c≥2, T=10^(c+1), Q=10T. In the even branch put c=2k (k≥1),
H=the c-digit word 1^(c−1)2. In the odd companion put c=2u+3 for
odd u≥1, H=1^(u+1) 0 1^u 2. In both branches H−1 is a genuine
c-digit palindrome. Let B=10^c−(H−1), K=HT+B and

    M=H T (Q−1).

The literal word of M is (H−1) | 99 | comp(H−1) | 0^(c+1).
Indeed H(Q−1)=(H−1)Q+(Q−H); the ordinary reversal of that
nonpal factor is B(Q−1), since reversing the low complement
gives (Q−1−100(H−1))10^c and reversing the high block gives H−1.
Thus M has true width3c+3, trailing zero and actual F, with

    f(M)=Y=K(Q−1).

Its exact literal digit word is as follows (the three blocks each
have length c+1):
- even: H0 | 8 7^c | 9 1^c.
- odd c=2u+3: H0 | 8 7^u 88 7^(u+1) | 9 (H−1).

Indeed (Y=10H T²+(10B−H−1)T+(T−B)). The middle is the
digit complement of (10(H−1)+H=11H−10), which is carry-free
on the indicated H digits. The output is nonpalindromic: the
first c high digits H differ from the reflected first c low
digits H−1 at their units.

## Shorter actual G source

Even c=2k: use the full ordinary raw word

    [11,0]^(k−1) [11,10,8] 7^k,

with no center digit. Original low/high carry path starts Opp01,
alternates via the 11,0 cells, then 11→matched11, 10→Opp10,
8→matched00, and the 7 stock loops matched00. Thus the actual
even terminal is matched. Emissions are exactly Y (each pair
of outer 11/0 emits 1 in both digit positions, the final three
marker cells emit (1,2),(1,0),(9,8), and 7 emits 7 in both).
The original G padding is the single genuine leading1.

Odd c=2u+3, u odd: full ordinary raw word

    [11,0]^((u+1)/2) [0] [11,0]^((u−1)/2)
    [11,10,8] 7^(u+1),       center18.

In the first alternating section, the final 0 goes Opp10→matched00
(emits low1/high0); the extra 0 goes matched00→Opp01 (emits low0/high1).
Then the next alternating section proceeds as before. The final 11,
10,8 give matched00; the last 7 exits to Opp01 (high digit8),
and the genuine center18 with low carry0/high carry1 emits8.
This is precisely the literal odd-branch Y.

In both branches let r=c+1. The shorter integer n has width L=3r−1,
split into r-digit (low, middle, padded-high) blocks x,y,z.
The following digit assignment realizes the specified folded word
and makes n divisible by T−1:

* For outer column j<c, mirror column j'=c−1−j. The ordinary mirror
  pairs consist of q_j=11 and q_j'=0; put
  x_j=5, z_j'=6, y_j=4, y_j'=3, x_j'=z_j=0.
  Each such three-block column sums9.
* Exceptional j=0, j'=c−1 has q0=11, qj'=10. Put
  x0=2, z_j'=9, z0=5, y0=2, x_j'=5, y_j'=5.
  Columns j0 and j' sum9 and19.
* The final block column c is x_c=0, y_c=8, z_c=0; it sums8.
* Only in the odd companion, the central column j=(c−1)/2 has
  x=z=0 and y=9, giving center18 and sum9.

Unassigned entries are zero. All digits are legal, n begins9 and
ends2, hence is nonpal. This explicitly realizes the folded path,
so f(n)=Y=f(M) **literally**. The sums of the three padded block
columns are all 9 except penultimate19 and last8; exactly one
carry goes from penultimate to final9, giving x+y+z=T−1.
Consequently

    n = z T²+y T+x = (T−1)(zT+z+y+1).

The wider M retains factor Q−1 at its next image, whereas the
shorter old factor T−1 is actually released: modulo T−1,
Y ≡ 9(H+B) = 9(10^c+1), strictly between 0 and T−1.
Thus this is a genuine adjacent-rank release/retention edge.

## Even branch original Lean arithmetic

For c=2(t+1), put U=100^t, G=(U−1)/99, A=100U, T=1000U.
The even branch's literal padded blocks are

    x = 05 (50)^t 2,   y = 85 (43)^t 2,
    z = 09 (06)^t 5.

Their values are x=5450G+52, y=84580G+852, z=8970G+95.
Their reflections at the true widths (c+1,c+1,c) are
xr=20300G+250, yr=23200G+258, zr=5550G+59.
In the shorter reflection the low width c shifts the other
reversed blocks by A and AT, respectively.
H=1100G+12, B=8800G+89. This yields x+y+z=T−1 and exactly
n+R(n)+K=10T K, proving f(n)=K(Q−1) using the original decimal
reverse10 theorem on literal digit words. The analogous literal
wide digit proof gives M=HT(Q−1), R(M)=B(Q−1). All three
nonpalindromic vertices are also proved in the even source.

Exact Lean source af78270b1eee05f54525f34c49ff953c5ba1742e
strict Lean 4.19.0 warningAsError and official lean4checker PASS;
all six printed endpoints [propext, Quot.sound]. The odd companion's
full digit and center derivation above is analytic, not an additional
kernel theorem in that file.

Independent exact checker 97442a677adc04178cf6bebf86abb530fe63bd14
PASS40 even and30 odd companion cases, 210 safe rows. It verifies
source factor memberships, actual raw words and middle digit, exact
widths, literal common image, actual old-factor release and new
factor retention, and safety. This does not identify vertices at a
shared rank across parameter values; a second actual component link
is still required.

## Same-rank literal nonpalindromic repicks

For d≥1 put U=10^d, S=10U, T=10S, and let e∈{1,2,4}.
A full literal source M_e and its first image Y_e are

    M_e = e^d (2e−1) 99 (9−e)^d (10−2e) 0^(d+2),
    Y_e = e^d (2e)0 | (10−2e) (9−2e)^(d+1) | 9(2e−1)e^d,

where the three Y_e blocks each have width d+2. Both M_e
and Y_e are safe, have true width 3(d+2), and the literal
digit arithmetic yields f(M_e)=Y_e. The proof uses complementary
padded caps P_e=e^d(2e−1), C_e=(9−e)^d(10−2e) with
P_e+C_e=S−1 and their reflected sum also S−1.

For e=1 or 2, reflect the three blocks of Y_e and add.
The low block sum is exactly the low block of Y_(2e).
The high block sum is its required high block minus one,
and the middle block sum is its required middle block plus T.
Thus the actual normalized numerical equality is

    f(Y_e)=Y_(2e)=f(M_(2e)),
    f²(M_e)=f(M_(2e)).

The leading/trailing digits of M_e differ; the digits of Y_e
at reflected index d are 2e−1 and 2e, so all four vertices of
each repick are nonpalindromic. In particular the even-branch
wide M above is M_1 with d=c−1 and has exact safe common-future
repicks into M_2 and M_4, with nonpalindromic leading caps
2^(c−1)3 and 4^(c−1)7. These preserve the same width and factor
rank; they do not provide a second cross-rank component edge.

Original Lean source `lean/P196/Foundations/ComplementFactorRepick.lean`,
blob a78064b71358570d6d1370167b6a16853eb2e052, independently
strict Lean 4.19.0 warningAsError and official lean4checker PASS.
Printed endpoints `literal_step`, `two_safe_steps`, `m_step`,
`repick` have standard axioms only. No all-time assertion is made.
