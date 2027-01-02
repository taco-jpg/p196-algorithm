# Pal5 complement-block predecessor of inner rank doubling

This is an exact finite antecedent and safe common-future bridge, not a
return theorem or unbounded safe component.

Use the established inner-rank-doubling parameters (r is the positive
version of that packet's index):
- r≥1, g≥0, a=2r−1, w=3r+g, ℓ=w−a, s=2w−a=a+2ℓ;
- choose k≥1, m=2ks, h=ks−r, v=3r+h+g, u=2v+m+1.
Then h≥0, m=2(r+h), u=2w+2m−a, and all the original rank-doubling
hypotheses hold for this subtype.

Let D and its digitwise 9-complement E be the s-digit words

    D = 5^a 0^ℓ 4 9^(ℓ−1)
    E = 4^a 9^ℓ 5 0^(ℓ−1)

and define the literal palindrome P, the Pal5 trailing-rank source M,
and the inner complement block C:

    P = (D E)^k 5^a rev((D E)^k)
    M = 10^s P
    C = 5 0^(m−2) 5
    c = C+1 = 5·10^(m−1)+6

The literal true width of P is 2m+a, hence of M is 2m+2w, even.

## Original F predecessor and actual true center

Full raw pair sums of M (ordinary folded pairs, no middle digit) are

    [5]^a [0]^ℓ [4] [9]^(m−2) [14].

To see this directly, let i count pairs from the outside. Since P is
palindromic and M has exactly s trailing zeros, the raw pair value
is P_i for i<s and P_i+P_(i−s) thereafter, reading P from its leading
end with zero beyond its width. For i<s this is D, giving the
displayed 5/0/4/9 prefix. For s≤i<m it is 9, since consecutive D,E
blocks complement each other. For i=m+j, 0≤j<w<s, the prior digit is
E_j. If j<a, current digit is 5=D_j; if a≤j<w−1, reverse(E) begins
with ℓ−1 zeros so current digit is 0=D_j. At j=w−1 it is 5 while
D_j=0 and E_j=9, giving the final 14. No synthetic center is used.

The actual F port path starts matched 00. Each 5 emits 10 with
matched 00; each 0 emits 0 matched 00. The 4 has next high carry 1,
emits 9 and reaches Opp 01. The m−2 nine cells loop Opp 01, each
emitting 9. Last 14 reaches matched 11, emitting 9. The true even
center requires equal low/high carry, which is exactly satisfied.
The normalized digits themselves are

    5^a 0^ℓ 5 0^(m−2) 5 4 9^(m−2) 4 0^ℓ 5^a.

Thus the literal output is exactly the rank-doubling source N with
C=c−1, not merely a same-folded word:

    A=5 repunit_a, Q=10^m, U=10^u
    f(M)=N=A(U+1)+c 10^w(Q−1).

For a separate scalar-arithmetic proof put B=10^a, T=10^ℓ,
Z=B T²=10^s, Q=Z^(2k). D+1=A T²+T/2 and rev(E)+1=6BT−A.
The low-index D value is Z−6BT+A. Therefore the low-index DE tile has
value (Z−1)(6BT−A), its reflected tile (Z−1)(A T²+T/2). Multiplying
the geometric block sums by Z+1 and placing the middle 5^a gives

    (Z+1)P = A(ZQ²+1)+(BT/2)(Q+12)(Q−1).

This equals N exactly, since U=ZQ² and BT=10^w, c=Q/2+6.
Ordinary reversal of M is P, so this also proves the actual F edge.

The existing InnerRankDoubling theorem (exact blob
829aa24907b7ce433328abb2e34c17f4aa0df0a5) proves the next actual G:

    f(N)=Y=2A(U+1)+10^w(Q²−1).

Here C is a true m-digit palindrome, 0<c<Q. Both N and Y are
nonpalindromic by that verified theorem; M is nonpalindromic because
of its trailing zeros and nonzero leading digit. The actual widths
are M,N: 2(m+w), Y: 2(m+w)+1. Also Y shares its next image with
the literal Pal1 source 10P1, where P1 is formed by reflecting the
half 1^a 0^ℓ 9^m. The existing rank-doubling packet establishes
this role; our independent checker verifies both common-future
vertices and the nonpal shared image.

## Verification and scope

Exact standalone checker d6c2a32f1f402af9171146e482e9c95f59e67214,
independent root replay PASS150 parameter cases / 750 safe rows,
including full raw words, actual centers, both F/G clocks, and the
Pal1 common future. All-parameter F proof is given above; the
original Lean block-value formalization is verified exact blob
0ca71694957bfe21a6007713a04eff28829c97d9, strict Lean 4.19.0
warnings-as-errors and independent lean4checker PASS. All eight printed
endpoints use only [propext, Quot.sound]; `literal_F` is the actual
numeric original step for every a>0,t≥0,k>0 (ℓ=t+1). No full recurrence or second parameter-changing component
link follows. The m=2ks restriction is explicit.

This is not an arbitrary finite-trajectory scan: the stride and
palindrome follow from the complementary block geometry.
