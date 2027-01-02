# Boundary derivative GG relay with a shifted-palindrome rank repick

This is a further exact source repick of the boundary-contact GG relay (proof
blob 53cf4582b448b05fbeb74f89b2bcad17185eff09). It restores the old effective
cap width while gaining one actual digit, but the mask reflection offset
changes. No recursive return is claimed.

Let x=10, a≥2, X=x^(a−2), Q=100X and P=10X. Write H=x^ℓ, S for a
nonzero binary palindrome of true length ℓ, with first and last digit 1,
all 1-runs and internal 0-gaps at least a+3. Let Z=9S and
A=8(Q−1)/9. Start from the verified GG source

    N=A x H−(A+4)+(Q−1)Z.

Its first two literal successors are

    N1=(17Q−P−11)H+(2Q+9)Z+7−11P,
    N2=(87Q−P−121)H+11(2Q−1)Z−132−11P.

They are nonpalindromes, with true widths ℓ+a+1, ℓ+a+2, ℓ+a+3.

## Contact cap accounting

For effective precision p, write a contact word as

    W(C,E,D)=CZ+(E−C)H+C−D.

The actual top block is E−1 of width p; the actual low block is
10^p−D. If 0<C≤10^p, 1≤D≤10^p, E−1 has width p, and each run/gap
has length at least p, the normalized original reversal is

    R(W)=Φ_p(C) Z + (R_p(C−1)−R_p(D−1))H
                     + R_p(E−1)−R_p(C−1),

where Φ_p(V)=10^p−R_p(V−1) and R_p is padded decimal reversal. This follows
from the actual run block normalization in the preceding GG relay proof,
also valid if there is just one run: the p-digit low and high cap are
separate since ℓ≥p+1. Consequently the updated contact parameters are

    C1=C+Φ_p(C), E1=E+Φ_p(D), D1=D+Φ_p(E).

Here p=a+2 is available, since every run/gap is at least a+3. The previous
larger source N' had these parameters:

    C'=2Q+100V+9, V=2(X−1)/9
    E'=8000X−21, D'=1110X+118.

Its literal next is N2. In particular C'+Φ_p(C')=11(2Q−1).

Repick the cap pair by

    E''=E'+1=8000X−20, D''=D'+1000X=2110X+118.

The ordinary digit at units of E'−1 is 8, and the leading digit of D'−1
(p padded digits) is 1. Both increments are carry-free and reflected:
R_p(E''−1)=R_p(E'−1)+1000X, R_p(D''−1)=R_p(D'−1)+1.
Thus E''+Φ_p(D'')=E'+Φ_p(D') and D''+Φ_p(E'')=D'+Φ_p(E').

Let

    L=(1480X+5)/9, C''=10L.

The integer L−1 has digits 16 followed by a−1 copies of 4. Its (a+1)-digit
reverse is (4000X+149)/9, giving 10L+Φ_(a+1)(L)=11(2Q−1).
Since R_p(10L−1)=9·10^(p−1)+R_(p−1)(L−1), Φ_p(10L)=Φ_(p−1)(L).
Therefore C''+Φ_p(C'')=C'+Φ_p(C'), preserving the complete numeric next.

All bounds hold for X≥1: 0<C''<10^p=10000X, 1≤D''≤10^p, and
E''−1=8000X−21 has p digits. W(C'',E'',D'') has actual width ℓ+p=ℓ+a+2,
leading digit 7, last digit 2 (from -D'' modulo 10), hence nonpalindrome.
Its original successor is exactly N2. The stock mask itself is not a
virtual or padded numeral replacement.

## Repack of the same actual larger source

Define shifted mask S_s=10S, Z_s=9S_s, H_s=10H, with new true mask width
ℓ+1. Then the literal identity is

    W(C'',E'',D'') = L Z_s + (E_s−L) H_s + L−D_s,
    E_s=E''/10=800X−2,
    D_s=D''−9L=630X+113.

The new effective cap width is p−1=a+1, the original source's effective
cap width. Both L and D_s lie in (0,1000X), E_s−1 has a+1 digits.
This is a one-sided shifted palindromic mask, not a new palindrome:
R_(ℓ+1)(S_s)=S, because S is an actual palindrome of width ℓ.
The leading block remains genuine and every physical digit is unchanged.
The lower gap is now one, so the original zero-gap formula cannot be
reapplied blindly. This establishes a genuine width+1 component edge
and simultaneous cap-width reset, not an all-time recurrence. Any
subsequent role must handle the offset and return it or support an
indefinite shifted evolution.
