# S12 even-centre modular structural lemma
**PAPER PROOF** of the identities below (all q,k and finite J,C).
**UNDECIDED** for physical seam regeneration and decimal Lychrel existence.

Let coefficients be LSD-first in 0..18. Fix B34,W9 from
calculation/decimal_frontier/lattice_kinks/data/lat_p12m9.txt.
For an even-length palindromic C let C_left be its first half,
X=B34 W9^q J U3^k C_left, P=X reverse(X), and m=|X|.
Define E(A)=sum_r (-1)^r A_(2r), O(A)=sum_r (-1)^r A_(2r+1)
modulo 101. Because 10^2=-1 modulo 101,
V_10(A)=E+10O and V_(-10)(A)=E-10O.
A one-site position shift rotates R(E,O)=(-O,E).

## Folded endpoint lemma
Pair coefficient positions i and 2m-1-i. When m is even, their
mod-101 weights for i mod4 are 9*(-,+,+,-), yielding
V_10(P)=9*(O(X)-E(X)). When m is odd, the pair weights are
11*(+,+,-,-), yielding V_10(P)=11*(E(X)+O(X)).
These are exact polynomial equalities modulo101, for every X.

Increase k by five. At position h=34+9q+|J|+3k insert U^5
(15 coefficient positions), moving C_left fifteen positions to the right.
Let (ec,oc) be the unshifted moment of C_left and (eu,ou) that of U^5.
The new halfword X' therefore satisfies exactly

  (E,O)(X')=(E,O)(X)+R^h(eu+oc-ec, ou-ec-oc) (mod101).

Here R^15(ec,oc)=(oc,-ec), and |X'|=|X|+15 has opposite parity.
For U=(9,a,18-a), even a in [0,18], (eu,ou)=(a-9,a).
For its cyclic rotations use the same formula with actual U^5 charges.
Thus the proposed 120-step return must switch the two folded endpoint
channels. Because h=2+q+|J|+3k mod4, it must satisfy all 16
independent (q mod4,k mod4) classes. The commonly used four diagonal
q,k multiples of 20 check only residue class (0,0).

## Mod 9 and mod 11
The full P has even palindromic coefficient length, so its alternating
sum A(P)=0 (mod11) for ANY J,U,q,k. Odd-centre Q39 congruences are
inapplicable here (R33 and R07 independently corrected this).
Since sum(U)=27, increasing k by 5 changes the sum of all pair
coefficients by 2*5*27=270=0 mod9. Moreover 2^120=1 mod9, so
the 120-step mod9 endpoint charge condition is automatic.
These statements give no physical-carry return.

## Admissible junction moment theorem
For j=|J|>=1,
V(J)=E(J)+10O(J),
V(reverse(J))=10^(j-1)*(E(J)-10O(J)) (mod101).
The map from (E,O) to these ordered moments is invertible modulo101.
There are ne=ceil(j/2) independently chosen even-index digits and
no=floor(j/2) odd-index digits. Each signed sum ranges over a contiguous
integer interval of 18*ne+1 or 18*no+1 values respectively.
Reduction modulo101 gives exactly
  min(101,18*ceil(j/2)+1)*min(101,18*floor(j/2)+1)
attainable pairs. Exact counts j=0..12:
  1,19,361,703,1369,2035,3025,4015,5329,6643,8281,9191,10201.
At j>=12 all 101^2 ordered moments are attainable.
For palindromic even C of length c, V(C) is 9 (c=0 mod4)
or 11 (c=2 mod4) times a signed sum of c/2 digits, so its
attainable residue count is min(101,9*c+1). All residues occur at c>=12.
These are COMPLETE residue projection counts, not physically admissible
junctions: the actual carry trace still imposes additional conditions.

## Physical mod101 carry cocycle (R05 independently rederived)
Let P_t be any genuine palindromic pairword of length L_t, S_t=V(P_t),
c_(t,i) the actual decimal carry INTO column i (i=1..L_t),
gamma_t=c_(t,L_t), and K_t=sum_i c_(t,i)*(-10)^i (mod101).
Normalization gives V_(-10)(digits(V(P_t)))=V_(-10)(P_t)+2*K_t,
because carry at i contributes (-10)^i-10*(-10)^(i-1)=2*(-10)^i.
Reversal and symmetry imply for EVERY physical step

  S_(t+1)=(1-10^(gamma_t-2))*S_t
            +2*10^(L_t+gamma_t-1)*K_t (mod101).

Under actual gamma=(1000)^30, every four-step packet has multiplier 88,
and carries weights (8,4,2,1). Iterating 30 packets (R05 formula) yields

  S_120=84*S_0+57*10^L0 *
    sum_(r=0..29) 7^r*(8K_(4r)+4K_(4r+1)+2K_(4r+2)+K_(4r+3))
    (mod101).

The S12 folded endpoint lemma supplies a direct parity-complete
right-hand target for this physical-carry test. It cannot be checked
from J charges alone; any valid T* cycle must satisfy it at all 16
q,k classes AND physically regenerate the whole seam.

Reproduction: run python3 calculation/new_structures/digit-carry/even-centre-mod101-cocycles/mod101_even.py.
It checks modulo-moment counts, folded source/target identities,
20 actual 120-step native-bigint/digit-vector trajectories including
all 16 classes and diagonal q=k=20,40,80,160. Finite controls only
check the identities; they are not evidence of a returning seam.

## Exact five-copy physical carry-source delta (PAPER PROOF; no return claimed)

Let a phase word be P=A U^k C V^k Z, with V=reverse(U), |U|=3, C an even palindromic coefficient centre, and k>=1. Coefficients are least-significant first. If c_i is the carry OUT of coefficient i-1 when normalizing P, define K(P)=sum_(i=1..|P|) c_i(-10)^i mod 101. For a three-symbol word X and inlet b, define a_X(b)=sum_(j=1..3) e_j(-10)^j mod 101, where e_j is the carry out after its j-th symbol. Let beta_X be the common outgoing carry F_X(0)=F_X(1). Each allowed U has a coefficient different from 9, so its carry map resets; the same is true of V.

Write a=|A|, s=a+3k, t=s+|C|, z=t+3k. Let b be the actual carry entering the first V copy in P. Let K_C and K_Z be the contributions to K(P) from carry-outs over the centre and suffix respectively, with K_Z including the terminal carry. Put G_k=sum_(r=0..k-1)10^r mod 101. Then for P'=A U^(k+5) C V^(k+5) Z,

K(P')-K(P) =
 (-10)^s a_U(beta_U) + 9 K_C
 + (-10)^t [9 a_V(b) + (1-2G_k) a_V(beta_V)]
 - 2 K_Z  (mod 101).

Proof: set x=-10. Modulo 101, x^4=1, x^3=10, x^15=10, x^30=-1, sum_(r=0..4)10^r=1, and sum_(r=1..4)10^r=0. The five new left copies all have steady inlet beta_U, so their combined contribution is x^s a_U(beta_U). The centre shifts 15 positions and its carries are unchanged, so its contribution changes by (x^15-1)K_C=9K_C. The right band starts 15 positions later; its first block has inlet b and later blocks have steady inlet beta_V. Its new contribution relative to the old start is x^t(10 a_V(b)-G_k a_V(beta_V)); subtracting the old contribution x^t(a_V(b)+(G_k-1)a_V(beta_V)) gives the displayed term. The suffix shifts 30 positions with the same inlet, so its contribution is multiplied by x^30=-1 and changes by -2K_Z. The prefix and existing left-band contributions cancel.

For the epoch cocycle, let S_k=V_10(P(q,k)) mod 101 and let W_k be the 30-packet weighted sum of the 120 actual carry sources. The existing one-epoch identity is S_(k+5)=84 S_k+57*10^L W_k. Since L_(k+5)=L+30 and 10^30=-1 mod 101, a second same-interface epoch requires S_(k+10)=84 S_(k+5)-57*10^L W_(k+5), hence

W_(k+5)-W_k = (83 S_(k+5)+84 S_k-S_(k+10))/(57*10^L) mod 101.

This is an exact necessary source equation, not a no-go: it must be combined with the actual phase-by-phase seam constraints. The per-phase delta law supplies the carry-source change to insert into that equation.

Reproduction: g++ -O3 -std=c++17 calculation/new_structures/digit-carry/even-centre-mod101-cocycles/epoch_delta.cpp -o /tmp/s12_epoch_delta && /tmp/s12_epoch_delta; python3 calculation/new_structures/digit-carry/even-centre-mod101-cocycles/epoch_delta.py. Both independently check 2,400 source/target cases, including the physical phase-0 overflow and native-bigint n+reverse(n).

## R18 fixed-seam centre-independence extension (COMPUTED scope; redirect only)

This audits S08's exact all-width result for the phase-4 rooted family B4 W4^q J24 U^k C reverse(U)^k reverse(J24) reverse(W4)^q reverse(B4), U=(18,0,9). S08/verify.py proves for every independent q,k>=512 that the fixed-seam image differs at step 120 from the k+5 target at index 9q+35 (actual 9, expected 5), and at step 240 from the k+10 target at index 9q+12 (actual 6, expected 5), for its valid odd centres.

Centre-independence lemma: at any phase, write P=A U_t^m C_t reverse(U_t)^m Z. Each U_t and its reversal contains a coefficient other than 9, so its carry-transfer map on {0,1} is constant. The carry entering Z after the mirrored U band is therefore independent of C_t, even if the centre's length changes. The normalized low-prefix digits in A are independent of the centre by forward carry causality; the normalized high-suffix digits in reverse(A) are independent because their incoming carry is reset by reverse(U_t)^m. For a low-prefix index i, its mirrored coefficient uses suffix offset |A U_t^m|-1-i, which is independent of |C_t|. Therefore the successor pairword restricted to A is independent of the centre's content and length. The p12 phase-4 U cycle stays in the reset U3 family, so induction preserves this independence across the 120-step clock.

Consequently the S08 mismatch at J24[1] extends from its tested odd centres to every finite canonical palindromic centre C, including every even-length centre, for the same fixed J24/U and all q,k>=512. This is not a global decimal no-go: it redirects the R18 track away from centre tuning and toward changing J/U or allowing a phase-moving seam.

Independent true-decimal controls: g++ -O3 -std=c++17 calculation/new_structures/digit-carry/even-centre-mod101-cocycles/r18_center_independence.cpp -o /tmp/r18_center_independence && /tmp/r18_center_independence; python3 calculation/new_structures/digit-carry/even-centre-mod101-cocycles/r18_center_independence.py. Both check 64 cases (all 16 independent q,k pairs in {20,40,80,160} x four even centres), 240 actual steps each, exact 1000 overflow clock and no palindromes.