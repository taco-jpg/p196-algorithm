# Variable-time outer-cap reembedding by exact mirrored-sum splitting (2027-01-01)

Status: exact finite symbolic family; NOT an existence proof. Distinct from fixed-B period-nine MILP. No Lean compilation claimed.

## Results

Let F(n)=n+decimalReverse(n), X=10^m, m>=10. Write q_i=d_i+d_(L-1-i), digits indexed from low end at true width L. F(n)=sum q_i 10^i. Same true width and equal q imply identical actual next.

The supplied positive nine-clock source S=33000400 X^2+767800 X-940510 has exact endpoint E=97174440 (10X)^2+767800(10X)-6551732. Its full width is 2m+8, and E has width 2m+10. The half q strings (outside to center) are
S: [3,12,4,9,5,4] 9^(m-4) [14,13]
E: [17,13,3,15,8,8,7] 9^(m-4) [14,13].
For every x=5..9, y=4..9, set W=1000(14-x)+100(13-y)+10y+x and B=W+1. These give 30 distinct positive middle coefficients. With R=10^(m+2), U=2949 R^2+B R-549969, V=9939(10R)^2+B(10R)-2113952. Direct normalized decimal words have the same q as S,E respectively. Hence F(U)=F(S), F^9(U)=E, F^10(U)=F(V). Example x=y=9 gives B=5500, not a trivial rescaling of 767800. Endpoint V is a representative of E's same-next class, not E itself.

At clock 11, F^11(S) has width 2m+11 and half q=[17,4,16,9,9,14,12,15] 9^(m-4) [18,16] (last entry is odd center). Let T=10^(m+4). The distinct representative J=950 T^2-11 T+63500708 has true high block 949, normalized middle 9^(m+1)989, normalized low 0^(m-4)63500708. Its q is identical to clock 11, giving exact variable-delay common future F(J)=F^12(U). The middle 989 is forced by d=3, q outer-central=18, q center=16. All U,V,J and clocks 0..12 of S are nonpalindromic, for every m>=10. The 30 aliases have nonpalindromicity immediately from odd q0.

## General reembedding theorem

For L=2r+d, 1<=d<=r, choose beta=0 or 9 as normalized middle high background. Suppose beta<=q_i<=beta+9 for d<=i<r. For 0<=i<d choose arbitrary digit splits with a nonzero high leading digit. For d<=i<r force the high digit beta and low digit q_i-beta. For r<=i<L/2 choose arbitrary splits inside the middle low d digits; if L odd, the central digit is q_center/2. This constructs exactly the representatives with the prescribed high background, without a restriction that the low cap has the same width as the high cap. If q_i=9 outside bounded outer and central packets, low has opposite background. If a is high cap, W is the d-digit low middle, and v is normalized low block:
beta=0 gives a R^2+(W+1)R+(v-R), beta=9 gives (a+1)R^2+(W-10^d)R+v. Here R=10^r. The exact q agreement proves literal original F agreement, including true center and actual carries. These formulas do not assert that an arbitrary reembedding is a new orbit.

## Complete fixed-width alias obstruction

For given y=F(n) and proposed source width L, at most one q vector is possible. At outer-to-inner pair i,j=L-1-i, incoming low carry c_i and outgoing high carry c_(j+1) known (outer carries 0 and floor(y/10^L)). The common q is simultaneously congruent to y_i-c_i mod 10 and in the two-element set {y_j+10c_(j+1), y_j+10c_(j+1)-1}. At most one possible. It determines both next carries. Iterate to the center. In particular same-width aliases cannot change q or future dynamics; they only change representation.

At clock 12 the exact half q is [8,12,11,7,0,5,8,9,6] 0^(m-5) [9,16]. Thus the neutral 9 corridor collapses to 0, obstructing any same-width opposite-background reembedding with bounded cap/middle widths uniformly in m. Must change bulk species or use different actual orbit dynamics; no all-time closure here.

## Symbolic check

The companion Python certificate (provided separately) uses affine integer run lengths (a*m+b), with all comparisons and positivity asserted on m>=10. In each aligned pair of digit runs, after the first column the carry is fixed, so the remaining run is exact. The initial and endpoint decimal run words are:
S = 33000400 0^(m-6) 767799 9^(m-6) 059490
E = 97174440 0^(m-5) 767799 9^(m-6) 3448268.
Each row below is a full true-width decimal word, using juxtaposition and runs.
0 33000400 0^(m-6) 767799 9^(m-6) 059490
1 424955 0^(m-4) 5444 9^(m-4) 459523
2 75090 9^(m-2) 8 9 0^(m-2) 18947
3 150072 0^(m-2) 87 9^(m-2) 28004
4 550901 9^(m-3) 868 0^(m-3) 198055
5 1101793 0^(m-3) 736 9^(m-3) 307110
6 1218832 9^(m-4) 7107 0^(m-4) 3278121
7 2437556 0^(m-4) 4124 9^(m-4) 5666242
8 4864221 9^(m-4) 8339 0^(m-4) 2223584
9 9717444 0^(m-4) 7677 9^(m-4) 3448268
10 18345888 0^(m-4) 5444 9^(m-4) 7895447
11 92805767 9^(m-5) 49895 0^(m-5) 86749828
12 175700536 0^(m-4) 979 0^(m-4) 63500657
All rows exact by per-run carry check. Note these rows have intentionally variable cap sizes and run alignments. The fixed-width theorem above is independent of this finite certificate. No scheduled tasks modified.
