# Variable-overlap rank ancestry, 2027-01-01

Paper proof and original integer checks, NOT Lean verified; no existence result. F(n)=n+reverse_decimal(n). Let P=10^m, H be the m-digit high half of a true width 2m+1 integer with center 9, R_w padded w-digit reversal.

Class A has all paired sums 9, so n=10P(H+1)-1-R_m(H), F(n)=(P+1)(10P-1), F²(n)=11P(10P-1), all nonpalindromic. Class B has outside pair 14, innermost pair 4, other pairs 9, hence the same formula plus 5-5*10^(m-1). These are the two supplied #964 raw classes.

## Exact overlap factor test, unbounded deficit

Take k=m-d>=1, d>=2k+2, D=10^d-1. Write H=A||U with A of width k, U of width d; U=Y||M||X of widths k+1,d-2k-1,k. Z=Y mod 10^k. Delta=0 for class A or 5-5*10^(k-1) for B. Then D|n iff

M=R(M), A+X+1=R_k(Z), Z=R_k(A)+R_k(X)+1-Delta.

Proof: rotate the d-digit U left k+1 places to V, rotate R_d(U) left k places to W. W_j=V_(2k-j mod d). D|n iff V-W+C=jD, C=10^(k+1)(A+1)-1-R_k(A)+Delta, 0<C<B0=10^(2k+1)<D. Thus j=0 or 1. Low block L=10^(k+1)X+Y, high block M. B0(M-R(M))+E=jD with E=L-R_(2k+1)(L)+C, -B0<E<2B0, E=0 mod9. For j=0 reduction mod B0 forces E=0. For j=1 it forces E=B0-1, hence M-R(M)=10^(d-2k-1)-1, impossible for nonempty padded M (M all9 cannot have reversal zero). Cancel Y's middle digit in E=0 to obtain B0 replaced by 10^(k+1) times (A+X+1-R_k(Z)) = R_k(A)+R_k(X)+1-Delta-Z. RHS absolute value <10^(k+1). Both sides vanish. All implications reverse.

## All class-A shallow-overlap rank representatives are roots

The two mirrored cap sums have binary carry sequences c,e with c0=e0=1, ck=ek=0. Reflected output equality yields c_i-e_(k-1-i)=10(c_(i+1)-e_(k-i)); both differences zero. Hence k odd, carries alternate 1,0; at leading cap digit a and corresponding x, units of Z=a+x+1<=9.

If n=F(v) without width growth, each pair 9 gives 9=2q+a+e-10(b+c) for low-in/high-out port (a,c), next (b,e). Thus a+e=1, q=4+5(b+c); output high digits are in {0,4,5,9}, leading 5. Leading cap constraint forces x=0, output 6 impossible.

If growth, leading high digit 1. Inverse pair state (a,c,h), starting (0,1,1), choose b,e, q=9-h-a+10b, h'=q+e-10c, require q in [0,18], h' in [0,9]. All reachable transitions:
(0,1,1)->(1,0,8),(1,1,9);
(1,0,8)->(0,0,0),(0,1,1);
(1,1,9)->(1,1,0);
(1,1,0)->(1,0,8),(1,1,9);
(0,0,0)->(0,0,9);
(0,0,9)->(0,0,0),(0,1,1).
High alphabet {0,1,8,9}. Leading cap constraint forces x=0 or 1, output 2 or 3 impossible. Thus all A representatives divisible by D in this regime are outside image F. This covers arbitrary unbounded k, not just literal k=1. Nonempty rank witnesses for every odd k: A=11...1, X digits 1 at even low indices and 9 at odd indices, Z=R_k(A+X+1), Y=0||Z,M=0.

## Class B

For k>=2 the leading digit equality of first cap sum and units congruence of second give binary carry c_(k-1)=-4 mod10, impossible even without image hypothesis. For k=1, growth impossible (leading1 with pair14). Nongrowth forces leading high7. At inner pair4, true center9 requires 9-b+10e even in [0,18], thus b=1; pair parity a=e. q=7-a+5c, high=q+e-10c=7-5c<=4, so c=1, high2. Then A+X+1=7+2+1=10 impossible. All shallow-overlap B rank representatives are roots as well.

## Deep-overlap constructive pivot

For any d>=5 coprime to 6, D=10^d-1, J=D/9. Define tiles A_l=5 0^(l-2) 5, B_l=4 9^(l-2) 4. Let V=A_(d-2)||B_2, t least positive solution 604395*t=-6500 mod J, H=V^t||A_d, m=(t+1)d, P=10^m. Inverse exists because 604395=3^3*5*11²*37, and J is coprime to all four primes (order 10 mod37 is 3). Put n=H||9||complement(reverse(H)), class A.

Since d|m, modulo D: n=t(10V-R_d(V))+9(A_d+1). Multiply by 1000 to obtain 5439555*t+58500=9*(604395*t+6500)=0 mod D. Hence D|n. More importantly n is an actual image, not just an alias: predecessor paired sums and carries for tiles
A_l: 00 --4-->01 --9^(l-2)-->01 --14-->11;
B_l: 11 --14-->10 --9^(l-2)-->10 --4-->00.
These exact ports output tile high digits and complementary low digits. End in 11 with true predecessor center sum18, giving output center9. Explicit positive predecessor v splits each q as high min(q,9), low q-min(q,9), center9. F(v)=n, v nonpalindromic by odd pair9. Thus v -> n -> (P+1)(10P-1) -> 11P(10P-1), all safe. d=5 gives t=713,m=3570, 7141-digit v; literal Python arbitrary-precision additions and D divisibility passed. d=7 t=943487,m=6604416, modular formula checked only.

This proves reachable rank gains for arbitrary d but does NOT connect T_d=11*10^d*(10^(d+1)-1) to v or its same-next class. Root width is unbounded, t is arithmetic multiplicity not a clock, and no bounded-root pigeonhole or recurrence follows. Need genuine variable-lag ancestry from T_d or another reachable predecessor family. No accepted decimal Lychrel seed. Lean 4.19 kernel check unavailable in current environment.
