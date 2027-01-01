# Multiplier-111 nonuniform block relay

This is a finite genuine reverse-and-add macro, not a Lychrel seed or a closed invariant. The first two steps preserve an arbitrary palindromic base-1000 tape of digits 5..9 with outer digit 9. A particular one-island tape admits an exact third step within the divisor-111 class, but its fourth step leaves that class.

Put B=1000, U_m=(B^m-1)/999, C=sum_i c_i B^i, c_i=c_(m-1-i) in {5,6,7,8,9}, c_0=c_(m-1)=9. Set K0=100 C+9 U_m, n0=111 K0. R denotes ordinary decimal reversal.

## Exact carry identity

For K of true decimal width L, convolution 111K uses raw coefficients s_i=k_i+k_(i-1)+k_(i-2) with outside digits zero, and entering carries h_0=0, h_(i+1)=floor((s_i+h_i)/10), h_i in {0,1,2}. Let H = sum_(i=1)^(L+1) h_i 10^(L+1-i). If g=h_(L+2)=0 then R(111K)=111R(K)-99H. If g=1 then R(111K)=1110R(K)-99(10H+1). This follows by reversing the literal digit coefficients s_i+h_i-10h_(i+1); no padded reversal of the true leading zero is substituted.

## Two clocks, arbitrary nonuniform palindromic tape

The base-1000 blocks of K0 are c09. The convolution carries are h1=h2=0, h3...h_(L+2)=1. This follows directly at each block from the unit 9, middle 0 and 5..9 high digit; the outer 9 forces true g=1. Thus (10H+1)/111=U_m. Since R(K0)=900U_m+C, T(n0)=111*10*K1, K1=11 C+891 U_m.

The blocks of K1 are 946,957,968,979,990 as c runs 5..9. Assign e(c)=2 for c<=8 and 1 for c=9. In units-first multiplication, for each block i>0 all three outgoing carries equal e(c_i), regardless of its preceding block. The first block 990 has outgoing 001, and the two final outgoing carries are 11 (g=1). Therefore for E=sum e(c_i) B^i, (10H+1)/111=100E-99U_m: the reversed concatenation is 111 E followed by 11, then its first 110 is removed. Algebraically 100*111E+11-11000B^(m-1)=111(100E-99U_m).

Because n1=10*(111 K1), its true decimal reversal is R(111 K1). The next quotient is 10(K1+R(K1))-99(100E-99U_m). Each block contribution is exactly 1210 c-99, for c=5..9. Hence T^2(n0)=111K2, K2=1210C-99U_m, no choice of carries or clock.

## Third clock for the one-island subfamily

Let the symmetric tape be 9 6^a 7^b 6^a 9, where a,b>=1 and m=2a+b+2. In the base-1000 normalization of K2, each block coefficient 1210c-99 emits a carry k(c)=c+1 (c in {6,7,9}), independent of the incoming block carry (bounded by10). Each normalized block reversal is 12c+100k(prev)+89, except at the second units-first block after the first 9, where it is smaller by990. Initial k(prev)=0. The final carry10 is the true leading 2-digit prefix, reversed to01. Thus R(K2)=1210C+8910U_m-99(B^(m-1)+1).

The convolution 111K2 has true g=0. Group its outgoing carries from units-first positions in triples. The first groups are 011,111; each further interior block with preceding c=p and current c=q gives 111e(p)-[p=7 and q=6], e(6)=1,e(7)=2. The final outer9 group gives 111e(p)+[p=6]; the remaining three carry digits are 100. These are direct local convolution identities (first two special groups account for the real initial zero). There is exactly one descent 7->6 at i=a+b+1 and a final +1. Consequently its reversed carry integer H satisfies H/111=C-905U_m+B^m-3B^(m-1)-4-9B U_a. In this identity the defect contribution B-B^(a+1) is divided exactly using B-1=999. Substitution in R(111K2)=111R(K2)-99H yields

K3=2321 C-495 U_m+198(B^(m-1)+1)+891 B U_a,

T^3(n0)=111K3. Its true decimal digits are
20 605 (444)^(a-1) 446 (767)^(b-1) 766 (336)^(a-1) 342 592.
The formula follows by ordinary base-1000 carry normalization, with coefficients 20592 on the ends, 14322 on low 6 stock, 15752 on 7 stock, 13431 on high 6 stock.

## Nonpalindromicity / fourth-step obstruction

n0 starts 1 and ends9. n1 ends0 and positive. n2 starts11 and ends01 (units-first10), as follows from the exact coefficient bound 10791 B^(m-1)<=K2<10803 B^(m-1) and its low block791. n3 starts22 and ends12, from the displayed word's leading20 605 and final592; hence all four literal states are nonpalindromic. The original widths are 3m+3,3m+4,3m+4,3m+4, and true calendar GFF.

For 111K3 the true product has no extra digit g=0. In units-first block order the outgoing convolution carry groups are:
592 -> 011; 342 ->111; 336 ->111 (repeat); 766 ->112; 767 ->222 (repeat); 446 ->211; 444 ->111 (repeat); 605 ->111; final 20 prefix and zero padding ->000. All repeat groups begin/end in their indicated carry and actual preceding two digits, as direct digit convolution verifies. Their reversed carry integer modulo37 is 11+112+211=334=1 mod37, because B=1000=1 mod37 and 111,222 vanish there. Therefore T^4(n0)=-99H=12 mod111. This excludes a literal perpetual divisor-111 invariant for this one-island class, not other multi-island tapes or other arithmetic families.
