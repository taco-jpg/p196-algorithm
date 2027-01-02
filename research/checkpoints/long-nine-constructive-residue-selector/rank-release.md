# Arbitrary compatible old-rank factors released into a new natural rank

Finite structural theorem, not factor retention or regeneration. Use the arbitrary-modulus coset selector in this checkpoint and its actual GF gadgets.

Choose any nonempty finite collection of old ranks r_i>=4, each coprime to 33. Let t=lcm(r_i), M=lcm(10^r_i-1). Choose j,x=(2,6) or (0,8), so j+x=8. We construct an actual nonpalindromic reverse-add segment of three clocks G,F,F, whose penultimate integer N is divisible by every old factor, not by the larger natural factor R-1, and whose final integer V has acquired R-1 while releasing every old factor.

## Genuine physical G,F

For stock length k, let h=k+3, R=10^h, Q=10^(h-1); final alias width L=2h+1. At the ordinary q9 stock use independent GA/GB gadgets (4,9,9,14,9)/(9,4,9,14,9) and arbitrary q9 loops/padding. Start even width 2h with raw word [10+j,9] ++ G-stock ++ [x]. The genuine G gives [j+1,j] ++ A/B-stock ++ [10+x], odd doubled center 2x, where A=(14,14,9,4,4), B=(9,14,14,4,4). At the G cuts through each gadget the physical port is (l,h)=(1,0) and pending beta=10, as in the earlier exact GF proof. The growth head [10+j,9] emits [j+1,j] and establishes this seam. The final x=6 or8 is strict low with incoming low1, high0; its outgoing low0/high0 satisfies the genuine even terminal. It emits ordinary 10+x in G and doubled center 2x.

The next F emits the odd target fold
T=[2j+2,2j+1] 9^k [2x+1], c=4x-18.
The F source head is strictly low, and the stock uses (l,h)=(0,1). The terminal 10+x is high, incoming low0, inward high1 from the true center2x (carry1); its F ordinary output is 2x+1 and the new doubled center is 2(2x+1-10)=4x-18. Thus both growth decisions and the center are literal.

All three rows are nonpalindromic: the growth source has an odd ordinary q9 in its stock, the middle head consists of consecutive j+1,j (one odd), and T has odd ordinary q1=2j+1. The next clock is genuine F (q0=2j+2<=6). Its output still has odd ordinary q1=4j+3, so that fourth literal row is also nonpalindromic.

The numeral of the growth source has digit sum 19+j+x+9k=27+9k, so the two subsequent numerals are divisible by9. As the growth source has even width, its reverse-add is divisible by11, and divisibility by11 persists under every further decimal reverse-add. Hence ALL possible final aliases N are divisible by99.

## Impose every old factor but exclude the new one

For the modulus M, v3(M)=2 (since v3(10^r-1)=2+v3(r)), and v11(M)<=1 (for odd r no 11 factor, for even r the valuation is 1+v11(r/2)). Thus the arbitrary-modulus GF coset divisor H=gcd(M,495*99) divides99, so residue0 mod M is compatible with the baseline.

Reserve two disjoint additional GF gadgets at starts i=2 and j0=i+d, where d>=5 is a multiple of t. Their choices are opposite: A/B or B/A. The remainder of the stock consists of sufficiently many independent gadgets at alternating spacing5,6, as in the arbitrary-modulus proof (the starting index can be shifted, which does not affect its triple-generator or character arguments). After them add as many ordinary q9 loops as needed so h= k+3 is sufficiently large, h>max r_i, and h≡1 mod t. The generator length bound depends only on M and L parity, not on the final padding. Fix one reserved choice as baseline; the arbitrary-modulus selector attains N≡0 mod M. Switching the reserved pair does not change its residue modulo M since 10^d≡1 mod M and the respective mirrored powers also agree modulo M (10 invertible).

A switch at ordinary index i changes N by D_i=495(10^i-10^(L-3-i)). The two reserved alternatives therefore differ by D_i-D_j0 (up to sign). Modulo R-1, this equals
-495 (10^d-1)(10^i+10^(h-2-j0)).
Indeed L-3=2h-2, so reduce the positive mirrored exponents by h. The reserved gadgets fit strictly inside the stock: i>=2 and j0+4<=h-2, so j0<=h-6. The absolute value displayed is strictly positive and less than
495(10^j0+10^(h-2-i)) <= 495(10^(h-6)+10^(h-4)) < 0.05 R < R-1.
Hence the two alternatives have different residues modulo R-1. At least one is NOT divisible by R-1, while both satisfy every old factor. Choose that alternative. This uses exact arithmetic and does not assume an equidistribution of alias values modulo the new rank.

## Exact common next and release

The common literal next V of the selected N is evaluated directly from T. Expand the all9 full raw baseline 10^L-1, the two exterior pair deviations, the innermost pair deviation, and the doubled-center deviation. This gives
V/22 = 10(j+1)Q^2 + (11x-49)Q + j-4
     = (10Q-1)((j+1)Q+4-j),
using j+x=8. In particular V=22(R-1)(3Q+2) for j2,x6, or V=22(R-1)(Q+4) for j0,x8. Thus V is divisible by the strictly larger natural rank factor R-1 that did not divide N.

Since h-1 is a multiple of t, Q≡1 mod M. Therefore V≡22*9*5=990 mod M. Each old factor 10^r_i-1 is >990, so none divides V. This is genuine OLD-factor release and NEW-factor acquisition in one original F clock, after a genuine GF ancestor. No forward rank-retention protocol or recursive source-family return is established.

Selected literal checker rank-gain.cjs: immutable blob 9636ffd1106f764332ffb81f4194ca604d25a803. Uses the more efficient rank20 repunit selector in place of the general Fourier bound, with old ranks4,5,20, h=20041, k=20038, L=40083, two choices j/x, and reserved starts2/22. Checks both reserved alternatives have the same common next and distinct residues at new rank; selected N is not divisible by the new rank, is divisible by 10^20-1, and actual V modulo 10^20-1 (and modulo both smaller selected factors) is990. All four actual rows nonpalindromic. This selected demonstration is not the all-parameter proof, which is the exact physical and arithmetic argument above.
