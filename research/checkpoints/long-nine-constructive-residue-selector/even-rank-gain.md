# Even anti-cap GF aliases: natural rank acquisition under actual G and a cross-parity link

Finite structural extension of rank-release.md. Same arbitrary-modulus selector and independent local five-cell GF gadgets are used. This construction acquires the natural repunit factor under an actual growth, unlike the odd GF endpoint construction. It does not prove regeneration.

Choose any j in {4,5,6,7}, k>=1, h=k+4, R=10^h, Q=10^(h-1), P=10^(h-2). The target width will be L=2h. Use the genuine odd growth source
  [10+j,9] ++ GA/GB/9 stock of length k ++ [8-j], doubled center18.
The local G gadgets and q9 separators use left and right port (l,h)=(1,0), pending beta=10. The head [10+j,9] emits [j+1,j], as before. At the terminal, source raw8-j is strict low; its low input1 gives outgoing0, its inward high from the genuine center is1 but the strict low itself has outgoing high0. The ordinary G output is (8-j)+10=18-j; the extra terminal is 18-9+(8-j)=17-j. Thus G gives the exact even word
  [j+1,j] ++ A/B/9 stock ++ [18-j,17-j].
Actual F then gives the even target
  T=[2j+2,2j+1] 9^k [17-2j,16-2j].
The F source head is strict low, each stock gadget uses (l,h)=(0,1), both final raw entries are high and the genuine even center has matched11 carries. Their outputs are 2(18-j)-20+1 and 2(17-j)-20+2 as displayed. All three actual rows have an odd ordinary pair sum: a source9, one of j+1,j, and 2j+1. The target is an actual G source (head>=10), and its literal G successor has first raw pair 2j-7 odd, hence is nonpalindromic as well.

The initial digit sum is 19+j+9k+(8-j)+9=36+9k, divisible by9. The middle source has even width, so its reverse-add is divisible11. Thus all actual target aliases are divisible99.

## Genuine acquisition and arbitrary old factor release

T is an exact even anti-reflected cap word: its tail is the complement of its reversed head, each mirrored ordinary raw pair summing18. The natural rank criterion already implies R-1 divides its next integer. Direct sparse evaluation is stronger. Set u0=2j-7,u1=2j-8. Relative to the all9 width2h baseline, the high/low deviation terms factor as
  u0 (R-1)(Q-1) + u1 (R-1)(P-10).
Thus
  V=f(N)=(R-1)[R+1+u0(Q-1)+u1(P-10)]
       =22(R-1)[(j+1)P+4-j].
This is the common LITERAL next integer for every independent GF gadget choice.

As in the odd theorem, choose any nonempty finite set of old ranks r_i>=4 coprime33, let t=lcm(r_i), M=lcm(10^r_i-1). Choose h sufficiently large with h≡1 mod t, padding the stock on the right by q9 loops. The arbitrary-modulus GF selector has subgroup divisor H=gcd(M,495*9) dividing99 by the same 3/11 valuation calculation. Baseline0 mod99 guarantees residue0 modM is attainable.

Reserve two extra gadget starts i<j0, i>=2, gap d=j0-i>=5 a multiple of t. Their opposite A/B vs B/A choices have equal residue modulo M. All other adequately many stride11 gadgets attain the desired compatible residue0. The reserved alternatives differ modulo the natural R-1 by
  -495(10^d-1)(10^i+10^(h-3-j0)),
since L-3=2h-3. Both reserved gadgets lie before the two terminal entries, so j0+4<=h-3, hence j0<=h-7. Its magnitude is strictly positive and less than
  495(10^(h-7)+10^(h-5)) < .005 R < R-1.
Thus at least one reserved alternative is NOT divisible by R-1, while both satisfy the old CRT factors. Select that one.

For h≡1 mod t, R≡10 mod M and 10P≡1 mod M. Hence
  10V ≡ 198(41-9j) mod M.
For j=4,5,6,7 the integer on the right is respectively 990,-792,-2574,-4356. All are nonzero with absolute value below every old 10^r_i-1 (r_i>=4), and 10 is invertible modulo each factor. Thus the genuine G gains R-1 absent before and releases every old factor. This is an arbitrary finite multi-factor transfer under an actual growth.

## Exact cross-parity rank-role link at j=4

Here T reduces to [10]9^(k+2)[8] even, and V=110P(R-1)=11Q(R-1). Direct genuine G gives V the odd fold [1,0]9^(k+1)[18],c16. Its next genuine F has exactly
  [2,1]9^(k+1)[17],c14,
the previously constructed odd GF target T_0 at the same natural half-width h. This row itself, not just a virtual representative, belongs to that raw class. Its literal next is 22(R-1)(Q+4). The earlier odd chain therefore receives a concrete cross-parity entrance. None of these identities returns that family from a later contact, so no all-time statement follows.

Selected independent checker: even-rank-gain.cjs, blob b79376d557ad9d84c541e8bc5bc72999ac6451c8. Uses efficient repunit rank20 selector and reserved starts2/22 as in the odd test, with j4 and j7, old factors4/5/20, L40082,h20041,k20037. Verifies both reserved alternatives satisfy old CRT and common next with distinct new-rank residues, selected N acquires natural rank under G while all old factors release, all four literal rows nonpalindromic, and exact j4 cross-parity F link. The proof is all-parameter and does not rely on these two selected examples.
