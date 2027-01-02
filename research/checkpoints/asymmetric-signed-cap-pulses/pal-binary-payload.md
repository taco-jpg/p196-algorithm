
# Nonuniform palindromic binary payload through the signed outer contact

Exact arbitrary-payload finite extension of the signed pulse and contact packet, not a regenerated growing rank. In what follows X=10^k, k≥10, Q=100X, P=1000X, T=10, Y=100000X²=P Q, R=QY. As before

  N(a,b,v)=(aQ+v/10)Y²−(bQ+a)Y+b−vQ
           =(R−1)(aY−b+vQ).

Let W be ANY k-digit binary decimal palindrome with leading and units1, consecutive ones separated by at least nine digit positions. Let a be ANY k-digit palindrome with end digit from 1 to 8, and b=X−1−a the complementary palindrome. Interior digits of a may range from0 to9 without extra restrictions. The gap condition implies

  W=X/10+W_tail, W_tail< X/(10^10(1−10^−9)),

so all bounds below are uniform in the number and placement of interior ones.

The actual original sequence is:

  (a,b,−5W)
  (X−1,−X/10−1,45W)
  (2X−2,9X/10−2,−9W)
  (11X−22,−11X/10−11,891W)
  (110X−132,869X/10−110,−1089W)
  (209X−1452,−1441X/10−209,96921W)
  (407X−2893,−2882X/10−407,83952W).

The first five transitions use the same a,b expressions as the scalar four-flip + single-contact packet; the last is an actual outer overlap, using the exact equivalent factor representation. All seven rows retain the existing literal factor R−1; no larger literal factor is claimed. True widths are 6k+12,6k+12,6k+13,6k+14,6k+15,6k+15,6k+15, i.e. actual FGGGFF.

## 1. Exact independent variable payload channel

For the first clock, a,b palindromes with nonzero units and a+b=X−1 give R_k(b)=b and Phi_k(a)=X+X/10−a. This produces the same a1,b1 for all a. In subsequent clocks the a,b path follows the previously proved identities; its sign inputs are fixed by the v signs above.

For z=1..9, the lag-one borrow in 9 z W=10 z W−z W equals the bit of W at each column: at a transition 0→z it sets1, z→0 it resets0, and on an equal digit it retains that bit. The ordinary padded reverse over k+1 digits is

  R_(k+1)(9 z W)=−9 z W+99 W=9(11−z)W.

The first equation is the telescoping reversal of the signed adjacent-digit differences and borrow tape, whose reflection is W because W palindromic. This holds also if the actual product fits k digits, since the padding is explicit. Thus the v updates through time2 are −5W→45W→−9W and time3=891W. Isolated ones ensure products with 891 and 1089 have no inter-pulse digit overlap. Padded reverse_{k+2}(891W)=198W and reverse_{k+3}(1089W)=9801W, using the full digit widths and the palindromic positions. Therefore v4=−1089W, v5=96921W.

The true original low/middle Y-block guards through time3 follow from the uniform bound on W. At time3, for example, the absolute scaled low coefficient is less than 89101X²<Y, and the middle coefficient is small. The narrower Y does not require the ample uniqueness bound of the general signed lemma: the exact literal block normalization suffices.

## 2. Time4 contact, both a middle-P carry and a low-Y carry

The time4 a,b values are independent of W, so the same middle-P correction applies as in contact.md: TA lies in (P,2P), R_d(B+1)−R_d(B)=Q, and Phi_d(A−Q)−Phi_d(A)=1, for d=k+3. These corrections cancel in the three-channel update.

Unlike the scalar repdigit payload, the scaled low coefficient C0=10b−vP at time4 lies in [Y,2Y), since W≈X/10 and v=−1089W. Hence it carries +1 into the middle Y-block, rather than remaining below Y. The separated expression for the reversed low block, interpreted with fractional padded reversal, changes under subtraction of Y by exactly −1/10: one leading digit1 is removed at positional index m=log10 Y. The normalized middle block M=Y−bP−10a lies strictly inside [0,Y−1) and ends in0, so its incoming +1 changes R_m(M) by +Y/10. Weighted by the actual reverse block positions Y·10^w and 10^w (top width w), these two changes cancel. This proves the literal time5 formula even through this extra true outer carry.

## 3. Time5 simultaneous contact: exact 97-block low borrow and +1 middle carry

Write time5 scaled Wnum=10N with the displayed time5 a,b,v. The scaled low coefficient is 10b−vP≈−96.921Y; its exact normalized range requires a borrow of 97Y. The middle signed coefficient after subtracting 97 is in (Y,2Y), so it sends +1 to the highest block. Let H,L,M respectively denote the real high, low and middle blocks. Explicitly:

  L=9700000X²−96921000X W−1441X−2090,
  M=44100X²+206910X+14423,
  H=209000X²−1452000X+96921W+1.

The lower two are in [0,Y), and the true high block width is m+1=2k+6, with m=2k+5. All these bounds follow directly from the displayed upper bound on W_tail; in particular the quotient floor of the original low coefficient by Y is −97 (not −99 as in the repdigit case).

Their actual reversals are exactly

  R_m(L)=1980X²−14410X−(12969W+31)/100,
  R_m(M)=32441X²+1960.2X+144,
  R_(m+1)(H)=1296900X W+100000X²−144.1X−198.

Here is the detailed payload-sensitive low reversal. Split at X:
  L=X H0+(X−2090),
  H0=7900X−96921000 W_tail−1442.
Writing Delta=96921000 W_tail+1442, H0=78·100X+(100X−Delta), and Delta<100X. The sparse blocks of 96921000 W_tail have width8 and disjoint supports; adding 1441 changes the terminal block from 96921000 to 96922441. Reversal over the full padded k+7 digits yields 12969(W−1)+14410000·X/10, because W_tail reflected in the original k-digit axis is W−1. Consequently
  R_(k+2)(Delta−1)=.12969(W−1)+14.41X,
  R_(k+5)(H0)=1000(100X−1−R_(k+2)(Delta−1))+870
              =85590X−129.69W−.31.
Combining with R_k(X−2090)=.0198X−1 gives the asserted R_m(L).

The middle reversal follows by splitting into X-blocks 44100,206910,14423. For the high block write
  H=208999 X²+(X−1442308)X+Vlow+1,
  Vlow=X/10+96921 W_tail,
with Vlow+1<X. The full padded reverse of 96921W+1 over k+4 digits is 12969W+1000X; its leading X-block coefficient is 9692, whose padded reverse is 2969. Thus
  R_k(Vlow+1)=(12969W+1000X−2969)/10000.
Together with R_k(X−1442308)=.2967559X−1 and R_6(208999)=999802, this yields the asserted R_(m+1)(H).

The actual ordinary reverse of N is the ordinary reverse of Wnum (Wnum is N times ten), exactly 10 R_m(L)Y²+10 R_m(M)Y+R_(m+1)(H). Adding N gives precisely the time6 representative above.

Equivalently the hypothetical separated time6 formula has a fourth debt:
  N(407X−2893,7018X/10−407,83952W)−990X.
The true outer contact adds +.99Y², so the debt becomes 990X(R−1), absorbed into b by the exact factor identity. This explains why the output retains its old factor and recovers mixed signs but does not satisfy the original separation guard.

## 4. Actual safety and scope

With smaller Y, we use direct actual step arithmetic rather than assume separated coefficient uniqueness. At time0 its leading coefficient difference from double is Q(X−1−2a)+55W/10; the first term has magnitude at least100X since X−1−2a is odd, whereas the second is below X. The lower coefficient terms (order X² Y and smaller) cannot cancel this nonzero leading difference times Y², since Y=100000X². At time1 the a change cancels in the double comparison but v2−2v1=−99W has magnitude at least9.9X, again dominates lower coefficients. At times2,3 the leading a difference is proportional to 7X−18 and 88X−88, respectively, and dominates. Time4 ends0, time5 begins2 and ends1, time6 begins4 and ends3. Thus all seven original numerals are nonpalindromic for every allowed palindrome a and every allowed sparse palindromic W.

The true width statement follows from normalized leading coefficients; time5 and6 retain the same width m+1 for the scaled top block, and the preceding rows follow the displayed cap-width gains. This is an arbitrary independent-gap protected payload through exact internal and outer physical overlap, with no change to decimal reversal. It is still finite. The final quotient relative to R−1 is convex in the fixed-scale payload:
  U6=40700000X³−289300000X²+8395200XW+288.2X+407.
No recurrence, rank gain, or finite-root closure has been established from it.
