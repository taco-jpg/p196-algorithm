# All-high shorter source in an adjacent-width same-next alias is doomed

Let f(n)=n+rev(n) with actual decimal widths. Suppose x has width L>=2, every ordinary reflected digit pair of x has sum >=10 (no condition on its true odd center), and y has width L+1 with f(x)=f(y). Then the common output has every digit at most2. Consequently the next original reverse-add is an actual palindrome. This is a global scope obstruction for this particular adjacent-width alias architecture, not general Lychrel termination.

Equal output widths force actual G on x and F on y. Write x's ordinary sums q^x_i=9+r_i, with r_i in1..9 and m=floor(L/2). Each ordinary pair is strict high, so carries on x are matched11 everywhere except the actual outer low boundary and possibly the innermost high carry from a true odd center. Its G output has outer low digit q^x_0-10=r_0-1 and high digit1 (new overflow).

For the actual F from y, outer low carry l_0=0, high overflow h_0=0. Its outer low digit is its ordinary outer sum, at least1 since y has nonzero leading digit, and its outer high digit differs from that low digit by the incoming high bit h_1>=0. Therefore the common outer digits force r_0-1=1, h_1=0, l_1=0; in other words r_0=2, q^x_0=11, q^y_0=1.

For i=1,...,m-1 the common output ordinary low and high digits are r_i and r_(i-1). This holds in both parities, since the high emission from x's old ordinary pair i-1 is not the innermost high emission. Their difference lies [-8,8]. But ordinary F paired emissions from y differ by
  l_i-h_(i+1)-10(l_(i+1)-h_i).
All carries are binary. Any l_(i+1) != h_i gives magnitude >=9, impossible. Thus l_(i+1)=h_i, and r_i-r_(i-1)=h_(i-1)-h_(i+1), using l_1=h_0=0 to start. Telescoping with h_0=h_1=0:
  r_i=2-h_i-h_(i+1).
Since r_i>=1, no adjacent h bits are both1, and all r_i in{1,2}. The ordinary sums of y necessarily have the form
  q^y_i=2+9h_i-h_(i-1)-h_(i+1) (1<=i<m).
This is a necessary explicit hard-core binary grammar, not claimed sufficient without the original carries and terminal.

## x even, y odd
The new center of G(x) is the old innermost high emission r_(m-1). Its actual F source y has doubled center C even, with center equation C+l_m-10h_m=r_(m-1). From the previous cuts l_m=h_(m-1). (When m=1 this still holds because l_1=h_0=0.) Hence
  C=2-2h_(m-1)+9h_m.
Even C forces h_m=0 and C in{0,2}. The common output has outer digits1, ordinary interior digits1 or2, center r_(m-1) in1..2.

## x odd, y even
Let the true center digit of x be d in0..9 and g=floor((2d+1)/10), since the low incoming carry at x's center is1. G(x) emits at the final ordinary pair of the common output
  u=2d+1-10g,  v=r_(m-1)-1+g.
In y put A=h_(m-1), B=h_m, so l_m=A, r_(m-1)=2-A-B. The true even middle cut has l_(m+1)=h_(m+1)=s. Thus the final F paired difference u-v=A+10B-11s gives
  2d=9B+11(g-s).
If B=1, possible RHS are -2,9,20: none is an even integer in0..18. If B=0, only zero is possible, so d=0, g=s=0. Then u=1, v=1-A in0..1. Again all digits of the common output are at most2. This covers m=1 as above.

Finally every reflected sum of an integer with all digits <=2 is <=4, including a doubled odd center. The ordinary reverse-add is carry-free, yields symmetric digits with nonzero highest digit, and is an actual palindrome. The common output may or may not already be palindrome; in either case this alias cannot belong to an all-time safe orbit.

In particular the four all-high GF genealogies of anti-binary 9-quotients do not acquire a longer safe F alias. This proof does not exclude adjacent-width aliases with low or mixed shorter G sources, nor delayed coalescence. It is an original arithmetic proof, not a Lean kernel theorem.