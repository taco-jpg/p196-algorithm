# Exact lower-width GF genealogy of anti-binary 9-quotients

Let U_d=(10^d-1)/9; take padded d-digit H and X=U_d-H=R_d H binary decimal words, H units1. Assume every run of H has even length. Since anti-reflection gives a switch at the middle, d=2m is divisible by4 and m even. Let integers a,c satisfy a+c=11, 6<=a<=9 (so c in2..5), D=a-c in{1,3,5,7}. Define target
  N=9(aH+cX).
For i=0,...,m-1 write h_i for H's bit at position i from low end, and
  r_i=c-1+D*(1-h_i) if i even,
  r_i=c-1+D*h_i     if i odd.
Let A be the literal decimal numeral with high block r_0 r_1 ... r_(m-1), followed by m copies of9. Then the exact ordinary trajectory is A --G--> f(A) --F--> N. A has width d, the other two numbers width d+1. All three states are nonpalindromes. This provides arbitrary-width earlier ancestors of one width less; it is not recursive ancestry to a common bounded root.

## True digits of N

B=aH+cX has digit c+D h_i, with low end high a, top end low c. Normalize 9B=(10-1)B using ordinary borrow bits w_(i+1) for signed difference b_(i-1)-b_i. At i=0 the borrow starts1; at each rise it becomes1, each fall0; inside a constant run it persists. Hence w_(i+1)=h_i. N has low digit 10-a=c-1, high extra digit c, and interior digit
  N_i=(10-D)h_i+(D-1)h_(i-1)  for 1<=i<d.
In particular N is a true positive width-(d+1) nonpalindrome.

## Exact prior F raw row

The folded ordinary sums at the previous width-(d+1) row are q_0=c-1 and
  q_i=9+D(h_(i-1)-h_i), 1<=i<m,
with true doubled center c_mid=9-D+2D h_(m-1) (even, in2..16). Use boundary l_0=hcarry_0=0 and all inward ordinary cuts l_i=1-h_(i-1), hcarry_i=h_(i-1) for 1<=i<=m. At each ordinary pair the outputs are q_i+l_i-10l_(i+1), q_i+hcarry_(i+1)-10hcarry_i. For i=0 these equal c-1 and c. For i>=1 the outputs agree with N_i and N_(d-i) from the formula above, using h_(d-i)=1-h_(i-1), h_(d-i-1)=1-h_i. Each expression lies0..9; hence each prescribed binary carry is the actual carry. At the true center c_mid+l_m-10hcarry_m = (10-D)+(2D-11)h_(m-1)=N_m. Thus this is an actual F map to N.

## G birth from the width-d source

A has ordinary sums q^A_i=9+r_i in10..17, all strict high. The G carries are matched11 at every interior cut, with low boundary0 and high overflow1. Its outer low emitted digit r_0-1=c-2, high emitted digit r_0=c-1, and every other ordinary pair emits r_i on both sides. Folding the true grown row gives outer q'_0=1+(c-2)=c-1, and interior q'_i=r_i+r_(i-1).

Since each bit run has even length, h_i=h_(i-1) when i odd, and every switch is at an even index. At odd i the two residues sum (c-1)+(a-1)=9; at even i their sum is 2(c-1)+D(1-h_i+h_(i-1))=9+D(h_(i-1)-h_i). These are exactly the prior F row. Because m even, the last i=m-1 is odd, so the actual grown center digit (the old innermost high emission) is r_(m-1)=c-1+D h_(m-1). Its double is 2(c-1)+2D h_(m-1)=9-D+2D h_(m-1), exactly the required center. Thus f(A) has the complete actual folded row and f(f(A))=N.

A has high digit c-1 and low digit9, so is nonpalindrome. The intermediate G row has at its first inner ordinary pair low/high emissions r_1=a-1 and r_0=c-1, unequal since D>0; this also certifies safety in the c=3 case where the outer digits both equal1. N's outer digits c and c-1 differ. No palindrome claim after N; for a=6,c=5, the separately proved nonmonotone anti-tape family supplies a subsequent finite FGG bridge to a 99-quotient.

The proof uses literal original carry arithmetic, no changed widths or clocks, and no Lean kernel verification yet. Scope is finite genealogy, not existence of a Lychrel number.