# Actual anti-binary quotient role transfer from 9 to 99

Let f(n)=n+rev(n) with true decimal widths. Let d=2h>=4, U_j=(10^j-1)/9. Let X be a padded d-digit binary decimal word, X+R_d X=U_d, with units bit0; put H=U_d-X=R_d X. Assume X has a 1->0 switch reading from least significant to most significant bit (equivalently it is not the monotone word 1^h 0^h in usual decimal order). Let a>=1 be its initial low-order zero-run, so its top a bits are1 and the preceding bit is0.

Set
  B0=6H+5X,
  P=H+10X,
  B2=2H+9X+11*10^(d-a)*U_a,
  C=2H-X-U_a+11*10^(d-a)*U_a.
Then the original actual trajectory is
  n0=9B0 -> n1=9P -> n2=9B2 -> n3=99C,
with physical calendar FGG, widths d+1,d+1,d+2,d+3, and all four rows nonpalindromic. The arbitrary anti bit tape survives in the coefficients of C, including the variable top run.

## Reversal identity for 9B

For B of true width e, digits b_i (zero outside), write its signed decimal coefficients for 9B as b_(i-1)-b_i, i=0..e. Normalize with borrow bits w_0=w_(e+1)=0 and w_(i+1)=[b_(i-1)-b_i<w_i]. Put W=sum_{i=1}^e w_i 10^(e-i). The (e+1)-padded reversal of 9B is -9R_e(B)+99W, by direct reflection of signed coefficients and borrow correction. If actual 9B has full width e+1, its next quotient by9 is B-R_e(B)+11W. If it has short width e (top padded zero), it is B+(11W-R_e(B))/10. Actual widths below are checked before using either expression.

## First step

B0 digits are6 on H,5 on X. Its units6 start a borrow; on high runs borrow is1, on low runs0; since starts high, w_(i+1)=H_i at every ordinary digit, so W=X. Its top digit5 is in a low run, no borrow into top, hence n0 leads5, has width d+1, and units4 (nonpalindrome). Full formula gives P=H+10X. This is a palindrome of width d+1, because reflection interchanges H and10X. Its actual digits p_i=1-x_i+x_(i-1) for 0<=i<d, and p_d=1. These are0,1,2; p_i=2 exactly at 1->0 bit switches, so P is not binary by hypothesis.

## Second step

The borrow bits for 9P, entering from units, are b_i=w_(i+1)=1 for i<a, and x_(i-1) for a<=i<=d. At each transition 0->1 of x, p_i=0 and b_i=0; each 1->0 gives p_i=2 and b_i=1. In a constant run the first p_i=1 after the marker either rises from0 (borrow1) or falls from2 (borrow0), and then inherits; for a one-bit run the next marker directly switches. Initial p=1 gives borrow1 until the first 0 marker. At the extra top p_d=1 the borrow is1 (either a rise from0 or inherited from1). Thus 9P is short, width d+1. The reversed borrow is W1=H+10^(d+1-a)U_a: the unreversed tape is 10X+U_a in width d+1. The short formula yields
  P+(11W1-P)/10 = 2H+9X+11*10^(d-a)U_a =B2.
n1 cannot be palindrome because f(n1)=2n1 would force W1=P, but W1 is binary and P has digit2. In usual digit order B2 has top run 2^a, then one zero, then the lower d-a digits with value2 on H and9 on X. This follows by adding coefficient 11 to the terminal a high bits of 9X, giving 20*U_a shifted. Its width is d+1, units2, top2. The original 9B2 is full (leading at least1 since top coefficient2 minus a borrow bit), width d+2, leading at most2, units8; hence nonpalindrome.

## Third step

On B2's lower d-a digits, borrow follows x after the first strict switch, with an initial a ones instead of zeros; the inserted zero switches off, then its top 2^a run switches on. Therefore unreversed borrow is X-10^(d-a)U_a+U_a+10^(d-a+1)U_a. In width d+1,
  W2=10H-9U_a+10^(d+1-a)U_a,
  R_(d+1)B2=20X+90H-88U_a.
Apply the full formula:
  B2-R_(d+1)B2+11W2
  =22H-11X-11U_a+121*10^(d-a)U_a =11C.
Thus n3=99C exactly. Normalize C=2H-(X-10^(d-a)U_a)-U_a+10^(d-a+1)U_a. It has top 1^a, one zero, and lower signed digits +2 on H, -1 on X, except initial a digits +1. Each negative run normalizes to9 then8's, the following positive run starts1 then2's. The final lower bit is H so no borrow crosses the inserted zero. Consequently C has width d+1, units1. For a>=2 its leading11 ensures 99C has full width d+3. For a=1, the last lower H-run either has length>=2, giving prefix102, or length1, giving prefix101 followed by8 or9: a nonmonotone X guarantees a preceding interior X-run and d>=4. Thus C>=1.018*10^d in either case, so again 99C has full width d+3 and leading1 (since C<2*10^d). n3 units9, hence nonpalindrome. The physical calendar is FGG as claimed.

## Excluded monotone case and scope

If X has only its initial 0->1 switch (no 1->0), then P is a binary palindrome. For that case 9P is an actual palindrome (the short formula gives 2P). Thus the nonmonotone hypothesis is essential, not a cosmetic exclusion. Similarly disjoint separated high/low support islands yield a binary palindrome P and fail at that step. The result above is a finite all-parameter safe role transfer, not a recursive return or Lychrel proof; in particular no claim is made about the later orbit of 99C.
