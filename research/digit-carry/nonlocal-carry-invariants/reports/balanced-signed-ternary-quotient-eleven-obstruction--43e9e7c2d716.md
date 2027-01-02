# No all-time balanced signed-ternary decimal quotient of11

This is a different, signed representation from a nonnegative digit palette. It does not exclude any larger signed alphabet or the original Lychrel conjecture.

Let positive K have exact signed decimal representation \(K=\sum_{i=0}^{m-1}a_i10^i\) with \(a_i\in\{-1,0,1\}\), leading \(a_{m-1}=1\). Such a representation, if it exists, is unique (compare units mod10 and inductively divide); the leading coefficient dominates the lower ones, so positivity is consistent. We show that an ordinary reverse-add orbit N=11K cannot keep such a representation for every quotient K.

Normalize the product N=11K in actual decimal digits. Its uncarried coefficients are \(a_i+a_{i-1}\), i=0..m, with a_-1=a_m=0. Let c_i in{0,-1} be the signed borrow into the i-th position, c_0=0, and b_i=-c_i in{0,1}. The normalized digit is a_i+a_(i-1)+c_i-10c_(i+1); there can be no positive carry since the uncarried maximum is2. Also b_(m+1)=0. The top normalized position m is 1-b_m. If b_m=0, N has true width m+1. If b_m=1, the preceding raw coefficient 1+a_(m-2) must be0 and its incoming borrow -1 (otherwise its outgoing borrow could not be1); the preceding actual digit is9, so N has true width m exactly. This accounts for physical leading zeros in the signed product.

Put \(R_a=\sum_{i=0}^{m-1}a_i10^{m-1-i}\) (signed coefficient reversal, not ordinary numeric reversal) and \(B=\sum_{j=1}^m b_j10^{m-j}\). Reversing the normalized product in padded width m+1 gives
\[
R_{m+1}(N)=11R_a+99 B
\]
because the reverse contribution of the decimal carry polynomial is -99 times the reversed signed borrow tape. Thus ordinary reverse-add and division by11 give exactly
\[
K'=\begin{cases}K+R_a+9B,&b_m=0;\\
K+(R_a+9B)/10,&b_m=1.
\end{cases}
\]
The division by10 in the second line removes precisely the zero appended by reversing a padded leading zero.

For the first line the signed unnormalized coefficient at i is a_i+a_(m-1-i)+9 b_(m-i). Suppose K' again has signed digits in{-1,0,1}. In any such normalization the auxiliary carries are forced to be0 or1: by induction from the units carry0, if b_(m-i)=0 the coefficient with incoming carry is between -2 and3, so a signed residual in{-1,0,1} requires outgoing0. If b_(m-i)=1, it is between7 and12, so a valid residual requires outgoing1. This proves that the outgoing carry is precisely b_(m-i), not a free model choice. It follows that the new units coefficient is a_0+1 because a_(m-1)=1 and b_m=0. Hence a_0=1 is impossible. The carry into position m is b_1, which is1 exactly if a_0=-1, by product normalization at the units. For a_0=-1 the new width is m+1, units0, leading1. For a_0=0, b_1=0, the top coefficient at m-1 is 1+b_2 (with b outside the original range zero); validity forces b_2=0, so new width remains m, units1, leading1.

For the second line b_m=1 the signed units coefficient of R_a+9B is 1+9=10. Dividing by10 gives a constant extra1 and all other terms of degree at most m-2. The coefficients at lower positions of K' still consist of a sum of at most two signed digits, one contribution9b, and the single extra1 at the units; any valid normalization again has carries only0 or1 (from the indicated coefficient ranges). At the top position m-1 the unnormalized coefficient is just1 from K, and adding an incoming carry0/1 gives1 or2. Validity in the signed alphabet forces1 with outgoing0. Thus this branch cannot increase signed width.

Consequently the **only** way the signed width can grow in any valid step is b_m=0, a_0=-1. The corresponding actual N has leading1, units9 (since 11K mod10 agrees with a_0 mod10); its exterior raw sum10 forces true G, without any assumption on the middle or center. K' then has width m+1 and units0. The new actual N' has true width m+2 by growth, so its own product must also be in the b_top=0 branch. If one more valid quotient occurs, its signed width remains m+1 and its units become1. The actual N' had leading1, units0, hence exterior raw sum1 forces true F. The resulting N'' must therefore still have width m+2, so its product is again b_top=0. But signed units1 make the next quotient impossible in the b_top=0 branch by the forced normalization rule above.

Any infinite positive reverse-add orbit grows unbounded in numeric value, since rev(N)>0, so if its quotient K always had bounded signed width its value would be bounded, a contradiction. In an all-time signed-ternary orbit some width increase would therefore occur, and we have just proved that every such increase forces exit from the palette within the next two clocks. No all-time signed-ternary quotient11 orbit exists.

The proof is independent of any symbolic periodic body or cap assumption; actual product widths and the head growth decisions are included. It is only a no-go for this particular quotient alphabet.
