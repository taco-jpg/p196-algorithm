# Mixed-local-width signed decimal oracle

This extends [NonuniformSignedOracle.lean](NonuniformSignedOracle.lean) to independently chosen positive local decimal widths. It is intended for exact auditing of contact and residual transport, including a one-digit residual split off from an old longer amplitude. There is **no** common minimum width other than one digit.

For local widths w_i=p_i+1, set P_i=10^w_i, R_i(c)=paddedReverse w_i c, K_i(c)=P_i+R_i(c)-R_i(c-1), and S_i=product of the P_j for j>i. Each signed coefficient is x_i-y_i, with exclusive nonnegative x_i,y_i<P_i. The positional value is N=sum_i (x_i-y_i) product_{j<i} P_j. The subtraction carry bits b_i are the actual bits given by (b_i=1) exactly when (x_i<y_i+b_{i-1}), with b_-1=0 and b_d=0.

The top guard is now exact, not a stronger conservative bound: x_d minus the actual incoming borrow must be at least 10^(w_d-1). The highest coefficient is accordingly positive and its normalized block has precisely w_d digits, including possible leading powers of ten when the incoming bit is zero. The full width is the sum of local widths.

The original reversal identity is
```
R10(N) = sum_i S_i * (R_i(x_i) - R_i(y_i)
                       + K_i(x_i+y_i)*(b_i-b_(i-1))).
```
The exact signed terms are formalized as nonnegative balances. For each normalized block t_i, the elementary equality is
```
R_i(t_i) + R_i(y_i) + K_i(x_i+y_i)*b_(i-1) + b_i
  = R_i(x_i) + P_i*b_(i-1) + K_i(x_i+y_i)*b_i.
```
Weighting by S_i cancels each outgoing borrow term with the adjacent incoming term. No signed reversal is approximated, and the actual top and canonical decimal width are proved. A necessary-and-sufficient palindrome balance is also proved. The theorem does not prove a recurrent family; using a changed local-width representation still requires valid coefficients and the exact top condition.

## Verification
Exact file [MixedWidthSignedOracle.lean](MixedWidthSignedOracle.lean), Git blob edd646c903e354e5134afe42e0ced4306b792314. Independent strict Lean 4.19 and official lean4checker PASS. Five endpoints local_rev, true_width, numeric_oracle, step_oracle, palindrome_iff_balance use only propext and Quot.sound. No sorry, admit, native_decide, or changed original reverse-add operation.
