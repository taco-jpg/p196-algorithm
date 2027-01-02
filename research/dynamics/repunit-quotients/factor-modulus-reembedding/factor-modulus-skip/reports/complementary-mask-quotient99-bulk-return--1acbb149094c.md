# Complementary binary-mask quotient99 bulk-return macro

Finite bridge only; no recurrence or decimal Lychrel existence is asserted.

Let (x=10), and interpret integer polynomials at x. Let B be a binary decimal word of even length m, starts 1 and ends 0, whose padded reversal R satisfies B+R=U_m=1+x+...+x^{m-1}. (Thus B is complement-reflected.) Assume every run of either bit has length at least 3 and at least four runs occur. Let r be its initial LSD zero-run length, equal to the final MSD one-run length; let U=U_r, H=x^{m+1-r}U, B_h=H/x and J=m-r. Define the nonnegative integer E0=4B+6R, and n_i=f^i(99E0) for true unpadded decimal reverse-add f.

Then the actual four clocks F,G,F,G give n_i=99 E_i, with
~~~~
E0 = 4B+6R
E1 = 8B+2R
E2 = 6B+4R+H
E3 = -34B+44R+11H-U
E4 = 31B+87R+12H-2U-x^m.
~~~~
Actual widths m+2,m+2,m+3,m+3,m+4. All five n_i are nonpalindromic under the stated >=4 run assumption. The two-run case is excluded: n1 is a palindrome then.

## Exact signed normalization and true reversal

For E a signed coefficient word of length l, set q=(x^2-1)E, degree d=l+1. Put beta_{-1}=0 and
~~~~
beta_i = -floor((q_i-beta_{i-1})/10),
digit_i = q_i-beta_{i-1}+10 beta_i.
~~~~
These are the true 0..9 digits; beta is a signed integer, not necessarily binary. For all rows below beta_d=0 and the leading digit either nonzero or drops exactly one position. Let Bstar=sum_{i<d} beta_i x^{d-1-i}; R_l reverses the signed polynomial at its declared length. Reversing the normalization identity with padded length d+1 gives
~~~~
Rpad(99E) = -99 R_l(E)+99 Bstar.
~~~~
Indeed reversed q is -(x^2-1)R_l(E), and the two borrow terms yield -Bstar+100 Bstar. Thus E_next=E-R_l(E)+Bstar when there is no top drop, and E_next=E+(Bstar-R_l(E))/10 when the top digit is zero and the next digit is nonzero. This uses literal reversal, not a padded surrogate.

Below B and R as polynomials have length m, coefficients b_i and 1-b_i, both zero outside that interval. The first three signed E representations are
~~~~
E0=4B+6R (length m)
E1=xB-2(B-R) (length m+1)
E2=xB-4(B-R)+H (length m+1)
E3=xB-4(1+x)(B-R)+(1+x)H-U (length m+2).
~~~~

### Clock 0
For E0 plateau coefficients are 4 and 6, q lag-two differences change sign at each switch. With all runs >=3 the signed borrow word is exactly R on indices 0..m-1 and zero at m. Initial LSD digits6 force borrow1, each transition resets for two columns and then retains it. Bstar=xB. The true top digit is4, hence no drop. E1=E0-R_m(E0)+xB=xB-2(B-R).

### Clock 1
For E1 on b=0/1 plateaux, coefficients 2/-1. At 0->1 switch s the first coefficient is -2, then -1; at 1->0 first coefficient is3, then2. The lag-two q sign resets to the previous b at s,s+1, then reverses at s+2 (overshoot), and retains; q_s,q_{s+1} are positive for 0->1 and negative for 1->0. Hence beta_i=b_{i-2} for i>=r, including i=m,m+1, while initial beta_i=1 for i<r. This is beta=x^2B+U at declared m+2 positions. Its reflection is R+xH. The top signed coefficient is1, beta_{m+1}=1, so top zero; next digit is8 at m+1 since q_{m+1}=-1,beta_m=beta_{m+1}=1. Therefore E2=E1+(R+xH-R_{m+1}(E1))/x=xB-4(B-R)+H.

### Clock 2
For E2 plateau coefficients 4/-3, 0->1 first coefficient -4, 1->0 first coefficient5. The analogous switch reset occurs for s,s+1 then reverses s+2. The final high run begins at J: e_J=-4,e_{J+1}..e_{m-1}=-2, e_m=2 (H adds 1). Its lag-two differences at J,J+1 positive, at J+2 negative; it then retains beta1 through index m+1. This is true even r=3. Thus beta=x^2B+U again, Bstar=R+xH. Top digit2-1=1, no drop. Reflection of E2 is R+4x(B-R)+U; subtracting and adding Bstar gives E3 as above.

### Clock 3
For E3 plateau coefficients b=0/1 are 8/-7. At a switch 0->1, e_s=0 then -7; 1->0, e_s=1 then8. For 0->1 q_s,q_{s+1},q_{s+2}=8,15,7, with incoming beta1: beta=0,-1,0, then0. For 1->0 q=-8,-15,-7, incoming beta0: beta=1,2,1, then1. At adjacent length-three runs this remains true: q at the next switch uses the previous steady coefficient e_{s+1}; the earlier beta at s+2 has already returned to the plateau. Thus the interior borrow is R+x(1-x)R, giving an extra ±1 one column after switches.

Initial low run: e0=3,e1..e_{r-1}=7, beta remains1. The first switch's q=7,14,7 instead of8,15,7; it yields the same beta0,-1,0. The initial polynomial R+x(1-x)R would have an extra +1 at index1, so subtract x.
Final high run at J: e_J=0,e_{J+1}=-6,e_{J+2}..e_{m-1}=-5,e_m=-1,e_{m+1}=1. At J,J+1,J+2 beta=0,-1,0 as usual. At J+3 the q value becomes negative (r=3: J+3=m gives q=-5); beta resets1 and remains through m+2. For r>=4, q_{J+3}=-1 then plateau0, followed at m,m+1,m+2 by negative q values. Hence
~~~~
beta3=(1+x-x^2)R-x+x^(J+3)U.
~~~~
Its reflection over degree m+2 is (x^3+x^2-x)B-x^(m+1)+U. The top signed coefficient1 loses beta_{m+2}=1; q_{m+2}=-1 and beta_{m+1}=beta_{m+2}=1 give next digit8. Thus top drop exactly one. Reverse the displayed E3 at length m+2:
~~~~
R_{m+2}(E3)=xR+4x(1+x)(B-R)+(1+x)U-xH.
~~~~
The true drop formula gives
~~~~
E4=(x^2+2x-1)B-R-8(1+x)(B-R)+(x+2)H-2U-x^m,
~~~~
which at x=10 equals the claimed 31B+87R+12H-2U-x^m.

## Safety and exact widths

Write B=B_h+L, R=U+R_L. Then L>0 by >=4 runs and L<10^{m-r}/9, B_h>=10^{m-r}. The pallet E_i=99 denominator is fixed, so palindrome iff E_next=2E (where next is literal). The first four differences are:
~~~~
E1-2E0=-10R <0
E2-2E1=H-10B=-10L <0
E3-2E2=44B_h+36R_L-46L+35U >0
E4-2E3=-B_h+99L-R-x^m <0.
~~~~
The latter is negative since 99L<11*10^{m-r}<=.011x^m (r>=3). The final E4 has units5 (87R-2U mod10), so n4 units5. Also B_h/x^{m-1} in [1.11,1.112], B< x^m/9, H=10B_h, R<10^{m-r}/9, U<x^r/9; since m>=2r+6 for >=4 runs, these give 15*x^m < E4 <16*x^m. Hence 99E4 has m+4 digits and leading1, not pal. Initial n0 with top digit4 has m+2 digits; n1 drops from nominal m+3 to m+2; n2 top1 has m+3; n3 drops from nominal m+4 to m+3. All width statements exact.

## Bulk return and unresolved seam
Away from endpoint caps E4=31B+87R=4B+6R+(x-1)(3B+9R). The normalized plateau digits are again 4/6. At an ordinary 0->1 switch this derivative adds6 to the first4, yielding digits0,5 then4 (carry1 at first column). At a 1->0 switch it subtracts6 from first6, yielding0 then6. The endpoint stock 12H-2U-x^m is additional. This is an arbitrary payload finite F,G,F,G bridge, not an inductive return; the defects and cap must be repaired for a recurrence.