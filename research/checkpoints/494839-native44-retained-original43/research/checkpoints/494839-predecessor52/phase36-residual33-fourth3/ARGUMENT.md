# Residual36 / actual33 fourth3 exclusion

Status: complete Lean source; independent review, compilation, official replay and axiom audits pending.

Let Q_s be the SAME original row at b+s, and H_s(k) its actual highCarry at depth k. The original capsB assumption is unchanged, with b independently0,80 or160. No relation between unknown rows on different laps is imposed.

## Generic physical contradiction

Assume Q31.take5=[8,10,10,9,11], H31(5)=0, Q33.take4=[10,3,2,3], H33(4)=0 and Q34[4]=10.

1. The exact31 depth5 edge yields Q32.take5=[18,1,2,0,3].
2. The33 depth5 edge, together with its actual H33(4)=0, forces Q33[4]=5 and H33(5)=0.
3. The moving32 depth6 edge then forces Q32[5]=2 or11.
4. The31 depth6 edge and H31(5)=0 therefore force (Q31[5],H31(6))=(0,1) or(5,0). The y=9 wrap case is explicitly excluded in the scalar proof.
5. Existing Terminal31ThirdTenEarlier gives SAME Q30.take3=[15,4,6]. The actual30 depth6 output has fourth9 and fifth11. Its fourth equation forces Q30[3]=3 or12; its fifth equation forces Q30[4]=8 or17.
6. The actual30 sixth output is (z+L)%10+(x+(z+c)/10)%10. Here x=8 or17, z<=18 and c<=1. Its second summand is at least7, so Q31[5]>=7. This contradicts both possibilities from4.

All exterior carry values are obtained from caps_window_partial_edge and high_carry_step on the SAME complete rows. There is no free replacement carry or additional width assumption.

## Residual36 wrapper

From Q36.take5=[13,17,3,1,15] and Q33.take4=[10,3,2,3], the existing fourth-refined disjunction gives Q31.take4=[8,10,10,9], H31(4)=1 and H33(4)=0. The exact fourth9 fifth profile at W=3 gives Q31.take5=[8,10,10,9,11] and H31(5)=0.

The actual33 depth4 edge gives Q34.take4=[1,7,4,6]. The original residual36 earlier-history theorem lists five possible Q34.take5 prefixes. Three have fifth10; the two fifth1 prefixes conflict with this actual four-cell prefix. Hence the generic contradiction applies without any extra public carry or fifth-cell premise.

This excludes one entire case of the residual36 history. It does not exclude the two other histories, decide P196, or establish entry of ordinary196 into this caps family.
