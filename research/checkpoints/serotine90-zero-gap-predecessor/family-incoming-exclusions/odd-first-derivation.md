# Actual four-edge ancestry obstruction for10,10,18,{0,9}

Status: algebraic derivation/source preparation; no native acceptance.
Planned module: P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion.
Sole Foundation import; one planned audit ten_ten_eighteen_zero_or_nine_has_no_four_predecessors.

For one actual admissible source a, width L>=4:
x_i=a(i), l_i=carry a i, h_i=carry a(L-i).
All ports are actual shared carry values, each<=1.
l_(i+1)=(x_i+l_i)/10; h_i=(x_i+h_(i+1))/10.
The next right digit is d_(i+1)=(x_i+h_(i+1))%10.
NG output y_i=(x_i+l_i)%10+(x_i+h_(i+1))%10.
G output y_i=(x_i+l_i)%10+d_i, d_0=1.
These are the existing Foundation folded carry/emission/delay APIs.

Necessary nongrowth prefixes:
10,10,18,9 <- 5,5,9,4, low cuts1..4=0000, high cuts1..4=0001.
10,10,18,0 <- 5,5,9,0, low/high cuts1..4=0000.
5,5,9,4 <- 2,12,14,1, low cuts=0110, high cuts=1101.
2,12,14,1 <- 1,6,7,0, low cuts=0000, high cuts=0001.
NG output outer1 forces source outer0, contradicting positivity.
NG output5,5,9 first forces source2,12,14 and inlets low1/high0 at column3.
Those inlets cannot emit0, so5,5,9,0 has no NG predecessor.

Growth exclusions:
- Outer10 forces x0=9, high1=1, low1=0, delay1=0.
  Thus second output<=9; it cannot equal10.
- Outer2 forces x0=11, low1=1, delay1=1+high1<=2.
  Thus second output<=11; it cannot equal12.
- Into5,5,9: x0=14, low1=1. If high1=0 then x1=0, low2=0;
  the third output gives x2=9 or18. If high1=1 then x1=9,
  high2=1, low2=1 and x2=18. In every case delay3>=8,
  so the fourth output is neither0 nor4.
- Into1,6,7: x0=10, low1=1. The second output gives
  (high1=0,x1=5) or(high1=1,x1=14).
  The third output gives x2=2 when high2=0, or11 when high2=1.
  Thus delay3>0 and the fourth output cannot be0.

The stronger intermediate claims x1=9 alone for G559, or source10,14,11
alone for G167, are not used. They omit actual reflected-carry branches.
Current_gaps independently confirmed these retained alternatives.

Public assembly:
five supplied functions a0..a4, widths L0..L4, Admissible L0 a0,4<=L0.
Each supplied edge has its actual width equality L_(r+1)=nextWidth a_r L_r
and complete finite nextColumns equality below L_(r+1).
The final row has first3 coefficients10,10,18 and fourth0or9.
Admissibility transports through existing admissible_next/admissible_congr;
widths never decrease. If fourth0, the first two reverse steps already
contradict5,5,9,0. If fourth9, three forced NG prefix steps reach1,6,7,0,
which has no fourth predecessor under either actual clock.

No terminal bits are assumed in the public statement. No existence,
actual196 reachability, first-hit, globally-small coefficient or alltime
claim is introduced. This is source-only finite-ancestry reasoning, with
no inverse census, DP expansion, payload, replay, native or ref mutation.
