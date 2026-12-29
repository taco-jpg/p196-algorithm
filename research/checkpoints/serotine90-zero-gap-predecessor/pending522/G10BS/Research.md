# SAME growing ancestor ports for the G10/11 history

Status: complete Lean source and full imported audits; independent review and
Root's native gates are still required.

The original21 actual196 premises are unchanged. The entire previous S/Q result
and the same six-witness ancestor contract remain literal. Put
B=columnSum b H and S=columnSum e J for those original witnesses.

For G3=10 or11, the selected S/Q result gives S3=11 and
S4 in{12,13,14,17,18}. Define delta=carry B(H-3),
epsilon=carry B(H-4), zeta=carry B(H-5). The new result gives:

- B3=9+9*delta and carry B4=delta.
- carry B3<=delta; delta=0 implies epsilon=0.
- B4=S4-9+9*epsilon and carry B5=epsilon.
- delta=(B3+epsilon)/10 and epsilon=(B4+zeta)/10.
- S4=18 implies (delta,epsilon,B4,zeta)=(0,0,9,0), or
  delta=epsilon=1 and B4=18.
- S4<=S5+10 and S5<=S4+1 on the SAME active B->S map.
- H>=8, J>=9, K>=9 and L>=10, derived from the existing widths and symmetry.

The complete original FiveSevenFourGrowingIncoming contract is retained, so
all earlier head/second/third ordinary and reflected ports remain available.

## Reuse of established results

The already accepted source7108dbaff69b0d3fc85bdc4ae66f112df61a0cf8 contains
private eleven_after_two and eleven_after_eleven. Their original constants are
referenced with the documented Lean name constructor, not reproved.
They supply the B3=9/18 alternatives from S3=11.

The accepted sourceb074a509c085e951b92e16d328cd078e86df54cb supplies both
growing_source_balance and growing_output_bounds. The former handles all
S4<18 cases with interior difference S4-9 in3..8. Only S4=18 has new
small arithmetic. The latter supplies the next-column bound directly.

The active-width strengthening uses S4>=12: at J=7 symmetry would give S4=S2=4;
at J=8 it would give S4=S3=11. Both contradict the retained lower bound.

## Exact artifacts

Raw module Earlier000TenElevenGrowingAncestorFifth:
source 481ca6c2c682c0c64f29f80be6ecccfa5aba87fe;
full7 audit 8eae677243c13aee1fba7e6afd39e825d90d6af3;
endpoint growing_ten_eleven_ancestor_fifth.

Actual module Earlier000Terminal100TenElevenGrowingAncestor:
source 011eb7ed39f2807634164f9511104307a3af4cb2;
full21 audit 9657e98430450fd0e5a391b6ca040058fd688389;
endpoint actual196000_terminal100_ten_eleven_growing_ancestor.

Author comparison 8061e13d2a00319ad2edc77627cf689be14e2db0:33/33.
Whole source/provider inputs 1f592251554253956eee9052df0b7c420a4a4422.
Both public proofs use zero omega calls. No Lean invocation, provider
rebuild/replay or Git ref mutation occurred in this author lane.

This connects the surviving G10/11 branch to its earlier head14 binary family
and constrains the next S column. It does not exclude the branch or resolve P196.
