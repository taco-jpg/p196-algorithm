# Partial surviving v=1 history

Status: SOURCE_ONLY, UNCOMPILED. The three new fifth-cell joins and the four-cell growing-source proof are complete Lean proof terms in this checkpoint. The actual-orbit attachment theorem remains unwritten. VoneIncomingHistory is a proposed contract, not an existence assertion.

The supplied actual prefix is [11,8,15,7+9*w,9*u], with w,u in {0,1} and u<=w. The intended SAME-row history is:

[11,8,15,7+9*w,9*u]
 -> NG [5,14,7,3+5*w,10*(1-w)+4*u]
 -> NG [2,17,3,1+3*w,15*(1-w)+2*u]
 -> NG [1,8,11,10+w,7+2*w+u]
 -> G [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z].

Original first-four theorems and scalar inverse/zero-port contracts are reused directly. The new joins use the original lower and reverse ports from all five literal constructors. The last growing source uses tail4.outer_carry, including the nil-terminal port. No arithmetic census replaces those contracts.

Remaining proof: consume the supplied first NG PreviousColumnRow; derive all later actual canonical predecessors through the original factories; prove the last growing source width >=9 using reflected positions at widths5,6,7,8; preserve the supplied first predecessor in the contract. Then extend the already preserved GrowingSevenBitRootHistory without rerooting or changing caller room/clock assumptions.

The original V0 exclusion/source dependency is final8022a1093706a43b9dd8ea508298008bacf910e7, under sole independent whole-source review. No V0 or V1 native acceptance is claimed. P196 remains open.
