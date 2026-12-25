# Source argument

Write the retained G as e::W and D2 as d::Z. The actual D2 reverse inlet-1 outlet 0 gives d ≤ 9. The complete phase8 equation, including terminal 16, gives d = (e+1)%10 + (18+(e+exitCarry W.reverse 0)/10)%10. Bounded G gives e ≤ 18 and the actual reverse carry at W is at most 1. For e ≥ 10 the equation forces d = e, contradicting d ≤ 9. Below 10 it forces e = 0 or e = 9.

Write the identical O as o::P. Its actual reverse outlet 1 gives (o+exitCarry P.reverse 0)/10 = 1. The aligned head is e = o%10 + (o+exitCarry P.reverse 0)%10. The bounds and e ∈ {0,9} leave precisely (o,exitCarry P.reverse 0,e) = (9,1,9), (10,0,0), or (14,1,9).

The physical consumer obtains D.second = 13 from the already supplied nine-row state and consumes FollowingCarry's existing port theorem. The two phase8 cons identities peel the original E twice, preserving terminal 16. All original witnesses, terminal words and 73 result fields remain in their original order; the new suffix relation is field 74.

The empty O case is rejected by its actual inlet-0 reverse outlet 1. The empty D2 case is rejected by its actual inlet-1 reverse outlet 0. No missing tails are reconstructed.
