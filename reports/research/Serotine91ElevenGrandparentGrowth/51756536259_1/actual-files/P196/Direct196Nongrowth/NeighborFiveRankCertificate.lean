import P196.Agent104P620Witness.PrefixInverse
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete executable predecessor rows for eight new five-column roots.
This excluded source reuses the existing SevenColumn checker; no orbit
exclusion is claimed before actual-source transport and native acceptance. -/
namespace P196.Direct196Nongrowth.NeighborFiveRankCertificate
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def rankTree : RankTree :=
(RankTree.node 3151638 [5,3,9,5,13] 2
  (RankTree.node 2816455 [2,11,11,15,9] 1
  (RankTree.node 2660041 [1,7,15,10,3] 5
  (RankTree.node 2646452 [1,5,15,16,18] 0
  (RankTree.node 2637915 [1,4,11,4,12] 0
  (RankTree.node 2637912 [1,4,11,4,9] 0
  (RankTree.node 2637505 [1,4,10,2,1] 0
  (RankTree.node 2637504 [1,4,10,2,0] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2637506 [1,4,10,2,2] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2637914 [1,4,11,4,11] 0
  (RankTree.node 2637913 [1,4,11,4,10] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2637936 [1,4,11,5,14] 0
  (RankTree.node 2637934 [1,4,11,5,12] 0
  (RankTree.node 2637917 [1,4,11,4,14] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2646451 [1,5,15,16,17] 0
  (RankTree.node 2646450 [1,5,15,16,16] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 2646862 [1,5,17,0,10] 0
  (RankTree.node 2646457 [1,5,15,17,4] 0
  (RankTree.node 2646454 [1,5,15,17,1] 0
  (RankTree.node 2646453 [1,5,15,17,0] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2646861 [1,5,17,0,9] 0
  (RankTree.node 2646462 [1,5,15,17,9] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2646866 [1,5,17,0,14] 0
  (RankTree.node 2646865 [1,5,17,0,13] 0
  (RankTree.node 2646863 [1,5,17,0,11] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2660040 [1,7,15,10,2] 5
  (RankTree.node 2660039 [1,7,15,10,1] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 2799388 [2,9,2,10,4] 1
  (RankTree.node 2798568 [2,9,0,5,1] 1
  (RankTree.node 2660066 [1,7,15,11,9] 5
  (RankTree.node 2660043 [1,7,15,10,5] 5
  (RankTree.node 2660042 [1,7,15,10,4] 5
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2660068 [1,7,15,11,11] 5
  (RankTree.node 2660067 [1,7,15,11,10] 5
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2798571 [2,9,0,5,4] 1
  (RankTree.node 2798570 [2,9,0,5,3] 1
  (RankTree.node 2798569 [2,9,0,5,2] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2799387 [2,9,2,10,3] 1
  (RankTree.node 2799385 [2,9,2,10,1] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 2816442 [2,11,11,14,15] 1
  (RankTree.node 2799427 [2,9,2,12,5] 1
  (RankTree.node 2799426 [2,9,2,12,4] 1
  (RankTree.node 2799393 [2,9,2,10,9] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2816441 [2,11,11,14,14] 1
  (RankTree.node 2799430 [2,9,2,12,8] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2816447 [2,11,11,15,1] 1
  (RankTree.node 2816444 [2,11,11,14,17] 1
  (RankTree.node 2816443 [2,11,11,14,16] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2816450 [2,11,11,15,4] 1
  (RankTree.node 2816449 [2,11,11,15,3] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))
  (RankTree.node 3149926 [5,3,4,10,11] 2
  (RankTree.node 3121042 [4,18,0,10,7] 2
  (RankTree.node 2817285 [2,11,14,2,3] 1
  (RankTree.node 2817282 [2,11,14,2,0] 1
  (RankTree.node 2817246 [2,11,14,0,2] 0
  (RankTree.node 2817245 [2,11,14,0,1] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2817248 [2,11,14,0,4] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2817284 [2,11,14,2,2] 1
  (RankTree.node 2817283 [2,11,14,2,1] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2817291 [2,11,14,2,9] 1
  (RankTree.node 2817289 [2,11,14,2,7] 1
  (RankTree.node 2817288 [2,11,14,2,6] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3121039 [4,18,0,10,4] 2
  (RankTree.node 3121038 [4,18,0,10,3] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 3122659 [4,18,5,0,9] 2
  (RankTree.node 3122653 [4,18,5,0,3] 2
  (RankTree.node 3121044 [4,18,0,10,9] 2
  (RankTree.node 3121043 [4,18,0,10,8] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3122658 [4,18,5,0,8] 2
  (RankTree.node 3122654 [4,18,5,0,4] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3122744 [4,18,5,4,18] 2
  (RankTree.node 3122737 [4,18,5,4,11] 2
  (RankTree.node 3122736 [4,18,5,4,10] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3149925 [5,3,4,10,10] 2
  (RankTree.node 3149924 [5,3,4,10,9] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 3151545 [5,3,9,0,15] 0
  (RankTree.node 3149941 [5,3,4,11,7] 2
  (RankTree.node 3149931 [5,3,4,10,16] 2
  (RankTree.node 3149930 [5,3,4,10,15] 2
  (RankTree.node 3149929 [5,3,4,10,14] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3149938 [5,3,4,11,4] 2
  (RankTree.node 3149937 [5,3,4,11,3] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3151540 [5,3,9,0,10] 0
  (RankTree.node 3149943 [5,3,4,11,9] 2
  (RankTree.node 3149942 [5,3,4,11,8] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3151542 [5,3,9,0,12] 0
  (RankTree.node 3151541 [5,3,9,0,11] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 3151625 [5,3,9,5,0] 2
  (RankTree.node 3151553 [5,3,9,1,4] 1
  (RankTree.node 3151552 [5,3,9,1,3] 1
  (RankTree.node 3151546 [5,3,9,0,16] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3151558 [5,3,9,1,9] 1
  (RankTree.node 3151557 [5,3,9,1,8] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3151629 [5,3,9,5,4] 2
  (RankTree.node 3151627 [5,3,9,5,2] 2
  (RankTree.node 3151626 [5,3,9,5,1] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3151631 [5,3,9,5,6] 2
  (RankTree.node 3151630 [5,3,9,5,5] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))))
  (RankTree.node 3827015 [10,6,18,2,16] 2
  (RankTree.node 3823734 [10,6,9,1,3] 3
  (RankTree.node 3762720 [9,16,11,0,17] 3
  (RankTree.node 3759471 [9,16,2,0,17] 3
  (RankTree.node 3759462 [9,16,2,0,8] 3
  (RankTree.node 3151643 [5,3,9,5,18] 2
  (RankTree.node 3151639 [5,3,9,5,14] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3759461 [9,16,2,0,7] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3759470 [9,16,2,0,16] 3
  (RankTree.node 3759463 [9,16,2,0,9] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3762711 [9,16,11,0,8] 3
  (RankTree.node 3762710 [9,16,11,0,7] 3
  (RankTree.node 3759472 [9,16,2,0,18] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3762719 [9,16,11,0,16] 3
  (RankTree.node 3762712 [9,16,11,0,9] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 3762890 [9,16,11,9,16] 3
  (RankTree.node 3762875 [9,16,11,9,1] 3
  (RankTree.node 3762874 [9,16,11,9,0] 3
  (RankTree.node 3762721 [9,16,11,0,18] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3762877 [9,16,11,9,3] 3
  (RankTree.node 3762876 [9,16,11,9,2] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3823731 [10,6,9,1,0] 3
  (RankTree.node 3762892 [9,16,11,9,18] 0
  (RankTree.node 3762891 [9,16,11,9,17] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3823733 [10,6,9,1,2] 3
  (RankTree.node 3823732 [10,6,9,1,1] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 3826980 [10,6,18,1,0] 1
  (RankTree.node 3823757 [10,6,9,2,7] 4
  (RankTree.node 3823742 [10,6,9,1,11] 4
  (RankTree.node 3823741 [10,6,9,1,10] 4
  (RankTree.node 3823735 [10,6,9,1,4] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3823744 [10,6,9,1,13] 4
  (RankTree.node 3823743 [10,6,9,1,12] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3823766 [10,6,9,2,16] 3
  (RankTree.node 3823759 [10,6,9,2,9] 4
  (RankTree.node 3823758 [10,6,9,2,8] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3823768 [10,6,9,2,18] 3
  (RankTree.node 3823767 [10,6,9,2,17] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 3826991 [10,6,18,1,11] 1
  (RankTree.node 3826983 [10,6,18,1,3] 1
  (RankTree.node 3826982 [10,6,18,1,2] 1
  (RankTree.node 3826981 [10,6,18,1,1] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3826990 [10,6,18,1,10] 1
  (RankTree.node 3826984 [10,6,18,1,4] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3827006 [10,6,18,2,7] 2
  (RankTree.node 3826993 [10,6,18,1,13] 1
  (RankTree.node 3826992 [10,6,18,1,12] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3827008 [10,6,18,2,9] 2
  (RankTree.node 3827007 [10,6,18,2,8] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))
  (RankTree.node 3888722 [10,15,18,1,11] 0
  (RankTree.node 3827164 [10,6,18,10,13] 3
  (RankTree.node 3827154 [10,6,18,10,3] 3
  (RankTree.node 3827151 [10,6,18,10,0] 3
  (RankTree.node 3827017 [10,6,18,2,18] 2
  (RankTree.node 3827016 [10,6,18,2,17] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3827153 [10,6,18,10,2] 3
  (RankTree.node 3827152 [10,6,18,10,1] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3827161 [10,6,18,10,10] 3
  (RankTree.node 3827160 [10,6,18,10,9] 3
  (RankTree.node 3827155 [10,6,18,10,4] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3827163 [10,6,18,10,12] 3
  (RankTree.node 3827162 [10,6,18,10,11] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 3888711 [10,15,18,1,0] 0
  (RankTree.node 3827186 [10,6,18,11,16] 3
  (RankTree.node 3827178 [10,6,18,11,8] 3
  (RankTree.node 3827177 [10,6,18,11,7] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3827188 [10,6,18,11,18] 0
  (RankTree.node 3827187 [10,6,18,11,17] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3888714 [10,15,18,1,3] 0
  (RankTree.node 3888713 [10,15,18,1,2] 0
  (RankTree.node 3888712 [10,15,18,1,1] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3888721 [10,15,18,1,10] 0
  (RankTree.node 3888715 [10,15,18,1,4] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 3888885 [10,15,18,10,3] 0
  (RankTree.node 3888746 [10,15,18,2,16] 0
  (RankTree.node 3888737 [10,15,18,2,7] 0
  (RankTree.node 3888724 [10,15,18,1,13] 0
  (RankTree.node 3888723 [10,15,18,1,12] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3888739 [10,15,18,2,9] 0
  (RankTree.node 3888738 [10,15,18,2,8] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3888882 [10,15,18,10,0] 0
  (RankTree.node 3888748 [10,15,18,2,18] 0
  (RankTree.node 3888747 [10,15,18,2,17] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3888884 [10,15,18,10,2] 0
  (RankTree.node 3888883 [10,15,18,10,1] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 3888895 [10,15,18,10,13] 0
  (RankTree.node 3888892 [10,15,18,10,10] 0
  (RankTree.node 3888891 [10,15,18,10,9] 0
  (RankTree.node 3888886 [10,15,18,10,4] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3888894 [10,15,18,10,12] 0
  (RankTree.node 3888893 [10,15,18,10,11] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3888917 [10,15,18,11,16] 0
  (RankTree.node 3888909 [10,15,18,11,8] 0
  (RankTree.node 3888908 [10,15,18,11,7] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3888919 [10,15,18,11,18] 0
  (RankTree.node 3888918 [10,15,18,11,17] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))))

def roots : List Word := [[1,7,15,10,1],[1,7,15,10,2],[1,7,15,10,3],[1,7,15,10,4],[1,7,15,10,5],[1,7,15,11,9],[1,7,15,11,10],[1,7,15,11,11]]

def shortWidthConflict (w : Word) : Bool := decide
  ((w[0]! ≠ w[4]! ∨ w[1]! ≠ w[3]! ∨ w[2]! % 2 ≠ 0) ∧
    (w[1]! ≠ w[4]! ∨ w[2]! ≠ w[3]!))

theorem checked_rows : CheckedRows rankTree prefixPredecessors := by
  unfold CheckedRows
  decide

theorem checked_initials : [[1,7,15,10,1],[1,7,15,10,2],[1,7,15,10,3],[1,7,15,10,4],[1,7,15,10,5],[1,7,15,11,9],[1,7,15,11,10],[1,7,15,11,11]].all (checkInitial rankTree 5) = true := by
  decide

theorem first_root_rank_four : checkInitial rankTree 4 [1,7,15,10,1] = true := by
  decide

theorem checked_widths : rankTree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true) := by
  decide

#print axioms checked_rows
#print axioms checked_initials
#print axioms first_root_rank_four
#print axioms checked_widths
end P196.Direct196Nongrowth.NeighborFiveRankCertificate
