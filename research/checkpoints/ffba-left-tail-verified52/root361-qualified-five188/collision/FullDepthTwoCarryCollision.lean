import P196.OriginalCountObserver.WeightedPrefixComputation
import P196.OriginalCountObserver.FixedDepthTwoImageProjection
import P196.OriginalCountObserver.FullDepthTwoCountTenObstruction

/-!
One exact collision in the complete six-coordinate raw depth-two observer,
including its eight-state carry factor, center, and exact pair count.

The two finite prefix certificates retain every reached echo/live/done node.
Child subset indices remain symbolic encodeMask terms. The saved 39 inner
layers and 16 outer layers are not asserted to form globally closed banks.
All physical transitions are checked against the original Transition,
emit, Terminal, and terminalExtra definitions by the imported support.

The no-safe-factor result uses the separately certified original 32-step
seed prefix and 10-step alias tail. It is an abstract substitution
obstruction, not a disproof of the literal196 conjecture.
-/

namespace P196.OriginalCountObserver.FullDepthTwoCarryCollision

open Agent107.FoldedTransducer Agent107.FoldedDFA
open P196.OriginalForwardImage
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.CorrelatedPredecessorEquality
open P196.OriginalCountObserver.WeightedPrefixComputation
open P196.OriginalCountObserver.RawPrefixProjection
open Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

abbrev BaseSize : Nat := 523*30*481*9*11*3

#check BaseSize

private def idx (n : Nat) : Fin BaseSize :=
  ⟨n % BaseSize, Nat.mod_lt _ (by decide)⟩

private def baseEdges : List (Nat × Nat × Nat) := [
  (0, 8, 34431499),
  (34431499, 8, 98722141),
  (98722141, 2, 98722510),
  (98722510, 6, 98723308),
  (98723308, 13, 133024579),
  (133024579, 4, 133010446),
  (133024579, 9, 133015048),
  (133010446, 1, 133003945),
  (133015048, 0, 133030492),
  (133003945, 3, 133003456),
  (133030492, 13, 133025878),
  (0, 4, 17287327),
  (0, 17, 73003775),
  (17287327, 4, 17293684),
  (73003775, 0, 407295983),
  (73003775, 9, 415875416),
  (17293684, 1, 17293720),
  (407295983, 2, 364431830),
  (407295983, 11, 377289251),
  (415875416, 11, 377315393),
  (17293720, 3, 17297683),
  (377289251, 4, 300146612),
  (377315393, 4, 300161159),
  (377289251, 13, 325860569),
  (377315393, 13, 325882838),
  (364431830, 4, 300153140),
  (364431830, 13, 325867691),
  (17297683, 6, 98726674),
  (325860569, 18, 133000331),
  (325867691, 18, 133010732),
  (325882838, 18, 133055876),
  (300146612, 9, 133003598),
  (300153140, 9, 133025879),
  (300161159, 9, 133045778),
  (300146612, 18, 133003922),
  (300153140, 18, 133003598),
  (300161159, 18, 133010726),
  (98726674, 12, 133013653),
  (98726674, 9, 98726974),
  (98726674, 14, 133025605),
  (133000331, 0, 133000331),
  (133003598, 0, 133010429),
  (133003922, 0, 133003901),
  (133010726, 0, 133010726),
  (133010732, 0, 133010753),
  (133055876, 0, 133025900),
  (133000331, 9, 133000358),
  (133003598, 9, 133018475),
  (133003922, 9, 133003598),
  (133010726, 9, 133010456),
  (133010732, 9, 133010450),
  (133055876, 9, 133018469),
  (133025879, 0, 133003922),
  (133045778, 0, 133030058),
  (133013653, 0, 133010668),
  (98726974, 10, 133009123),
  (133025605, 9, 133051741),
  (133003901, 0, 133003922),
  (133010429, 0, 133000331),
  (133010753, 0, 133010732),
  (133025900, 0, 133003901),
  (133030058, 0, 133010732),
  (133000358, 9, 133000331),
  (133010450, 9, 133025879),
  (133010456, 9, 133025873),
  (133018469, 9, 133045778),
  (133018475, 9, 133045772),
  (133010668, 1, 133010422),
  (133009123, 6, 133011685),
  (133051741, 16, 133003549),
  (0, 5, 21573370),
  (0, 9, 38717244),
  (21573370, 1, 154439329),
  (38717244, 13, 257298077),
  (154439329, 16, 201582079),
  (257298077, 18, 973009862),
  (201582079, 11, 625867117),
  (625867117, 18, 133003645),
  (133003645, 4, 133010326),
  (133003645, 9, 133018492),
  (133010326, 5, 133003945),
  (133018492, 4, 133029898),
  (133029898, 13, 133025878),
  (0, 2, 13000951),
  (0, 14, 60146834),
  (0, 18, 77289521),
  (13000951, 10, 115867249),
  (17287327, 16, 133003798),
  (77289521, 4, 133003886),
  (77289521, 13, 133003583),
  (115867249, 17, 133024612),
  (133003798, 18, 133003813),
  (133024612, 15, 133014703),
  (133014703, 8, 133011985),
  (133011985, 12, 133025473),
  (133011985, 9, 133013485),
  (133011985, 14, 133010662),
  (133025473, 2, 133054030),
  (133013485, 12, 133009123),
  (133010662, 11, 133010458),
  (133054030, 1, 133010422),
  (133010458, 16, 133003549),
  (0, 16, 68718326),
  (68718326, 16, 133003895),
  (133003895, 4, 133003742),
  (133003742, 13, 133003592),
  (133003592, 6, 133010321),
  (133010321, 9, 133025744),
  (133025744, 2, 133055807),
  (133055807, 7, 133018334),
  (0, 10, 43003289),
  (43003289, 3, 295873328),
  (295873328, 13, 325898690),
  (325898690, 4, 300153368),
  (300153368, 17, 133010330),
  (133010330, 9, 133025801),
  (133025801, 10, 133055807)]

private def BaseFacts (A : DFA BaseSize) : Prop :=
  ∀ r ∈ baseEdges, A.step (idx r.1) r.2.1 = idx r.2.2

private theorem concrete_base_0 :
    FixedDepthTwoBase.observer.step (idx 0) 8 = idx 34431499 := by
  decide

private theorem concrete_base_1 :
    FixedDepthTwoBase.observer.step (idx 34431499) 8 = idx 98722141 := by
  decide

private theorem concrete_base_2 :
    FixedDepthTwoBase.observer.step (idx 98722141) 2 = idx 98722510 := by
  decide

private theorem concrete_base_3 :
    FixedDepthTwoBase.observer.step (idx 98722510) 6 = idx 98723308 := by
  decide

private theorem concrete_base_4 :
    FixedDepthTwoBase.observer.step (idx 98723308) 13 = idx 133024579 := by
  decide

private theorem concrete_base_5 :
    FixedDepthTwoBase.observer.step (idx 133024579) 4 = idx 133010446 := by
  decide

private theorem concrete_base_6 :
    FixedDepthTwoBase.observer.step (idx 133024579) 9 = idx 133015048 := by
  decide

private theorem concrete_base_7 :
    FixedDepthTwoBase.observer.step (idx 133010446) 1 = idx 133003945 := by
  decide

private theorem concrete_base_8 :
    FixedDepthTwoBase.observer.step (idx 133015048) 0 = idx 133030492 := by
  decide

private theorem concrete_base_9 :
    FixedDepthTwoBase.observer.step (idx 133003945) 3 = idx 133003456 := by
  decide

private theorem concrete_base_10 :
    FixedDepthTwoBase.observer.step (idx 133030492) 13 = idx 133025878 := by
  decide

private theorem concrete_base_11 :
    FixedDepthTwoBase.observer.step (idx 0) 4 = idx 17287327 := by
  decide

#check concrete_base_11

private theorem concrete_base_12 :
    FixedDepthTwoBase.observer.step (idx 0) 17 = idx 73003775 := by
  decide

private theorem concrete_base_13 :
    FixedDepthTwoBase.observer.step (idx 17287327) 4 = idx 17293684 := by
  decide

private theorem concrete_base_14 :
    FixedDepthTwoBase.observer.step (idx 73003775) 0 = idx 407295983 := by
  decide

private theorem concrete_base_15 :
    FixedDepthTwoBase.observer.step (idx 73003775) 9 = idx 415875416 := by
  decide

private theorem concrete_base_16 :
    FixedDepthTwoBase.observer.step (idx 17293684) 1 = idx 17293720 := by
  decide

private theorem concrete_base_17 :
    FixedDepthTwoBase.observer.step (idx 407295983) 2 = idx 364431830 := by
  decide

private theorem concrete_base_18 :
    FixedDepthTwoBase.observer.step (idx 407295983) 11 = idx 377289251 := by
  decide

private theorem concrete_base_19 :
    FixedDepthTwoBase.observer.step (idx 415875416) 11 = idx 377315393 := by
  decide

private theorem concrete_base_20 :
    FixedDepthTwoBase.observer.step (idx 17293720) 3 = idx 17297683 := by
  decide

private theorem concrete_base_21 :
    FixedDepthTwoBase.observer.step (idx 377289251) 4 = idx 300146612 := by
  decide

private theorem concrete_base_22 :
    FixedDepthTwoBase.observer.step (idx 377315393) 4 = idx 300161159 := by
  decide

private theorem concrete_base_23 :
    FixedDepthTwoBase.observer.step (idx 377289251) 13 = idx 325860569 := by
  decide

#check concrete_base_23

private theorem concrete_base_24 :
    FixedDepthTwoBase.observer.step (idx 377315393) 13 = idx 325882838 := by
  decide

private theorem concrete_base_25 :
    FixedDepthTwoBase.observer.step (idx 364431830) 4 = idx 300153140 := by
  decide

private theorem concrete_base_26 :
    FixedDepthTwoBase.observer.step (idx 364431830) 13 = idx 325867691 := by
  decide

private theorem concrete_base_27 :
    FixedDepthTwoBase.observer.step (idx 17297683) 6 = idx 98726674 := by
  decide

private theorem concrete_base_28 :
    FixedDepthTwoBase.observer.step (idx 325860569) 18 = idx 133000331 := by
  decide

private theorem concrete_base_29 :
    FixedDepthTwoBase.observer.step (idx 325867691) 18 = idx 133010732 := by
  decide

private theorem concrete_base_30 :
    FixedDepthTwoBase.observer.step (idx 325882838) 18 = idx 133055876 := by
  decide

private theorem concrete_base_31 :
    FixedDepthTwoBase.observer.step (idx 300146612) 9 = idx 133003598 := by
  decide

private theorem concrete_base_32 :
    FixedDepthTwoBase.observer.step (idx 300153140) 9 = idx 133025879 := by
  decide

private theorem concrete_base_33 :
    FixedDepthTwoBase.observer.step (idx 300161159) 9 = idx 133045778 := by
  decide

private theorem concrete_base_34 :
    FixedDepthTwoBase.observer.step (idx 300146612) 18 = idx 133003922 := by
  decide

private theorem concrete_base_35 :
    FixedDepthTwoBase.observer.step (idx 300153140) 18 = idx 133003598 := by
  decide

#check concrete_base_35

private theorem concrete_base_36 :
    FixedDepthTwoBase.observer.step (idx 300161159) 18 = idx 133010726 := by
  decide

private theorem concrete_base_37 :
    FixedDepthTwoBase.observer.step (idx 98726674) 12 = idx 133013653 := by
  decide

private theorem concrete_base_38 :
    FixedDepthTwoBase.observer.step (idx 98726674) 9 = idx 98726974 := by
  decide

private theorem concrete_base_39 :
    FixedDepthTwoBase.observer.step (idx 98726674) 14 = idx 133025605 := by
  decide

private theorem concrete_base_40 :
    FixedDepthTwoBase.observer.step (idx 133000331) 0 = idx 133000331 := by
  decide

private theorem concrete_base_41 :
    FixedDepthTwoBase.observer.step (idx 133003598) 0 = idx 133010429 := by
  decide

private theorem concrete_base_42 :
    FixedDepthTwoBase.observer.step (idx 133003922) 0 = idx 133003901 := by
  decide

private theorem concrete_base_43 :
    FixedDepthTwoBase.observer.step (idx 133010726) 0 = idx 133010726 := by
  decide

private theorem concrete_base_44 :
    FixedDepthTwoBase.observer.step (idx 133010732) 0 = idx 133010753 := by
  decide

private theorem concrete_base_45 :
    FixedDepthTwoBase.observer.step (idx 133055876) 0 = idx 133025900 := by
  decide

private theorem concrete_base_46 :
    FixedDepthTwoBase.observer.step (idx 133000331) 9 = idx 133000358 := by
  decide

private theorem concrete_base_47 :
    FixedDepthTwoBase.observer.step (idx 133003598) 9 = idx 133018475 := by
  decide

#check concrete_base_47

private theorem concrete_base_48 :
    FixedDepthTwoBase.observer.step (idx 133003922) 9 = idx 133003598 := by
  decide

private theorem concrete_base_49 :
    FixedDepthTwoBase.observer.step (idx 133010726) 9 = idx 133010456 := by
  decide

private theorem concrete_base_50 :
    FixedDepthTwoBase.observer.step (idx 133010732) 9 = idx 133010450 := by
  decide

private theorem concrete_base_51 :
    FixedDepthTwoBase.observer.step (idx 133055876) 9 = idx 133018469 := by
  decide

private theorem concrete_base_52 :
    FixedDepthTwoBase.observer.step (idx 133025879) 0 = idx 133003922 := by
  decide

private theorem concrete_base_53 :
    FixedDepthTwoBase.observer.step (idx 133045778) 0 = idx 133030058 := by
  decide

private theorem concrete_base_54 :
    FixedDepthTwoBase.observer.step (idx 133013653) 0 = idx 133010668 := by
  decide

private theorem concrete_base_55 :
    FixedDepthTwoBase.observer.step (idx 98726974) 10 = idx 133009123 := by
  decide

private theorem concrete_base_56 :
    FixedDepthTwoBase.observer.step (idx 133025605) 9 = idx 133051741 := by
  decide

private theorem concrete_base_57 :
    FixedDepthTwoBase.observer.step (idx 133003901) 0 = idx 133003922 := by
  decide

private theorem concrete_base_58 :
    FixedDepthTwoBase.observer.step (idx 133010429) 0 = idx 133000331 := by
  decide

private theorem concrete_base_59 :
    FixedDepthTwoBase.observer.step (idx 133010753) 0 = idx 133010732 := by
  decide

#check concrete_base_59

private theorem concrete_base_60 :
    FixedDepthTwoBase.observer.step (idx 133025900) 0 = idx 133003901 := by
  decide

private theorem concrete_base_61 :
    FixedDepthTwoBase.observer.step (idx 133030058) 0 = idx 133010732 := by
  decide

private theorem concrete_base_62 :
    FixedDepthTwoBase.observer.step (idx 133000358) 9 = idx 133000331 := by
  decide

private theorem concrete_base_63 :
    FixedDepthTwoBase.observer.step (idx 133010450) 9 = idx 133025879 := by
  decide

private theorem concrete_base_64 :
    FixedDepthTwoBase.observer.step (idx 133010456) 9 = idx 133025873 := by
  decide

private theorem concrete_base_65 :
    FixedDepthTwoBase.observer.step (idx 133018469) 9 = idx 133045778 := by
  decide

private theorem concrete_base_66 :
    FixedDepthTwoBase.observer.step (idx 133018475) 9 = idx 133045772 := by
  decide

private theorem concrete_base_67 :
    FixedDepthTwoBase.observer.step (idx 133010668) 1 = idx 133010422 := by
  decide

private theorem concrete_base_68 :
    FixedDepthTwoBase.observer.step (idx 133009123) 6 = idx 133011685 := by
  decide

private theorem concrete_base_69 :
    FixedDepthTwoBase.observer.step (idx 133051741) 16 = idx 133003549 := by
  decide

private theorem concrete_base_70 :
    FixedDepthTwoBase.observer.step (idx 0) 5 = idx 21573370 := by
  decide

private theorem concrete_base_71 :
    FixedDepthTwoBase.observer.step (idx 0) 9 = idx 38717244 := by
  decide

#check concrete_base_71

private theorem concrete_base_72 :
    FixedDepthTwoBase.observer.step (idx 21573370) 1 = idx 154439329 := by
  decide

private theorem concrete_base_73 :
    FixedDepthTwoBase.observer.step (idx 38717244) 13 = idx 257298077 := by
  decide

private theorem concrete_base_74 :
    FixedDepthTwoBase.observer.step (idx 154439329) 16 = idx 201582079 := by
  decide

private theorem concrete_base_75 :
    FixedDepthTwoBase.observer.step (idx 257298077) 18 = idx 973009862 := by
  decide

private theorem concrete_base_76 :
    FixedDepthTwoBase.observer.step (idx 201582079) 11 = idx 625867117 := by
  decide

private theorem concrete_base_77 :
    FixedDepthTwoBase.observer.step (idx 625867117) 18 = idx 133003645 := by
  decide

private theorem concrete_base_78 :
    FixedDepthTwoBase.observer.step (idx 133003645) 4 = idx 133010326 := by
  decide

private theorem concrete_base_79 :
    FixedDepthTwoBase.observer.step (idx 133003645) 9 = idx 133018492 := by
  decide

private theorem concrete_base_80 :
    FixedDepthTwoBase.observer.step (idx 133010326) 5 = idx 133003945 := by
  decide

private theorem concrete_base_81 :
    FixedDepthTwoBase.observer.step (idx 133018492) 4 = idx 133029898 := by
  decide

private theorem concrete_base_82 :
    FixedDepthTwoBase.observer.step (idx 133029898) 13 = idx 133025878 := by
  decide

private theorem concrete_base_83 :
    FixedDepthTwoBase.observer.step (idx 0) 2 = idx 13000951 := by
  decide

#check concrete_base_83

private theorem concrete_base_84 :
    FixedDepthTwoBase.observer.step (idx 0) 14 = idx 60146834 := by
  decide

private theorem concrete_base_85 :
    FixedDepthTwoBase.observer.step (idx 0) 18 = idx 77289521 := by
  decide

private theorem concrete_base_86 :
    FixedDepthTwoBase.observer.step (idx 13000951) 10 = idx 115867249 := by
  decide

private theorem concrete_base_87 :
    FixedDepthTwoBase.observer.step (idx 17287327) 16 = idx 133003798 := by
  decide

private theorem concrete_base_88 :
    FixedDepthTwoBase.observer.step (idx 77289521) 4 = idx 133003886 := by
  decide

private theorem concrete_base_89 :
    FixedDepthTwoBase.observer.step (idx 77289521) 13 = idx 133003583 := by
  decide

private theorem concrete_base_90 :
    FixedDepthTwoBase.observer.step (idx 115867249) 17 = idx 133024612 := by
  decide

private theorem concrete_base_91 :
    FixedDepthTwoBase.observer.step (idx 133003798) 18 = idx 133003813 := by
  decide

private theorem concrete_base_92 :
    FixedDepthTwoBase.observer.step (idx 133024612) 15 = idx 133014703 := by
  decide

private theorem concrete_base_93 :
    FixedDepthTwoBase.observer.step (idx 133014703) 8 = idx 133011985 := by
  decide

private theorem concrete_base_94 :
    FixedDepthTwoBase.observer.step (idx 133011985) 12 = idx 133025473 := by
  decide

private theorem concrete_base_95 :
    FixedDepthTwoBase.observer.step (idx 133011985) 9 = idx 133013485 := by
  decide

#check concrete_base_95

private theorem concrete_base_96 :
    FixedDepthTwoBase.observer.step (idx 133011985) 14 = idx 133010662 := by
  decide

private theorem concrete_base_97 :
    FixedDepthTwoBase.observer.step (idx 133025473) 2 = idx 133054030 := by
  decide

private theorem concrete_base_98 :
    FixedDepthTwoBase.observer.step (idx 133013485) 12 = idx 133009123 := by
  decide

private theorem concrete_base_99 :
    FixedDepthTwoBase.observer.step (idx 133010662) 11 = idx 133010458 := by
  decide

private theorem concrete_base_100 :
    FixedDepthTwoBase.observer.step (idx 133054030) 1 = idx 133010422 := by
  decide

private theorem concrete_base_101 :
    FixedDepthTwoBase.observer.step (idx 133010458) 16 = idx 133003549 := by
  decide

private theorem concrete_base_102 :
    FixedDepthTwoBase.observer.step (idx 0) 16 = idx 68718326 := by
  decide

private theorem concrete_base_103 :
    FixedDepthTwoBase.observer.step (idx 68718326) 16 = idx 133003895 := by
  decide

private theorem concrete_base_104 :
    FixedDepthTwoBase.observer.step (idx 133003895) 4 = idx 133003742 := by
  decide

private theorem concrete_base_105 :
    FixedDepthTwoBase.observer.step (idx 133003742) 13 = idx 133003592 := by
  decide

private theorem concrete_base_106 :
    FixedDepthTwoBase.observer.step (idx 133003592) 6 = idx 133010321 := by
  decide

private theorem concrete_base_107 :
    FixedDepthTwoBase.observer.step (idx 133010321) 9 = idx 133025744 := by
  decide

#check concrete_base_107

private theorem concrete_base_108 :
    FixedDepthTwoBase.observer.step (idx 133025744) 2 = idx 133055807 := by
  decide

private theorem concrete_base_109 :
    FixedDepthTwoBase.observer.step (idx 133055807) 7 = idx 133018334 := by
  decide

private theorem concrete_base_110 :
    FixedDepthTwoBase.observer.step (idx 0) 10 = idx 43003289 := by
  decide

private theorem concrete_base_111 :
    FixedDepthTwoBase.observer.step (idx 43003289) 3 = idx 295873328 := by
  decide

private theorem concrete_base_112 :
    FixedDepthTwoBase.observer.step (idx 295873328) 13 = idx 325898690 := by
  decide

private theorem concrete_base_113 :
    FixedDepthTwoBase.observer.step (idx 325898690) 4 = idx 300153368 := by
  decide

private theorem concrete_base_114 :
    FixedDepthTwoBase.observer.step (idx 300153368) 17 = idx 133010330 := by
  decide

private theorem concrete_base_115 :
    FixedDepthTwoBase.observer.step (idx 133010330) 9 = idx 133025801 := by
  decide

private theorem concrete_base_116 :
    FixedDepthTwoBase.observer.step (idx 133025801) 10 = idx 133055807 := by
  decide

#check concrete_base_116

theorem concrete_base_facts : BaseFacts FixedDepthTwoBase.observer := by
  intro r hr
  simp only [baseEdges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact concrete_base_0
  · exact concrete_base_1
  · exact concrete_base_2
  · exact concrete_base_3
  · exact concrete_base_4
  · exact concrete_base_5
  · exact concrete_base_6
  · exact concrete_base_7
  · exact concrete_base_8
  · exact concrete_base_9
  · exact concrete_base_10
  · exact concrete_base_11
  · exact concrete_base_12
  · exact concrete_base_13
  · exact concrete_base_14
  · exact concrete_base_15
  · exact concrete_base_16
  · exact concrete_base_17
  · exact concrete_base_18
  · exact concrete_base_19
  · exact concrete_base_20
  · exact concrete_base_21
  · exact concrete_base_22
  · exact concrete_base_23
  · exact concrete_base_24
  · exact concrete_base_25
  · exact concrete_base_26
  · exact concrete_base_27
  · exact concrete_base_28
  · exact concrete_base_29
  · exact concrete_base_30
  · exact concrete_base_31
  · exact concrete_base_32
  · exact concrete_base_33
  · exact concrete_base_34
  · exact concrete_base_35
  · exact concrete_base_36
  · exact concrete_base_37
  · exact concrete_base_38
  · exact concrete_base_39
  · exact concrete_base_40
  · exact concrete_base_41
  · exact concrete_base_42
  · exact concrete_base_43
  · exact concrete_base_44
  · exact concrete_base_45
  · exact concrete_base_46
  · exact concrete_base_47
  · exact concrete_base_48
  · exact concrete_base_49
  · exact concrete_base_50
  · exact concrete_base_51
  · exact concrete_base_52
  · exact concrete_base_53
  · exact concrete_base_54
  · exact concrete_base_55
  · exact concrete_base_56
  · exact concrete_base_57
  · exact concrete_base_58
  · exact concrete_base_59
  · exact concrete_base_60
  · exact concrete_base_61
  · exact concrete_base_62
  · exact concrete_base_63
  · exact concrete_base_64
  · exact concrete_base_65
  · exact concrete_base_66
  · exact concrete_base_67
  · exact concrete_base_68
  · exact concrete_base_69
  · exact concrete_base_70
  · exact concrete_base_71
  · exact concrete_base_72
  · exact concrete_base_73
  · exact concrete_base_74
  · exact concrete_base_75
  · exact concrete_base_76
  · exact concrete_base_77
  · exact concrete_base_78
  · exact concrete_base_79
  · exact concrete_base_80
  · exact concrete_base_81
  · exact concrete_base_82
  · exact concrete_base_83
  · exact concrete_base_84
  · exact concrete_base_85
  · exact concrete_base_86
  · exact concrete_base_87
  · exact concrete_base_88
  · exact concrete_base_89
  · exact concrete_base_90
  · exact concrete_base_91
  · exact concrete_base_92
  · exact concrete_base_93
  · exact concrete_base_94
  · exact concrete_base_95
  · exact concrete_base_96
  · exact concrete_base_97
  · exact concrete_base_98
  · exact concrete_base_99
  · exact concrete_base_100
  · exact concrete_base_101
  · exact concrete_base_102
  · exact concrete_base_103
  · exact concrete_base_104
  · exact concrete_base_105
  · exact concrete_base_106
  · exact concrete_base_107
  · exact concrete_base_108
  · exact concrete_base_109
  · exact concrete_base_110
  · exact concrete_base_111
  · exact concrete_base_112
  · exact concrete_base_113
  · exact concrete_base_114
  · exact concrete_base_115
  · exact concrete_base_116

#check concrete_base_facts

private theorem base_0 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 8 = idx 34431499 :=
  h (0, 8, 34431499) (by decide)

private theorem base_1 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 34431499) 8 = idx 98722141 :=
  h (34431499, 8, 98722141) (by decide)

private theorem base_2 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98722141) 2 = idx 98722510 :=
  h (98722141, 2, 98722510) (by decide)

private theorem base_3 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98722510) 6 = idx 98723308 :=
  h (98722510, 6, 98723308) (by decide)

private theorem base_4 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98723308) 13 = idx 133024579 :=
  h (98723308, 13, 133024579) (by decide)

private theorem base_5 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133024579) 4 = idx 133010446 :=
  h (133024579, 4, 133010446) (by decide)

private theorem base_6 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133024579) 9 = idx 133015048 :=
  h (133024579, 9, 133015048) (by decide)

private theorem base_7 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010446) 1 = idx 133003945 :=
  h (133010446, 1, 133003945) (by decide)

private theorem base_8 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133015048) 0 = idx 133030492 :=
  h (133015048, 0, 133030492) (by decide)

private theorem base_9 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003945) 3 = idx 133003456 :=
  h (133003945, 3, 133003456) (by decide)

private theorem base_10 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133030492) 13 = idx 133025878 :=
  h (133030492, 13, 133025878) (by decide)

private theorem base_11 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 4 = idx 17287327 :=
  h (0, 4, 17287327) (by decide)

private theorem base_12 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 17 = idx 73003775 :=
  h (0, 17, 73003775) (by decide)

private theorem base_13 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 17287327) 4 = idx 17293684 :=
  h (17287327, 4, 17293684) (by decide)

private theorem base_14 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 73003775) 0 = idx 407295983 :=
  h (73003775, 0, 407295983) (by decide)

private theorem base_15 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 73003775) 9 = idx 415875416 :=
  h (73003775, 9, 415875416) (by decide)

private theorem base_16 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 17293684) 1 = idx 17293720 :=
  h (17293684, 1, 17293720) (by decide)

private theorem base_17 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 407295983) 2 = idx 364431830 :=
  h (407295983, 2, 364431830) (by decide)

private theorem base_18 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 407295983) 11 = idx 377289251 :=
  h (407295983, 11, 377289251) (by decide)

private theorem base_19 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 415875416) 11 = idx 377315393 :=
  h (415875416, 11, 377315393) (by decide)

private theorem base_20 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 17293720) 3 = idx 17297683 :=
  h (17293720, 3, 17297683) (by decide)

private theorem base_21 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 377289251) 4 = idx 300146612 :=
  h (377289251, 4, 300146612) (by decide)

private theorem base_22 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 377315393) 4 = idx 300161159 :=
  h (377315393, 4, 300161159) (by decide)

private theorem base_23 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 377289251) 13 = idx 325860569 :=
  h (377289251, 13, 325860569) (by decide)

private theorem base_24 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 377315393) 13 = idx 325882838 :=
  h (377315393, 13, 325882838) (by decide)

private theorem base_25 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 364431830) 4 = idx 300153140 :=
  h (364431830, 4, 300153140) (by decide)

private theorem base_26 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 364431830) 13 = idx 325867691 :=
  h (364431830, 13, 325867691) (by decide)

private theorem base_27 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 17297683) 6 = idx 98726674 :=
  h (17297683, 6, 98726674) (by decide)

private theorem base_28 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 325860569) 18 = idx 133000331 :=
  h (325860569, 18, 133000331) (by decide)

private theorem base_29 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 325867691) 18 = idx 133010732 :=
  h (325867691, 18, 133010732) (by decide)

private theorem base_30 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 325882838) 18 = idx 133055876 :=
  h (325882838, 18, 133055876) (by decide)

private theorem base_31 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 300146612) 9 = idx 133003598 :=
  h (300146612, 9, 133003598) (by decide)

private theorem base_32 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 300153140) 9 = idx 133025879 :=
  h (300153140, 9, 133025879) (by decide)

private theorem base_33 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 300161159) 9 = idx 133045778 :=
  h (300161159, 9, 133045778) (by decide)

private theorem base_34 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 300146612) 18 = idx 133003922 :=
  h (300146612, 18, 133003922) (by decide)

private theorem base_35 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 300153140) 18 = idx 133003598 :=
  h (300153140, 18, 133003598) (by decide)

private theorem base_36 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 300161159) 18 = idx 133010726 :=
  h (300161159, 18, 133010726) (by decide)

private theorem base_37 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98726674) 12 = idx 133013653 :=
  h (98726674, 12, 133013653) (by decide)

private theorem base_38 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98726674) 9 = idx 98726974 :=
  h (98726674, 9, 98726974) (by decide)

private theorem base_39 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98726674) 14 = idx 133025605 :=
  h (98726674, 14, 133025605) (by decide)

private theorem base_40 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133000331) 0 = idx 133000331 :=
  h (133000331, 0, 133000331) (by decide)

private theorem base_41 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003598) 0 = idx 133010429 :=
  h (133003598, 0, 133010429) (by decide)

private theorem base_42 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003922) 0 = idx 133003901 :=
  h (133003922, 0, 133003901) (by decide)

private theorem base_43 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010726) 0 = idx 133010726 :=
  h (133010726, 0, 133010726) (by decide)

private theorem base_44 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010732) 0 = idx 133010753 :=
  h (133010732, 0, 133010753) (by decide)

private theorem base_45 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133055876) 0 = idx 133025900 :=
  h (133055876, 0, 133025900) (by decide)

private theorem base_46 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133000331) 9 = idx 133000358 :=
  h (133000331, 9, 133000358) (by decide)

private theorem base_47 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003598) 9 = idx 133018475 :=
  h (133003598, 9, 133018475) (by decide)

private theorem base_48 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003922) 9 = idx 133003598 :=
  h (133003922, 9, 133003598) (by decide)

private theorem base_49 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010726) 9 = idx 133010456 :=
  h (133010726, 9, 133010456) (by decide)

private theorem base_50 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010732) 9 = idx 133010450 :=
  h (133010732, 9, 133010450) (by decide)

private theorem base_51 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133055876) 9 = idx 133018469 :=
  h (133055876, 9, 133018469) (by decide)

private theorem base_52 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133025879) 0 = idx 133003922 :=
  h (133025879, 0, 133003922) (by decide)

private theorem base_53 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133045778) 0 = idx 133030058 :=
  h (133045778, 0, 133030058) (by decide)

private theorem base_54 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133013653) 0 = idx 133010668 :=
  h (133013653, 0, 133010668) (by decide)

private theorem base_55 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98726974) 10 = idx 133009123 :=
  h (98726974, 10, 133009123) (by decide)

private theorem base_56 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133025605) 9 = idx 133051741 :=
  h (133025605, 9, 133051741) (by decide)

private theorem base_57 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003901) 0 = idx 133003922 :=
  h (133003901, 0, 133003922) (by decide)

private theorem base_58 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010429) 0 = idx 133000331 :=
  h (133010429, 0, 133000331) (by decide)

private theorem base_59 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010753) 0 = idx 133010732 :=
  h (133010753, 0, 133010732) (by decide)

private theorem base_60 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133025900) 0 = idx 133003901 :=
  h (133025900, 0, 133003901) (by decide)

private theorem base_61 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133030058) 0 = idx 133010732 :=
  h (133030058, 0, 133010732) (by decide)

private theorem base_62 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133000358) 9 = idx 133000331 :=
  h (133000358, 9, 133000331) (by decide)

private theorem base_63 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010450) 9 = idx 133025879 :=
  h (133010450, 9, 133025879) (by decide)

private theorem base_64 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010456) 9 = idx 133025873 :=
  h (133010456, 9, 133025873) (by decide)

private theorem base_65 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133018469) 9 = idx 133045778 :=
  h (133018469, 9, 133045778) (by decide)

private theorem base_66 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133018475) 9 = idx 133045772 :=
  h (133018475, 9, 133045772) (by decide)

private theorem base_67 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010668) 1 = idx 133010422 :=
  h (133010668, 1, 133010422) (by decide)

private theorem base_68 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133009123) 6 = idx 133011685 :=
  h (133009123, 6, 133011685) (by decide)

private theorem base_69 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133051741) 16 = idx 133003549 :=
  h (133051741, 16, 133003549) (by decide)

private theorem base_70 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 5 = idx 21573370 :=
  h (0, 5, 21573370) (by decide)

private theorem base_71 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 9 = idx 38717244 :=
  h (0, 9, 38717244) (by decide)

private theorem base_72 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 21573370) 1 = idx 154439329 :=
  h (21573370, 1, 154439329) (by decide)

private theorem base_73 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 38717244) 13 = idx 257298077 :=
  h (38717244, 13, 257298077) (by decide)

private theorem base_74 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 154439329) 16 = idx 201582079 :=
  h (154439329, 16, 201582079) (by decide)

private theorem base_75 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 257298077) 18 = idx 973009862 :=
  h (257298077, 18, 973009862) (by decide)

private theorem base_76 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 201582079) 11 = idx 625867117 :=
  h (201582079, 11, 625867117) (by decide)

private theorem base_77 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 625867117) 18 = idx 133003645 :=
  h (625867117, 18, 133003645) (by decide)

private theorem base_78 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003645) 4 = idx 133010326 :=
  h (133003645, 4, 133010326) (by decide)

private theorem base_79 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003645) 9 = idx 133018492 :=
  h (133003645, 9, 133018492) (by decide)

private theorem base_80 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010326) 5 = idx 133003945 :=
  h (133010326, 5, 133003945) (by decide)

private theorem base_81 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133018492) 4 = idx 133029898 :=
  h (133018492, 4, 133029898) (by decide)

private theorem base_82 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133029898) 13 = idx 133025878 :=
  h (133029898, 13, 133025878) (by decide)

private theorem base_83 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 2 = idx 13000951 :=
  h (0, 2, 13000951) (by decide)

private theorem base_84 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 14 = idx 60146834 :=
  h (0, 14, 60146834) (by decide)

private theorem base_85 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 18 = idx 77289521 :=
  h (0, 18, 77289521) (by decide)

private theorem base_86 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 13000951) 10 = idx 115867249 :=
  h (13000951, 10, 115867249) (by decide)

private theorem base_87 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 17287327) 16 = idx 133003798 :=
  h (17287327, 16, 133003798) (by decide)

private theorem base_88 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 77289521) 4 = idx 133003886 :=
  h (77289521, 4, 133003886) (by decide)

private theorem base_89 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 77289521) 13 = idx 133003583 :=
  h (77289521, 13, 133003583) (by decide)

private theorem base_90 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 115867249) 17 = idx 133024612 :=
  h (115867249, 17, 133024612) (by decide)

private theorem base_91 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003798) 18 = idx 133003813 :=
  h (133003798, 18, 133003813) (by decide)

private theorem base_92 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133024612) 15 = idx 133014703 :=
  h (133024612, 15, 133014703) (by decide)

private theorem base_93 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133014703) 8 = idx 133011985 :=
  h (133014703, 8, 133011985) (by decide)

private theorem base_94 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133011985) 12 = idx 133025473 :=
  h (133011985, 12, 133025473) (by decide)

private theorem base_95 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133011985) 9 = idx 133013485 :=
  h (133011985, 9, 133013485) (by decide)

private theorem base_96 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133011985) 14 = idx 133010662 :=
  h (133011985, 14, 133010662) (by decide)

private theorem base_97 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133025473) 2 = idx 133054030 :=
  h (133025473, 2, 133054030) (by decide)

private theorem base_98 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133013485) 12 = idx 133009123 :=
  h (133013485, 12, 133009123) (by decide)

private theorem base_99 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010662) 11 = idx 133010458 :=
  h (133010662, 11, 133010458) (by decide)

private theorem base_100 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133054030) 1 = idx 133010422 :=
  h (133054030, 1, 133010422) (by decide)

private theorem base_101 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010458) 16 = idx 133003549 :=
  h (133010458, 16, 133003549) (by decide)

private theorem base_102 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 16 = idx 68718326 :=
  h (0, 16, 68718326) (by decide)

private theorem base_103 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 68718326) 16 = idx 133003895 :=
  h (68718326, 16, 133003895) (by decide)

private theorem base_104 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003895) 4 = idx 133003742 :=
  h (133003895, 4, 133003742) (by decide)

private theorem base_105 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003742) 13 = idx 133003592 :=
  h (133003742, 13, 133003592) (by decide)

private theorem base_106 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003592) 6 = idx 133010321 :=
  h (133003592, 6, 133010321) (by decide)

private theorem base_107 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010321) 9 = idx 133025744 :=
  h (133010321, 9, 133025744) (by decide)

private theorem base_108 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133025744) 2 = idx 133055807 :=
  h (133025744, 2, 133055807) (by decide)

private theorem base_109 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133055807) 7 = idx 133018334 :=
  h (133055807, 7, 133018334) (by decide)

private theorem base_110 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 10 = idx 43003289 :=
  h (0, 10, 43003289) (by decide)

private theorem base_111 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 43003289) 3 = idx 295873328 :=
  h (43003289, 3, 295873328) (by decide)

private theorem base_112 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 295873328) 13 = idx 325898690 :=
  h (295873328, 13, 325898690) (by decide)

private theorem base_113 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 325898690) 4 = idx 300153368 :=
  h (325898690, 4, 300153368) (by decide)

private theorem base_114 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 300153368) 17 = idx 133010330 :=
  h (300153368, 17, 133010330) (by decide)

private theorem base_115 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010330) 9 = idx 133025801 :=
  h (133010330, 9, 133025801) (by decide)

private theorem base_116 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133025801) 10 = idx 133055807 :=
  h (133025801, 10, 133055807) (by decide)

#check base_116

private def physical0 : SmallState :=
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, none, false⟩

private def physical1 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, some ⟨1, by decide⟩, false⟩

private def physical2 : SmallState :=
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, none, true⟩

private def physical3 : SmallState :=
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, none, true⟩

private def physical4 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, some ⟨0, by decide⟩, true⟩

private def physical7 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, some ⟨1, by decide⟩, true⟩

private def physical8 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, some ⟨2, by decide⟩, true⟩

private def physical11 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, some ⟨3, by decide⟩, true⟩

private def physical12 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, some ⟨4, by decide⟩, true⟩

private def physical13 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, some ⟨4, by decide⟩, true⟩

private def physical14 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, some ⟨5, by decide⟩, true⟩

private def physical19 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, some ⟨7, by decide⟩, true⟩

private def physical20 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, some ⟨8, by decide⟩, true⟩

private def physical21 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, some ⟨8, by decide⟩, true⟩

private def physical22 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, some ⟨9, by decide⟩, true⟩

private def physical23 : SmallState :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, none, true⟩

private def physical24 : SmallState :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, none, true⟩

private def physical25 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, some ⟨0, by decide⟩, true⟩

private def physical26 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, some ⟨1, by decide⟩, true⟩

private def physical29 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, some ⟨2, by decide⟩, true⟩

private def physical30 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, some ⟨3, by decide⟩, true⟩

private def physical33 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, some ⟨4, by decide⟩, true⟩

private def physical34 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, some ⟨5, by decide⟩, true⟩

private def physical44 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, some ⟨0, by decide⟩, true⟩

private def physical45 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, some ⟨9, by decide⟩, true⟩

private theorem live_0_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical0) 5 =
      [.live (M.step a 2) physical3] := by
  rfl

private theorem live_0_8 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical0) 8 =
      [.live (M.step a 4) physical2] := by
  rfl

private theorem live_0_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical0) 9 =
      [.live (M.step a 4) physical3] := by
  rfl

private theorem live_0_10 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical0) 10 =
      [.live (M.step a 5) physical2] := by
  rfl

private theorem live_0_16 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical0) 16 =
      [.live (M.step a 8) physical2] := by
  rfl

private theorem live_1_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical1) 5 =
      [.live (M.step a 14) physical13, .live (M.step a 14) physical14, .done a (some ⟨7, by decide⟩)] := by
  rfl

private theorem live_1_8 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical1) 8 =
      [.live (M.step a 17) physical19, .live (M.step a 17) physical20] := by
  rfl

private theorem live_1_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical1) 9 =
      [.live (M.step a 18) physical21, .live (M.step a 18) physical22, .done a (some ⟨9, by decide⟩)] := by
  rfl

private theorem live_1_10 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical1) 10 =
      [.live (M.step a 9) physical4] := by
  rfl

private theorem live_1_16 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical1) 16 =
      [] := by
  rfl

private theorem live_2_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 2 =
      [.live (M.step a 1) physical2] := by
  rfl

private theorem live_2_3 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 3 =
      [.live (M.step a 1) physical3] := by
  rfl

private theorem live_2_4 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 4 =
      [.live (M.step a 2) physical2] := by
  rfl

private theorem live_2_6 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 6 =
      [.live (M.step a 3) physical2] := by
  rfl

private theorem live_2_7 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 7 =
      [.live (M.step a 3) physical3] := by
  rfl

private theorem live_2_8 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 8 =
      [.live (M.step a 4) physical2] := by
  rfl

private theorem live_2_10 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 10 =
      [.live (M.step a 5) physical2] := by
  rfl

private theorem live_2_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 13 =
      [.live (M.step a 6) physical3] := by
  rfl

private theorem live_2_16 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 16 =
      [.live (M.step a 8) physical2] := by
  rfl

private theorem live_3_0 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 0 =
      [.live (M.step a 10) physical23] := by
  rfl

private theorem live_3_1 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 1 =
      [.live (M.step a 10) physical24] := by
  rfl

private theorem live_3_4 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 4 =
      [.live (M.step a 12) physical23] := by
  rfl

private theorem live_3_6 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 6 =
      [.live (M.step a 13) physical23] := by
  rfl

private theorem live_3_7 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 7 =
      [.live (M.step a 13) physical24] := by
  rfl

private theorem live_3_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 9 =
      [.live (M.step a 9) physical3, .live (M.step a 14) physical24] := by
  rfl

private theorem live_3_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 13 =
      [.live (M.step a 16) physical24] := by
  rfl

private theorem live_4_3 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical4) 3 =
      [.live (M.step a 13) physical11, .live (M.step a 13) physical12] := by
  rfl

private theorem live_7_6 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical7) 6 =
      [.live (M.step a 4) physical33, .live (M.step a 4) physical34, .done a (some ⟨2, by decide⟩)] := by
  rfl

private theorem live_8_6 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical8) 6 =
      [.live (M.step a 13) physical11, .live (M.step a 13) physical12] := by
  rfl

private theorem live_11_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical11) 13 =
      [] := by
  rfl

private theorem live_11_18 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical11) 18 =
      [] := by
  rfl

private theorem live_12_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical12) 13 =
      [.live (M.step a 18) physical21, .live (M.step a 18) physical22, .done a (some ⟨9, by decide⟩)] := by
  rfl

private theorem live_12_18 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical12) 18 =
      [] := by
  rfl

private theorem live_13_1 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical13) 1 =
      [] := by
  rfl

private theorem live_14_1 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical14) 1 =
      [] := by
  rfl

private theorem live_19_8 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical19) 8 =
      [.live (M.step a 0) physical25, .live (M.step a 0) physical26, .done a (some ⟨0, by decide⟩)] := by
  rfl

private theorem live_20_8 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical20) 8 =
      [.live (M.step a 9) physical44] := by
  rfl

private theorem live_21_4 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical21) 4 =
      [] := by
  rfl

private theorem live_21_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical21) 9 =
      [.live (M.step a 0) physical25, .live (M.step a 0) physical26, .done a (some ⟨0, by decide⟩)] := by
  rfl

private theorem live_21_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical21) 13 =
      [.live (M.step a 4) physical33, .live (M.step a 4) physical34, .done a (some ⟨2, by decide⟩)] := by
  rfl

private theorem live_22_4 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical22) 4 =
      [] := by
  rfl

private theorem live_22_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical22) 9 =
      [.live (M.step a 9) physical44] := by
  rfl

private theorem live_22_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical22) 13 =
      [.live (M.step a 13) physical11, .live (M.step a 13) physical12] := by
  rfl

private theorem live_23_1 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 1 =
      [.live (M.step a 0) physical2] := by
  rfl

private theorem live_23_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 2 =
      [.live (M.step a 0) physical3] := by
  rfl

private theorem live_23_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 5 =
      [.live (M.step a 2) physical2] := by
  rfl

private theorem live_23_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 9 =
      [.live (M.step a 4) physical2, .live (M.step a 9) physical23] := by
  rfl

private theorem live_23_10 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 10 =
      [.live (M.step a 4) physical3] := by
  rfl

private theorem live_23_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 13 =
      [.live (M.step a 6) physical2] := by
  rfl

private theorem live_23_18 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 18 =
      [.live (M.step a 8) physical3] := by
  rfl

private theorem live_24_0 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical24) 0 =
      [.live (M.step a 9) physical24] := by
  rfl

private theorem live_24_4 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical24) 4 =
      [.live (M.step a 11) physical24] := by
  rfl

private theorem live_24_11 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical24) 11 =
      [.live (M.step a 15) physical23] := by
  rfl

private theorem live_24_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical24) 13 =
      [.live (M.step a 16) physical23] := by
  rfl

private theorem live_24_16 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical24) 16 =
      [.live (M.step a 17) physical24] := by
  rfl

private theorem live_24_17 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical24) 17 =
      [.live (M.step a 18) physical23] := by
  rfl

private theorem live_24_18 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical24) 18 =
      [.live (M.step a 18) physical24] := by
  rfl

private theorem live_25_0 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical25) 0 =
      [.live (M.step a 0) physical25, .live (M.step a 0) physical26, .done a (some ⟨0, by decide⟩)] := by
  rfl

private theorem live_25_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical25) 2 =
      [.live (M.step a 2) physical29, .live (M.step a 2) physical30, .done a (some ⟨1, by decide⟩)] := by
  rfl

private theorem live_25_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical25) 13 =
      [] := by
  rfl

private theorem live_26_0 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical26) 0 =
      [] := by
  rfl

private theorem live_26_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical26) 2 =
      [.live (M.step a 11) physical7, .live (M.step a 11) physical8] := by
  rfl

private theorem live_26_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical26) 13 =
      [] := by
  rfl

private theorem live_29_6 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical29) 6 =
      [.live (M.step a 4) physical33, .live (M.step a 4) physical34, .done a (some ⟨2, by decide⟩)] := by
  rfl

private theorem live_30_6 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical30) 6 =
      [.live (M.step a 13) physical11, .live (M.step a 13) physical12] := by
  rfl

private theorem live_33_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical33) 13 =
      [.live (M.step a 9) physical45] := by
  rfl

private theorem live_33_18 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical33) 18 =
      [] := by
  rfl

private theorem live_34_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical34) 13 =
      [.live (M.step a 18) physical21, .live (M.step a 18) physical22, .done a (some ⟨9, by decide⟩)] := by
  rfl

private theorem live_34_18 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical34) 18 =
      [] := by
  rfl

private theorem live_44_0 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical44) 0 =
      [.live (M.step a 9) physical44] := by
  rfl

private theorem live_44_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical44) 2 =
      [.live (M.step a 11) physical7, .live (M.step a 11) physical8] := by
  rfl

private theorem live_44_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical44) 13 =
      [] := by
  rfl

private theorem live_45_4 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical45) 4 =
      [] := by
  rfl

private theorem live_45_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical45) 9 =
      [.live (M.step a 0) physical25, .live (M.step a 0) physical26, .done a (some ⟨0, by decide⟩)] := by
  rfl

#check live_45_9

def savedLayerOne : Nat → List (Node BaseSize BaseSize)
  | 0 => [.echo (idx 0), .live (idx 0) physical0, .live (idx 0) physical1]
  | 1 => [.echo (idx 68718326), .live (idx 34431499) physical2]
  | 2 => [.echo (idx 133003895), .live (idx 98722141) physical2]
  | 3 => [.echo (idx 133003742), .live (idx 98722510) physical2]
  | 4 => [.echo (idx 133003592), .live (idx 98723308) physical3]
  | 5 => [.echo (idx 133010321), .live (idx 133024579) physical23]
  | 6 => [.echo (idx 133025744), .live (idx 133010446) physical2, .live (idx 133015048) physical23]
  | 7 => [.echo (idx 133055807), .live (idx 133003945) physical2, .live (idx 133030492) physical3]
  | 8 => [.echo (idx 133018334), .live (idx 133003456) physical3, .live (idx 133025878) physical24]
  | 9 => [.echo (idx 34431499), .live (idx 17287327) physical2, .live (idx 73003775) physical19, .live (idx 73003775) physical20]
  | 10 => [.echo (idx 98722141), .live (idx 17293684) physical2, .live (idx 407295983) physical25, .live (idx 407295983) physical26, .live (idx 415875416) physical44, .done (idx 73003775) (some ⟨0, by decide⟩)]
  | 11 => [.echo (idx 98722510), .live (idx 17293720) physical2, .live (idx 377289251) physical7, .live (idx 377315393) physical7, .live (idx 377289251) physical8, .live (idx 377315393) physical8, .live (idx 364431830) physical29, .live (idx 364431830) physical30, .done (idx 407295983) (some ⟨1, by decide⟩)]
  | 12 => [.echo (idx 98723308), .live (idx 17297683) physical2, .live (idx 325860569) physical11, .live (idx 325867691) physical11, .live (idx 325882838) physical11, .live (idx 325860569) physical12, .live (idx 325867691) physical12, .live (idx 325882838) physical12, .live (idx 300146612) physical33, .live (idx 300153140) physical33, .live (idx 300161159) physical33, .live (idx 300146612) physical34, .live (idx 300153140) physical34, .live (idx 300161159) physical34, .done (idx 364431830) (some ⟨2, by decide⟩), .done (idx 377289251) (some ⟨2, by decide⟩), .done (idx 377315393) (some ⟨2, by decide⟩)]
  | 13 => [.echo (idx 133024579), .live (idx 98726674) physical3, .live (idx 133000331) physical21, .live (idx 133003598) physical21, .live (idx 133003922) physical21, .live (idx 133010726) physical21, .live (idx 133010732) physical21, .live (idx 133055876) physical21, .live (idx 133000331) physical22, .live (idx 133003598) physical22, .live (idx 133003922) physical22, .live (idx 133010726) physical22, .live (idx 133010732) physical22, .live (idx 133055876) physical22, .live (idx 133003598) physical45, .live (idx 133025879) physical45, .live (idx 133045778) physical45, .done (idx 300146612) (some ⟨9, by decide⟩), .done (idx 300153140) (some ⟨9, by decide⟩), .done (idx 300161159) (some ⟨9, by decide⟩), .done (idx 325860569) (some ⟨9, by decide⟩), .done (idx 325867691) (some ⟨9, by decide⟩), .done (idx 325882838) (some ⟨9, by decide⟩)]
  | 14 => [.echo (idx 133010446), .live (idx 133013653) physical23]
  | 15 => [.echo (idx 133015048), .live (idx 98726974) physical3, .live (idx 133025605) physical24, .live (idx 133000331) physical25, .live (idx 133003901) physical25, .live (idx 133003922) physical25, .live (idx 133010429) physical25, .live (idx 133010726) physical25, .live (idx 133010753) physical25, .live (idx 133025900) physical25, .live (idx 133030058) physical25, .live (idx 133000331) physical26, .live (idx 133003901) physical26, .live (idx 133003922) physical26, .live (idx 133010429) physical26, .live (idx 133010726) physical26, .live (idx 133010753) physical26, .live (idx 133025900) physical26, .live (idx 133030058) physical26, .live (idx 133000358) physical44, .live (idx 133003598) physical44, .live (idx 133010450) physical44, .live (idx 133010456) physical44, .live (idx 133018469) physical44, .live (idx 133018475) physical44, .done (idx 133000331) (some ⟨0, by decide⟩), .done (idx 133003598) (some ⟨0, by decide⟩), .done (idx 133003922) (some ⟨0, by decide⟩), .done (idx 133010726) (some ⟨0, by decide⟩), .done (idx 133010732) (some ⟨0, by decide⟩), .done (idx 133025879) (some ⟨0, by decide⟩), .done (idx 133045778) (some ⟨0, by decide⟩), .done (idx 133055876) (some ⟨0, by decide⟩)]
  | 16 => [.echo (idx 133003945), .live (idx 133010668) physical2]
  | 17 => [.echo (idx 133030492), .live (idx 133009123) physical23, .live (idx 133051741) physical24, .live (idx 133000331) physical25, .live (idx 133003901) physical25, .live (idx 133003922) physical25, .live (idx 133010726) physical25, .live (idx 133010732) physical25, .live (idx 133000331) physical26, .live (idx 133003901) physical26, .live (idx 133003922) physical26, .live (idx 133010726) physical26, .live (idx 133010732) physical26, .live (idx 133000331) physical44, .live (idx 133018475) physical44, .live (idx 133025873) physical44, .live (idx 133025879) physical44, .live (idx 133045772) physical44, .live (idx 133045778) physical44, .done (idx 133000331) (some ⟨0, by decide⟩), .done (idx 133003901) (some ⟨0, by decide⟩), .done (idx 133003922) (some ⟨0, by decide⟩), .done (idx 133010429) (some ⟨0, by decide⟩), .done (idx 133010726) (some ⟨0, by decide⟩), .done (idx 133010753) (some ⟨0, by decide⟩), .done (idx 133025900) (some ⟨0, by decide⟩), .done (idx 133030058) (some ⟨0, by decide⟩)]
  | 18 => [.echo (idx 133003456), .live (idx 133010422) physical3]
  | 19 => [.echo (idx 133025878), .live (idx 133011685) physical2, .live (idx 133003549) physical23]
  | 20 => [.echo (idx 43003289), .live (idx 21573370) physical2, .live (idx 38717244) physical4]
  | 21 => [.echo (idx 295873328), .live (idx 154439329) physical3, .live (idx 257298077) physical11, .live (idx 257298077) physical12]
  | 22 => [.echo (idx 325898690), .live (idx 973009862) physical21, .live (idx 973009862) physical22, .live (idx 201582079) physical24, .done (idx 257298077) (some ⟨9, by decide⟩)]
  | 23 => [.echo (idx 300153368), .live (idx 625867117) physical24]
  | 24 => [.echo (idx 133010330), .live (idx 133003645) physical23]
  | 25 => [.echo (idx 133025801), .live (idx 133010326) physical2, .live (idx 133018492) physical23]
  | 26 => [.echo (idx 133055807), .live (idx 133003945) physical2, .live (idx 133029898) physical3]
  | 27 => [.echo (idx 21573370), .live (idx 13000951) physical3, .live (idx 60146834) physical13, .live (idx 60146834) physical14, .done (idx 0) (some ⟨7, by decide⟩)]
  | 28 => [.echo (idx 38717244), .live (idx 17287327) physical3, .live (idx 77289521) physical21, .live (idx 77289521) physical22, .done (idx 0) (some ⟨9, by decide⟩)]
  | 29 => [.echo (idx 154439329), .live (idx 115867249) physical24]
  | 30 => [.echo (idx 257298077), .live (idx 133003583) physical11, .live (idx 133003583) physical12, .live (idx 133003798) physical24, .live (idx 133003886) physical33, .live (idx 133003886) physical34, .done (idx 77289521) (some ⟨2, by decide⟩)]
  | 31 => [.echo (idx 201582079), .live (idx 133024612) physical24]
  | 32 => [.echo (idx 973009862), .live (idx 133003813) physical24]
  | 33 => [.echo (idx 625867117), .live (idx 133014703) physical23]
  | 34 => [.echo (idx 133003645), .live (idx 133011985) physical3]
  | 35 => [.echo (idx 133010326), .live (idx 133025473) physical23]
  | 36 => [.echo (idx 133018492), .live (idx 133013485) physical3, .live (idx 133010662) physical24]
  | 37 => [.echo (idx 133003945), .live (idx 133054030) physical2]
  | 38 => [.echo (idx 133029898), .live (idx 133009123) physical23, .live (idx 133010458) physical24]
  | _ => []

private theorem savedLayerOne_initial (A : DFA BaseSize) :
    InitialLayer A A (savedLayerOne 0) :=
  initialLayer_exact A A

/- The routing certificates below contain only propositions. They record the
two finite membership inclusions for the existing layer lists, including
duplicate outputs. Concrete states and encoded child indices are supplied
only as opaque equality propositions at each use. No commutative rewrite
search is used in the finite-layer proofs. -/

private theorem membership_route_00 (p0 p1 : Prop) :
    (p0 ∨ p1) ↔
      (p0 ∨ p1) := Iff.rfl

private theorem membership_route_01 (p0 p1 p2 : Prop) :
    (p0 ∨ p1 ∨ p2) ↔
      (p0 ∨ p1 ∨ p2) := Iff.rfl

private theorem membership_route_02 (p0 p1 p2 p3 : Prop) :
    (p0 ∨ p1 ∨ p2 ∨ p3) ↔
      (p0 ∨ p1 ∨ p2 ∨ p3) := Iff.rfl

private theorem membership_route_03 (p0 p1 p2 p3 p4 p5 : Prop) :
    (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5) ↔
      (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p5 ∨ p4) := by
  constructor
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h4)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h4)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))

private theorem membership_route_04 (p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop) :
    (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) ↔
      (p0 ∨ p1 ∨ p6 ∨ p7 ∨ p8 ∨ p2 ∨ p4 ∨ p3 ∨ p5) := by
  constructor
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h5))))))))
    · exact Or.inr (Or.inr (Or.inl h6))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h7)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h4))))))))
    · exact Or.inr (Or.inr (Or.inl h5))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h7)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))))

private theorem membership_route_05 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop) :
    (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) ↔
      (p0 ∨ p1 ∨ p8 ∨ p11 ∨ p15 ∨ p10 ∨ p13 ∨ p16 ∨ p2 ∨ p5 ∨ p4 ∨ p7 ∨ p9 ∨ p12 ∨ p14 ∨ p3 ∨ p6) := by
  constructor
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h6))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))))))))
    · exact Or.inr (Or.inr (Or.inl h8))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h11)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16)))))))
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h7))))))))))))))))
    · exact Or.inr (Or.inr (Or.inl h8))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h15)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16))))))

private theorem membership_route_06 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop) :
    (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) ↔
      (p0 ∨ p1 ∨ p2 ∨ p8 ∨ p20 ∨ p6 ∨ p12 ∨ p21 ∨ p7 ∨ p13 ∨ p22 ∨ p14 ∨ p15 ∨ p16 ∨ p4 ∨ p10 ∨ p17 ∨ p3 ∨ p9 ∨ p18 ∨ p5 ∨ p11 ∨ p19) := by
  constructor
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h8)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11)))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h17))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h18)))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h19))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h20))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))))))))
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h10))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h17)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h18)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h20)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22)))))))))))))))))))

private theorem membership_route_07 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop) :
    (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32) ↔
      (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p11 ∨ p25 ∨ p6 ∨ p14 ∨ p26 ∨ p4 ∨ p12 ∨ p27 ∨ p7 ∨ p15 ∨ p28 ∨ p8 ∨ p16 ∨ p29 ∨ p9 ∨ p17 ∨ p32 ∨ p19 ∨ p24 ∨ p20 ∨ p22 ∨ p21 ∨ p23 ∨ p6 ∨ p14 ∨ p26 ∨ p5 ∨ p13 ∨ p30 ∨ p10 ∨ p18 ∨ p31) := by
  constructor
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10)))))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13)))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h17)))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h18))))))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19)))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h20)))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21)))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h24))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h26))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h27)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h28))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h29)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h30))))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h31)))))))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h32))))))))))))))))))))
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11)))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h17)))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h18)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h20))))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21)))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h24))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25)))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h26)))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h27))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h28))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h29))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h30)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h31)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h32))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h33))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h34))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h35)))))))))))))))))))))))))))))))

private theorem membership_route_08 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop) :
    (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) ↔
      (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p8 ∨ p19 ∨ p5 ∨ p10 ∨ p20 ∨ p4 ∨ p9 ∨ p21 ∨ p3 ∨ p8 ∨ p22 ∨ p6 ∨ p11 ∨ p23 ∨ p7 ∨ p12 ∨ p24 ∨ p4 ∨ p9 ∨ p25 ∨ p7 ∨ p12 ∨ p26 ∨ p13 ∨ p14 ∨ p16 ∨ p15 ∨ p18 ∨ p17) := by
  constructor
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12)))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13)))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16)))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h17))))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h18)))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h20))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h24))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25)))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h26))))))))))))))))))))))))))
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11)))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h12)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h17)))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h18)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h20))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23)))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h24)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h26))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h27)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h28))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h29))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h30)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h31))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h32)))))))))))))))))

private theorem membership_route_09 (p0 p1 p2 p3 p4 : Prop) :
    (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4) ↔
      (p0 ∨ p3 ∨ p1 ∨ p2 ∨ p4) := by
  constructor
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4
    · exact Or.inl h0
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (h4))))
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4
    · exact Or.inl h0
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (h4))))

private theorem membership_route_10 (p0 p1 p2 p3 p4 : Prop) :
    (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4) ↔
      (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4) := Iff.rfl

private theorem membership_route_11 (p0 p1 p2 p3 p4 p5 p6 : Prop) :
    (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) ↔
      (p0 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p1 ∨ p2) := by
  constructor
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inl h0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h2))))))
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h4))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
  · intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inl h0
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h4))))))
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr (Or.inl h6))

private theorem one_0_16 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 0) 16 (savedLayerOne 1) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_0_16, live_1_16, base_0 A h, base_102 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 68718326))
      (t = .live (idx 34431499) physical2))

private theorem one_1_16 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 1) 16 (savedLayerOne 2) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_16, base_1 A h, base_103 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133003895))
      (t = .live (idx 98722141) physical2))

private theorem one_2_4 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 2) 4 (savedLayerOne 3) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_4, base_2 A h, base_104 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133003742))
      (t = .live (idx 98722510) physical2))

private theorem one_3_13 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 3) 13 (savedLayerOne 4) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_13, base_3 A h, base_105 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133003592))
      (t = .live (idx 98723308) physical3))

private theorem one_4_6 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 4) 6 (savedLayerOne 5) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_6, base_4 A h, base_106 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133010321))
      (t = .live (idx 133024579) physical23))

private theorem one_5_9 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 5) 9 (savedLayerOne 6) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_9, base_5 A h, base_6 A h, base_107 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133025744))
      (t = .live (idx 133010446) physical2)
      (t = .live (idx 133015048) physical23))

private theorem one_6_2 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 6) 2 (savedLayerOne 7) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_2, live_23_2, base_7 A h, base_8 A h, base_108 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133055807))
      (t = .live (idx 133003945) physical2)
      (t = .live (idx 133030492) physical3))

private theorem one_7_7 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 7) 7 (savedLayerOne 8) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_7, live_3_7, base_9 A h, base_10 A h, base_109 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133018334))
      (t = .live (idx 133003456) physical3)
      (t = .live (idx 133025878) physical24))

private theorem one_0_8 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 0) 8 (savedLayerOne 9) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_0_8, live_1_8, base_0 A h, base_11 A h, base_12 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_02
      (t = .echo (idx 34431499))
      (t = .live (idx 17287327) physical2)
      (t = .live (idx 73003775) physical19)
      (t = .live (idx 73003775) physical20))

private theorem one_9_8 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 9) 8 (savedLayerOne 10) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_8, live_19_8, live_20_8, base_1 A h, base_13 A h, base_14 A h, base_15 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_03
      (t = .echo (idx 98722141))
      (t = .live (idx 17293684) physical2)
      (t = .live (idx 407295983) physical25)
      (t = .live (idx 407295983) physical26)
      (t = .live (idx 415875416) physical44)
      (t = .done (idx 73003775) (some ⟨0, by decide⟩)))

private theorem one_10_2 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 10) 2 (savedLayerOne 11) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_2, live_25_2, live_26_2, live_44_2, base_2 A h, base_16 A h, base_17 A h, base_18 A h, base_19 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_04
      (t = .echo (idx 98722510))
      (t = .live (idx 17293720) physical2)
      (t = .live (idx 377289251) physical7)
      (t = .live (idx 377315393) physical7)
      (t = .live (idx 377289251) physical8)
      (t = .live (idx 377315393) physical8)
      (t = .live (idx 364431830) physical29)
      (t = .live (idx 364431830) physical30)
      (t = .done (idx 407295983) (some ⟨1, by decide⟩)))

private theorem one_11_6 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 11) 6 (savedLayerOne 12) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_6, live_7_6, live_8_6, live_29_6, live_30_6, base_3 A h, base_20 A h, base_21 A h, base_22 A h, base_23 A h, base_24 A h, base_25 A h, base_26 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_05
      (t = .echo (idx 98723308))
      (t = .live (idx 17297683) physical2)
      (t = .live (idx 325860569) physical11)
      (t = .live (idx 325867691) physical11)
      (t = .live (idx 325882838) physical11)
      (t = .live (idx 325860569) physical12)
      (t = .live (idx 325867691) physical12)
      (t = .live (idx 325882838) physical12)
      (t = .live (idx 300146612) physical33)
      (t = .live (idx 300153140) physical33)
      (t = .live (idx 300161159) physical33)
      (t = .live (idx 300146612) physical34)
      (t = .live (idx 300153140) physical34)
      (t = .live (idx 300161159) physical34)
      (t = .done (idx 364431830) (some ⟨2, by decide⟩))
      (t = .done (idx 377289251) (some ⟨2, by decide⟩))
      (t = .done (idx 377315393) (some ⟨2, by decide⟩)))

#check one_11_6

private theorem one_12_13 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 12) 13 (savedLayerOne 13) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_13, live_11_13, live_12_13, live_33_13, live_34_13, base_4 A h, base_27 A h, base_28 A h, base_29 A h, base_30 A h, base_31 A h, base_32 A h, base_33 A h, base_34 A h, base_35 A h, base_36 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_06
      (t = .echo (idx 133024579))
      (t = .live (idx 98726674) physical3)
      (t = .live (idx 133000331) physical21)
      (t = .live (idx 133003598) physical21)
      (t = .live (idx 133003922) physical21)
      (t = .live (idx 133010726) physical21)
      (t = .live (idx 133010732) physical21)
      (t = .live (idx 133055876) physical21)
      (t = .live (idx 133000331) physical22)
      (t = .live (idx 133003598) physical22)
      (t = .live (idx 133003922) physical22)
      (t = .live (idx 133010726) physical22)
      (t = .live (idx 133010732) physical22)
      (t = .live (idx 133055876) physical22)
      (t = .live (idx 133003598) physical45)
      (t = .live (idx 133025879) physical45)
      (t = .live (idx 133045778) physical45)
      (t = .done (idx 300146612) (some ⟨9, by decide⟩))
      (t = .done (idx 300153140) (some ⟨9, by decide⟩))
      (t = .done (idx 300161159) (some ⟨9, by decide⟩))
      (t = .done (idx 325860569) (some ⟨9, by decide⟩))
      (t = .done (idx 325867691) (some ⟨9, by decide⟩))
      (t = .done (idx 325882838) (some ⟨9, by decide⟩)))

private theorem one_13_4 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 13) 4 (savedLayerOne 14) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_4, live_21_4, live_22_4, live_45_4, base_5 A h, base_37 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133010446))
      (t = .live (idx 133013653) physical23))

private theorem one_13_9 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 13) 9 (savedLayerOne 15) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_9, live_21_9, live_22_9, live_45_9, base_6 A h, base_38 A h, base_39 A h, base_40 A h, base_41 A h, base_42 A h, base_43 A h, base_44 A h, base_45 A h, base_46 A h, base_47 A h, base_48 A h, base_49 A h, base_50 A h, base_51 A h, base_52 A h, base_53 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_07
      (t = .echo (idx 133015048))
      (t = .live (idx 98726974) physical3)
      (t = .live (idx 133025605) physical24)
      (t = .live (idx 133000331) physical25)
      (t = .live (idx 133003901) physical25)
      (t = .live (idx 133003922) physical25)
      (t = .live (idx 133010429) physical25)
      (t = .live (idx 133010726) physical25)
      (t = .live (idx 133010753) physical25)
      (t = .live (idx 133025900) physical25)
      (t = .live (idx 133030058) physical25)
      (t = .live (idx 133000331) physical26)
      (t = .live (idx 133003901) physical26)
      (t = .live (idx 133003922) physical26)
      (t = .live (idx 133010429) physical26)
      (t = .live (idx 133010726) physical26)
      (t = .live (idx 133010753) physical26)
      (t = .live (idx 133025900) physical26)
      (t = .live (idx 133030058) physical26)
      (t = .live (idx 133000358) physical44)
      (t = .live (idx 133003598) physical44)
      (t = .live (idx 133010450) physical44)
      (t = .live (idx 133010456) physical44)
      (t = .live (idx 133018469) physical44)
      (t = .live (idx 133018475) physical44)
      (t = .done (idx 133000331) (some ⟨0, by decide⟩))
      (t = .done (idx 133003598) (some ⟨0, by decide⟩))
      (t = .done (idx 133003922) (some ⟨0, by decide⟩))
      (t = .done (idx 133010726) (some ⟨0, by decide⟩))
      (t = .done (idx 133010732) (some ⟨0, by decide⟩))
      (t = .done (idx 133025879) (some ⟨0, by decide⟩))
      (t = .done (idx 133045778) (some ⟨0, by decide⟩))
      (t = .done (idx 133055876) (some ⟨0, by decide⟩)))

private theorem one_14_1 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 14) 1 (savedLayerOne 16) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_1, base_7 A h, base_54 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133003945))
      (t = .live (idx 133010668) physical2))

private theorem one_15_0 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 15) 0 (savedLayerOne 17) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_0, live_24_0, live_25_0, live_26_0, live_44_0, base_8 A h, base_40 A h, base_42 A h, base_43 A h, base_47 A h, base_55 A h, base_56 A h, base_57 A h, base_58 A h, base_59 A h, base_60 A h, base_61 A h, base_62 A h, base_63 A h, base_64 A h, base_65 A h, base_66 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_08
      (t = .echo (idx 133030492))
      (t = .live (idx 133009123) physical23)
      (t = .live (idx 133051741) physical24)
      (t = .live (idx 133000331) physical25)
      (t = .live (idx 133003901) physical25)
      (t = .live (idx 133003922) physical25)
      (t = .live (idx 133010726) physical25)
      (t = .live (idx 133010732) physical25)
      (t = .live (idx 133000331) physical26)
      (t = .live (idx 133003901) physical26)
      (t = .live (idx 133003922) physical26)
      (t = .live (idx 133010726) physical26)
      (t = .live (idx 133010732) physical26)
      (t = .live (idx 133000331) physical44)
      (t = .live (idx 133018475) physical44)
      (t = .live (idx 133025873) physical44)
      (t = .live (idx 133025879) physical44)
      (t = .live (idx 133045772) physical44)
      (t = .live (idx 133045778) physical44)
      (t = .done (idx 133000331) (some ⟨0, by decide⟩))
      (t = .done (idx 133003901) (some ⟨0, by decide⟩))
      (t = .done (idx 133003922) (some ⟨0, by decide⟩))
      (t = .done (idx 133010429) (some ⟨0, by decide⟩))
      (t = .done (idx 133010726) (some ⟨0, by decide⟩))
      (t = .done (idx 133010753) (some ⟨0, by decide⟩))
      (t = .done (idx 133025900) (some ⟨0, by decide⟩))
      (t = .done (idx 133030058) (some ⟨0, by decide⟩)))

private theorem one_16_3 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 16) 3 (savedLayerOne 18) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_3, base_9 A h, base_67 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133003456))
      (t = .live (idx 133010422) physical3))

#check one_16_3

private theorem one_17_13 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 17) 13 (savedLayerOne 19) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_13, live_24_13, live_25_13, live_26_13, live_44_13, base_10 A h, base_68 A h, base_69 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133025878))
      (t = .live (idx 133011685) physical2)
      (t = .live (idx 133003549) physical23))

private theorem one_0_10 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 0) 10 (savedLayerOne 20) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_0_10, live_1_10, base_70 A h, base_71 A h, base_110 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 43003289))
      (t = .live (idx 21573370) physical2)
      (t = .live (idx 38717244) physical4))

private theorem one_20_3 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 20) 3 (savedLayerOne 21) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_3, live_4_3, base_72 A h, base_73 A h, base_111 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_02
      (t = .echo (idx 295873328))
      (t = .live (idx 154439329) physical3)
      (t = .live (idx 257298077) physical11)
      (t = .live (idx 257298077) physical12))

private theorem one_21_13 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 21) 13 (savedLayerOne 22) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_13, live_11_13, live_12_13, base_74 A h, base_75 A h, base_112 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_09
      (t = .echo (idx 325898690))
      (t = .live (idx 973009862) physical21)
      (t = .live (idx 973009862) physical22)
      (t = .live (idx 201582079) physical24)
      (t = .done (idx 257298077) (some ⟨9, by decide⟩)))

private theorem one_22_4 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 22) 4 (savedLayerOne 23) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_21_4, live_22_4, live_24_4, base_76 A h, base_113 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 300153368))
      (t = .live (idx 625867117) physical24))

private theorem one_23_17 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 23) 17 (savedLayerOne 24) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_24_17, base_77 A h, base_114 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133010330))
      (t = .live (idx 133003645) physical23))

private theorem one_24_9 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 24) 9 (savedLayerOne 25) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_9, base_78 A h, base_79 A h, base_115 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133025801))
      (t = .live (idx 133010326) physical2)
      (t = .live (idx 133018492) physical23))

private theorem one_25_10 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 25) 10 (savedLayerOne 26) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_10, live_23_10, base_80 A h, base_81 A h, base_116 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133055807))
      (t = .live (idx 133003945) physical2)
      (t = .live (idx 133029898) physical3))

private theorem one_26_7 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 26) 7 (savedLayerOne 8) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_7, live_3_7, base_9 A h, base_82 A h, base_109 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133018334))
      (t = .live (idx 133003456) physical3)
      (t = .live (idx 133025878) physical24))

private theorem one_0_5 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 0) 5 (savedLayerOne 27) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_0_5, live_1_5, base_70 A h, base_83 A h, base_84 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_10
      (t = .echo (idx 21573370))
      (t = .live (idx 13000951) physical3)
      (t = .live (idx 60146834) physical13)
      (t = .live (idx 60146834) physical14)
      (t = .done (idx 0) (some ⟨7, by decide⟩)))

private theorem one_0_9 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 0) 9 (savedLayerOne 28) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_0_9, live_1_9, base_11 A h, base_71 A h, base_85 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_10
      (t = .echo (idx 38717244))
      (t = .live (idx 17287327) physical3)
      (t = .live (idx 77289521) physical21)
      (t = .live (idx 77289521) physical22)
      (t = .done (idx 0) (some ⟨9, by decide⟩)))

private theorem one_27_1 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 27) 1 (savedLayerOne 29) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_1, live_13_1, live_14_1, base_72 A h, base_86 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 154439329))
      (t = .live (idx 115867249) physical24))

private theorem one_28_13 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 28) 13 (savedLayerOne 30) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_13, live_21_13, live_22_13, base_73 A h, base_87 A h, base_88 A h, base_89 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_11
      (t = .echo (idx 257298077))
      (t = .live (idx 133003583) physical11)
      (t = .live (idx 133003583) physical12)
      (t = .live (idx 133003798) physical24)
      (t = .live (idx 133003886) physical33)
      (t = .live (idx 133003886) physical34)
      (t = .done (idx 77289521) (some ⟨2, by decide⟩)))

private theorem one_29_16 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 29) 16 (savedLayerOne 31) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_24_16, base_74 A h, base_90 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 201582079))
      (t = .live (idx 133024612) physical24))

private theorem one_30_18 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 30) 18 (savedLayerOne 32) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_11_18, live_12_18, live_24_18, live_33_18, live_34_18, base_75 A h, base_91 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 973009862))
      (t = .live (idx 133003813) physical24))

#check one_30_18

private theorem one_31_11 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 31) 11 (savedLayerOne 33) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_24_11, base_76 A h, base_92 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 625867117))
      (t = .live (idx 133014703) physical23))

private theorem one_33_18 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 33) 18 (savedLayerOne 34) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_18, base_77 A h, base_93 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133003645))
      (t = .live (idx 133011985) physical3))

private theorem one_34_4 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 34) 4 (savedLayerOne 35) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_4, base_78 A h, base_94 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133010326))
      (t = .live (idx 133025473) physical23))

private theorem one_34_9 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 34) 9 (savedLayerOne 36) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_9, base_79 A h, base_95 A h, base_96 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133018492))
      (t = .live (idx 133013485) physical3)
      (t = .live (idx 133010662) physical24))

private theorem one_35_5 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 35) 5 (savedLayerOne 37) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_5, base_80 A h, base_97 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133003945))
      (t = .live (idx 133054030) physical2))

private theorem one_36_4 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 36) 4 (savedLayerOne 38) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_4, live_24_4, base_81 A h, base_98 A h, base_99 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133029898))
      (t = .live (idx 133009123) physical23)
      (t = .live (idx 133010458) physical24))

private theorem one_37_3 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 37) 3 (savedLayerOne 18) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_3, base_9 A h, base_100 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133003456))
      (t = .live (idx 133010422) physical3))

private theorem one_38_13 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 38) 13 (savedLayerOne 19) := by
  apply advance_exact A A
  intro t
  simpa only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_13, live_24_13, base_68 A h, base_82 A h, base_101 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133025878))
      (t = .live (idx 133011685) physical2)
      (t = .live (idx 133003549) physical23))

/- The following finite certificates quantify over an arbitrary parent DFA
and an uninterpreted child function. Their simplifier never sees encodeMask,
layerMask, or the concrete determinized powerset representation. -/

private def symbolicOuterLayer {P : Nat} (c : Nat → Fin P) : Nat →
    List (Node BaseSize P)
  | 0 => [.echo (idx 0), .live (c 0) physical0, .live (c 0) physical1]
  | 1 => [.echo (idx 68718326), .live (c 9) physical2]
  | 2 => [.echo (idx 133003895), .live (c 10) physical2]
  | 3 => [.echo (idx 133003742), .live (c 11) physical2]
  | 4 => [.echo (idx 133003592), .live (c 12) physical3]
  | 5 => [.echo (idx 133010321), .live (c 13) physical23]
  | 6 => [.echo (idx 133025744), .live (c 14) physical2, .live (c 15) physical23]
  | 7 => [.echo (idx 133055807), .live (c 16) physical2, .live (c 17) physical3]
  | 8 => [.echo (idx 133018334), .live (c 18) physical3, .live (c 19) physical24]
  | 9 => [.echo (idx 43003289), .live (c 27) physical2, .live (c 28) physical4]
  | 10 => [.echo (idx 295873328), .live (c 29) physical3, .live (c 30) physical11, .live (c 30) physical12]
  | 11 => [.echo (idx 325898690), .live (c 32) physical21, .live (c 32) physical22, .live (c 31) physical24, .done (c 30) (some ⟨9, by decide⟩)]
  | 12 => [.echo (idx 300153368), .live (c 33) physical24]
  | 13 => [.echo (idx 133010330), .live (c 34) physical23]
  | 14 => [.echo (idx 133025801), .live (c 35) physical2, .live (c 36) physical23]
  | 15 => [.echo (idx 133055807), .live (c 37) physical2, .live (c 38) physical3]
  | _ => []

private theorem symbolic_two_0_16 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 0) 8 = c 9) :
    LayerStep A M (symbolicOuterLayer c 0) 16
      (symbolicOuterLayer c 1) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_0_16, live_1_16, base_102 A h, hc0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 68718326))
      (t = .live (c 9) physical2))

private theorem symbolic_two_1_16 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 9) 8 = c 10) :
    LayerStep A M (symbolicOuterLayer c 1) 16
      (symbolicOuterLayer c 2) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_16, base_103 A h, hc0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133003895))
      (t = .live (c 10) physical2))

private theorem symbolic_two_2_4 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 10) 2 = c 11) :
    LayerStep A M (symbolicOuterLayer c 2) 4
      (symbolicOuterLayer c 3) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_4, base_104 A h, hc0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133003742))
      (t = .live (c 11) physical2))

private theorem symbolic_two_3_13 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 11) 6 = c 12) :
    LayerStep A M (symbolicOuterLayer c 3) 13
      (symbolicOuterLayer c 4) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_13, base_105 A h, hc0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133003592))
      (t = .live (c 12) physical3))

#check symbolic_two_3_13

private theorem symbolic_two_4_6 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 12) 13 = c 13) :
    LayerStep A M (symbolicOuterLayer c 4) 6
      (symbolicOuterLayer c 5) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_6, base_106 A h, hc0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133010321))
      (t = .live (c 13) physical23))

private theorem symbolic_two_5_9 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 13) 4 = c 14)
    (hc1 : M.step (c 13) 9 = c 15) :
    LayerStep A M (symbolicOuterLayer c 5) 9
      (symbolicOuterLayer c 6) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_9, base_107 A h, hc0, hc1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133025744))
      (t = .live (c 14) physical2)
      (t = .live (c 15) physical23))

private theorem symbolic_two_6_2 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 14) 1 = c 16)
    (hc1 : M.step (c 15) 0 = c 17) :
    LayerStep A M (symbolicOuterLayer c 6) 2
      (symbolicOuterLayer c 7) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_2, live_23_2, base_108 A h, hc0, hc1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133055807))
      (t = .live (c 16) physical2)
      (t = .live (c 17) physical3))

private theorem symbolic_two_7_7 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 16) 3 = c 18)
    (hc1 : M.step (c 17) 13 = c 19) :
    LayerStep A M (symbolicOuterLayer c 7) 7
      (symbolicOuterLayer c 8) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_7, live_3_7, base_109 A h, hc0, hc1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133018334))
      (t = .live (c 18) physical3)
      (t = .live (c 19) physical24))

#check symbolic_two_7_7

private theorem symbolic_two_0_10 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 0) 5 = c 27)
    (hc1 : M.step (c 0) 9 = c 28) :
    LayerStep A M (symbolicOuterLayer c 0) 10
      (symbolicOuterLayer c 9) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_0_10, live_1_10, base_110 A h, hc0, hc1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 43003289))
      (t = .live (c 27) physical2)
      (t = .live (c 28) physical4))

private theorem symbolic_two_9_3 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 27) 1 = c 29)
    (hc1 : M.step (c 28) 13 = c 30) :
    LayerStep A M (symbolicOuterLayer c 9) 3
      (symbolicOuterLayer c 10) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_3, live_4_3, base_111 A h, hc0, hc1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_02
      (t = .echo (idx 295873328))
      (t = .live (c 29) physical3)
      (t = .live (c 30) physical11)
      (t = .live (c 30) physical12))

private theorem symbolic_two_10_13 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 29) 16 = c 31)
    (hc1 : M.step (c 30) 18 = c 32) :
    LayerStep A M (symbolicOuterLayer c 10) 13
      (symbolicOuterLayer c 11) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_13, live_11_13, live_12_13, base_112 A h, hc0, hc1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_09
      (t = .echo (idx 325898690))
      (t = .live (c 32) physical21)
      (t = .live (c 32) physical22)
      (t = .live (c 31) physical24)
      (t = .done (c 30) (some ⟨9, by decide⟩)))

private theorem symbolic_two_11_4 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 31) 11 = c 33) :
    LayerStep A M (symbolicOuterLayer c 11) 4
      (symbolicOuterLayer c 12) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_21_4, live_22_4, live_24_4, base_113 A h, hc0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 300153368))
      (t = .live (c 33) physical24))

#check symbolic_two_11_4

private theorem symbolic_two_12_17 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 33) 18 = c 34) :
    LayerStep A M (symbolicOuterLayer c 12) 17
      (symbolicOuterLayer c 13) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_24_17, base_114 A h, hc0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_00
      (t = .echo (idx 133010330))
      (t = .live (c 34) physical23))

private theorem symbolic_two_13_9 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 34) 4 = c 35)
    (hc1 : M.step (c 34) 9 = c 36) :
    LayerStep A M (symbolicOuterLayer c 13) 9
      (symbolicOuterLayer c 14) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_9, base_115 A h, hc0, hc1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133025801))
      (t = .live (c 35) physical2)
      (t = .live (c 36) physical23))

private theorem symbolic_two_14_10 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 35) 5 = c 37)
    (hc1 : M.step (c 36) 4 = c 38) :
    LayerStep A M (symbolicOuterLayer c 14) 10
      (symbolicOuterLayer c 15) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_10, live_23_10, base_116 A h, hc0, hc1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133055807))
      (t = .live (c 37) physical2)
      (t = .live (c 38) physical3))

private theorem symbolic_two_15_7 {P : Nat} (A : DFA BaseSize)
    (M : DFA P) (c : Nat → Fin P) (h : BaseFacts A)
    (hc0 : M.step (c 37) 3 = c 18)
    (hc1 : M.step (c 38) 13 = c 19) :
    LayerStep A M (symbolicOuterLayer c 15) 7
      (symbolicOuterLayer c 8) := by
  apply advance_exact A M
  intro t
  simpa only [symbolicOuterLayer, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_7, live_3_7, base_109 A h, hc0, hc1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] using
    (membership_route_01
      (t = .echo (idx 133018334))
      (t = .live (c 18) physical3)
      (t = .live (c 19) physical24))

#check symbolic_two_15_7

#check one_38_13

noncomputable def child (A : DFA BaseSize) :
    Nat → Fin (machine A A).maskStates.length
  | 0 => (observer A A).start
  | j+1 => (machine A A).encodeMask (layerMask A A (savedLayerOne (j+1)))

private theorem child_decoded (A : DFA BaseSize) (j : Nat) :
    (machine A A).decodeMask (child A j) = layerMask A A (savedLayerOne j) := by
  cases j with
  | zero => exact initial_mask A A
  | succ j => exact (machine A A).decode_encodeMask _

#check child_decoded

private theorem child_0_16 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 0) 16 = child A 1 := by
  change (observer A A).step (child A 0) 16 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 1))
  exact observer_step_of_layer A A (child A 0) _ _ 16
    (child_decoded A 0) (one_0_16 A h)

private theorem child_1_16 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 1) 16 = child A 2 := by
  change (observer A A).step (child A 1) 16 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 2))
  exact observer_step_of_layer A A (child A 1) _ _ 16
    (child_decoded A 1) (one_1_16 A h)

private theorem child_2_4 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 2) 4 = child A 3 := by
  change (observer A A).step (child A 2) 4 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 3))
  exact observer_step_of_layer A A (child A 2) _ _ 4
    (child_decoded A 2) (one_2_4 A h)

private theorem child_3_13 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 3) 13 = child A 4 := by
  change (observer A A).step (child A 3) 13 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 4))
  exact observer_step_of_layer A A (child A 3) _ _ 13
    (child_decoded A 3) (one_3_13 A h)

private theorem child_4_6 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 4) 6 = child A 5 := by
  change (observer A A).step (child A 4) 6 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 5))
  exact observer_step_of_layer A A (child A 4) _ _ 6
    (child_decoded A 4) (one_4_6 A h)

private theorem child_5_9 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 5) 9 = child A 6 := by
  change (observer A A).step (child A 5) 9 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 6))
  exact observer_step_of_layer A A (child A 5) _ _ 9
    (child_decoded A 5) (one_5_9 A h)

private theorem child_6_2 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 6) 2 = child A 7 := by
  change (observer A A).step (child A 6) 2 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 7))
  exact observer_step_of_layer A A (child A 6) _ _ 2
    (child_decoded A 6) (one_6_2 A h)

private theorem child_7_7 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 7) 7 = child A 8 := by
  change (observer A A).step (child A 7) 7 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 8))
  exact observer_step_of_layer A A (child A 7) _ _ 7
    (child_decoded A 7) (one_7_7 A h)

#check child_7_7

private theorem child_0_8 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 0) 8 = child A 9 := by
  change (observer A A).step (child A 0) 8 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 9))
  exact observer_step_of_layer A A (child A 0) _ _ 8
    (child_decoded A 0) (one_0_8 A h)

private theorem child_9_8 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 9) 8 = child A 10 := by
  change (observer A A).step (child A 9) 8 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 10))
  exact observer_step_of_layer A A (child A 9) _ _ 8
    (child_decoded A 9) (one_9_8 A h)

private theorem child_10_2 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 10) 2 = child A 11 := by
  change (observer A A).step (child A 10) 2 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 11))
  exact observer_step_of_layer A A (child A 10) _ _ 2
    (child_decoded A 10) (one_10_2 A h)

private theorem child_11_6 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 11) 6 = child A 12 := by
  change (observer A A).step (child A 11) 6 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 12))
  exact observer_step_of_layer A A (child A 11) _ _ 6
    (child_decoded A 11) (one_11_6 A h)

private theorem child_12_13 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 12) 13 = child A 13 := by
  change (observer A A).step (child A 12) 13 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 13))
  exact observer_step_of_layer A A (child A 12) _ _ 13
    (child_decoded A 12) (one_12_13 A h)

private theorem child_13_4 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 13) 4 = child A 14 := by
  change (observer A A).step (child A 13) 4 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 14))
  exact observer_step_of_layer A A (child A 13) _ _ 4
    (child_decoded A 13) (one_13_4 A h)

private theorem child_13_9 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 13) 9 = child A 15 := by
  change (observer A A).step (child A 13) 9 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 15))
  exact observer_step_of_layer A A (child A 13) _ _ 9
    (child_decoded A 13) (one_13_9 A h)

private theorem child_14_1 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 14) 1 = child A 16 := by
  change (observer A A).step (child A 14) 1 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 16))
  exact observer_step_of_layer A A (child A 14) _ _ 1
    (child_decoded A 14) (one_14_1 A h)

private theorem child_15_0 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 15) 0 = child A 17 := by
  change (observer A A).step (child A 15) 0 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 17))
  exact observer_step_of_layer A A (child A 15) _ _ 0
    (child_decoded A 15) (one_15_0 A h)

#check child_15_0

private theorem child_16_3 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 16) 3 = child A 18 := by
  change (observer A A).step (child A 16) 3 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 18))
  exact observer_step_of_layer A A (child A 16) _ _ 3
    (child_decoded A 16) (one_16_3 A h)

private theorem child_17_13 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 17) 13 = child A 19 := by
  change (observer A A).step (child A 17) 13 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 19))
  exact observer_step_of_layer A A (child A 17) _ _ 13
    (child_decoded A 17) (one_17_13 A h)

private theorem child_0_10 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 0) 10 = child A 20 := by
  change (observer A A).step (child A 0) 10 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 20))
  exact observer_step_of_layer A A (child A 0) _ _ 10
    (child_decoded A 0) (one_0_10 A h)

private theorem child_20_3 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 20) 3 = child A 21 := by
  change (observer A A).step (child A 20) 3 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 21))
  exact observer_step_of_layer A A (child A 20) _ _ 3
    (child_decoded A 20) (one_20_3 A h)

private theorem child_21_13 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 21) 13 = child A 22 := by
  change (observer A A).step (child A 21) 13 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 22))
  exact observer_step_of_layer A A (child A 21) _ _ 13
    (child_decoded A 21) (one_21_13 A h)

private theorem child_22_4 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 22) 4 = child A 23 := by
  change (observer A A).step (child A 22) 4 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 23))
  exact observer_step_of_layer A A (child A 22) _ _ 4
    (child_decoded A 22) (one_22_4 A h)

private theorem child_23_17 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 23) 17 = child A 24 := by
  change (observer A A).step (child A 23) 17 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 24))
  exact observer_step_of_layer A A (child A 23) _ _ 17
    (child_decoded A 23) (one_23_17 A h)

private theorem child_24_9 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 24) 9 = child A 25 := by
  change (observer A A).step (child A 24) 9 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 25))
  exact observer_step_of_layer A A (child A 24) _ _ 9
    (child_decoded A 24) (one_24_9 A h)

private theorem child_25_10 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 25) 10 = child A 26 := by
  change (observer A A).step (child A 25) 10 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 26))
  exact observer_step_of_layer A A (child A 25) _ _ 10
    (child_decoded A 25) (one_25_10 A h)

private theorem child_26_7 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 26) 7 = child A 8 := by
  change (observer A A).step (child A 26) 7 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 8))
  exact observer_step_of_layer A A (child A 26) _ _ 7
    (child_decoded A 26) (one_26_7 A h)

private theorem child_0_5 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 0) 5 = child A 27 := by
  change (observer A A).step (child A 0) 5 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 27))
  exact observer_step_of_layer A A (child A 0) _ _ 5
    (child_decoded A 0) (one_0_5 A h)

private theorem child_0_9 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 0) 9 = child A 28 := by
  change (observer A A).step (child A 0) 9 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 28))
  exact observer_step_of_layer A A (child A 0) _ _ 9
    (child_decoded A 0) (one_0_9 A h)

private theorem child_27_1 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 27) 1 = child A 29 := by
  change (observer A A).step (child A 27) 1 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 29))
  exact observer_step_of_layer A A (child A 27) _ _ 1
    (child_decoded A 27) (one_27_1 A h)

private theorem child_28_13 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 28) 13 = child A 30 := by
  change (observer A A).step (child A 28) 13 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 30))
  exact observer_step_of_layer A A (child A 28) _ _ 13
    (child_decoded A 28) (one_28_13 A h)

private theorem child_29_16 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 29) 16 = child A 31 := by
  change (observer A A).step (child A 29) 16 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 31))
  exact observer_step_of_layer A A (child A 29) _ _ 16
    (child_decoded A 29) (one_29_16 A h)

private theorem child_30_18 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 30) 18 = child A 32 := by
  change (observer A A).step (child A 30) 18 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 32))
  exact observer_step_of_layer A A (child A 30) _ _ 18
    (child_decoded A 30) (one_30_18 A h)

#check child_30_18

private theorem child_31_11 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 31) 11 = child A 33 := by
  change (observer A A).step (child A 31) 11 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 33))
  exact observer_step_of_layer A A (child A 31) _ _ 11
    (child_decoded A 31) (one_31_11 A h)

private theorem child_33_18 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 33) 18 = child A 34 := by
  change (observer A A).step (child A 33) 18 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 34))
  exact observer_step_of_layer A A (child A 33) _ _ 18
    (child_decoded A 33) (one_33_18 A h)

private theorem child_34_4 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 34) 4 = child A 35 := by
  change (observer A A).step (child A 34) 4 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 35))
  exact observer_step_of_layer A A (child A 34) _ _ 4
    (child_decoded A 34) (one_34_4 A h)

private theorem child_34_9 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 34) 9 = child A 36 := by
  change (observer A A).step (child A 34) 9 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 36))
  exact observer_step_of_layer A A (child A 34) _ _ 9
    (child_decoded A 34) (one_34_9 A h)

private theorem child_35_5 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 35) 5 = child A 37 := by
  change (observer A A).step (child A 35) 5 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 37))
  exact observer_step_of_layer A A (child A 35) _ _ 5
    (child_decoded A 35) (one_35_5 A h)

private theorem child_36_4 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 36) 4 = child A 38 := by
  change (observer A A).step (child A 36) 4 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 38))
  exact observer_step_of_layer A A (child A 36) _ _ 4
    (child_decoded A 36) (one_36_4 A h)

private theorem child_37_3 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 37) 3 = child A 18 := by
  change (observer A A).step (child A 37) 3 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 18))
  exact observer_step_of_layer A A (child A 37) _ _ 3
    (child_decoded A 37) (one_37_3 A h)

private theorem child_38_13 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 38) 13 = child A 19 := by
  change (observer A A).step (child A 38) 13 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 19))
  exact observer_step_of_layer A A (child A 38) _ _ 13
    (child_decoded A 38) (one_38_13 A h)

#check child_38_13

noncomputable def savedLayerTwo (A : DFA BaseSize) : Nat →
    List (Node BaseSize (machine A A).maskStates.length)
  | 0 => [.echo (idx 0), .live (child A 0) physical0, .live (child A 0) physical1]
  | 1 => [.echo (idx 68718326), .live (child A 9) physical2]
  | 2 => [.echo (idx 133003895), .live (child A 10) physical2]
  | 3 => [.echo (idx 133003742), .live (child A 11) physical2]
  | 4 => [.echo (idx 133003592), .live (child A 12) physical3]
  | 5 => [.echo (idx 133010321), .live (child A 13) physical23]
  | 6 => [.echo (idx 133025744), .live (child A 14) physical2, .live (child A 15) physical23]
  | 7 => [.echo (idx 133055807), .live (child A 16) physical2, .live (child A 17) physical3]
  | 8 => [.echo (idx 133018334), .live (child A 18) physical3, .live (child A 19) physical24]
  | 9 => [.echo (idx 43003289), .live (child A 27) physical2, .live (child A 28) physical4]
  | 10 => [.echo (idx 295873328), .live (child A 29) physical3, .live (child A 30) physical11, .live (child A 30) physical12]
  | 11 => [.echo (idx 325898690), .live (child A 32) physical21, .live (child A 32) physical22, .live (child A 31) physical24, .done (child A 30) (some ⟨9, by decide⟩)]
  | 12 => [.echo (idx 300153368), .live (child A 33) physical24]
  | 13 => [.echo (idx 133010330), .live (child A 34) physical23]
  | 14 => [.echo (idx 133025801), .live (child A 35) physical2, .live (child A 36) physical23]
  | 15 => [.echo (idx 133055807), .live (child A 37) physical2, .live (child A 38) physical3]
  | _ => []

private theorem savedLayerTwo_initial (A : DFA BaseSize) :
    InitialLayer A (observer A A) (savedLayerTwo A 0) :=
  initialLayer_exact A (observer A A)

#check savedLayerTwo_initial

private theorem two_0_16 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 0) 16
      (savedLayerTwo A 1) := by
  exact symbolic_two_0_16 A (observer A A) (child A) h
    (child_0_8 A h)

private theorem two_1_16 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 1) 16
      (savedLayerTwo A 2) := by
  exact symbolic_two_1_16 A (observer A A) (child A) h
    (child_9_8 A h)

private theorem two_2_4 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 2) 4
      (savedLayerTwo A 3) := by
  exact symbolic_two_2_4 A (observer A A) (child A) h
    (child_10_2 A h)

private theorem two_3_13 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 3) 13
      (savedLayerTwo A 4) := by
  exact symbolic_two_3_13 A (observer A A) (child A) h
    (child_11_6 A h)

#check two_3_13

private theorem two_4_6 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 4) 6
      (savedLayerTwo A 5) := by
  exact symbolic_two_4_6 A (observer A A) (child A) h
    (child_12_13 A h)

private theorem two_5_9 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 5) 9
      (savedLayerTwo A 6) := by
  exact symbolic_two_5_9 A (observer A A) (child A) h
    (child_13_4 A h)
    (child_13_9 A h)

private theorem two_6_2 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 6) 2
      (savedLayerTwo A 7) := by
  exact symbolic_two_6_2 A (observer A A) (child A) h
    (child_14_1 A h)
    (child_15_0 A h)

private theorem two_7_7 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 7) 7
      (savedLayerTwo A 8) := by
  exact symbolic_two_7_7 A (observer A A) (child A) h
    (child_16_3 A h)
    (child_17_13 A h)

#check two_7_7

private theorem two_0_10 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 0) 10
      (savedLayerTwo A 9) := by
  exact symbolic_two_0_10 A (observer A A) (child A) h
    (child_0_5 A h)
    (child_0_9 A h)

private theorem two_9_3 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 9) 3
      (savedLayerTwo A 10) := by
  exact symbolic_two_9_3 A (observer A A) (child A) h
    (child_27_1 A h)
    (child_28_13 A h)

private theorem two_10_13 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 10) 13
      (savedLayerTwo A 11) := by
  exact symbolic_two_10_13 A (observer A A) (child A) h
    (child_29_16 A h)
    (child_30_18 A h)

private theorem two_11_4 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 11) 4
      (savedLayerTwo A 12) := by
  exact symbolic_two_11_4 A (observer A A) (child A) h
    (child_31_11 A h)

#check two_11_4

private theorem two_12_17 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 12) 17
      (savedLayerTwo A 13) := by
  exact symbolic_two_12_17 A (observer A A) (child A) h
    (child_33_18 A h)

private theorem two_13_9 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 13) 9
      (savedLayerTwo A 14) := by
  exact symbolic_two_13_9 A (observer A A) (child A) h
    (child_34_4 A h)
    (child_34_9 A h)

private theorem two_14_10 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 14) 10
      (savedLayerTwo A 15) := by
  exact symbolic_two_14_10 A (observer A A) (child A) h
    (child_35_5 A h)
    (child_36_4 A h)

private theorem two_15_7 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 15) 7
      (savedLayerTwo A 8) := by
  exact symbolic_two_15_7 A (observer A A) (child A) h
    (child_37_3 A h)
    (child_38_13 A h)

#check two_15_7

private theorem certificate_switchInput (A : DFA BaseSize) (h : BaseFacts A) :
    PrefixCertificate A (observer A A) switchInput.pairs
      (savedLayerTwo A 8) := by
  exact ⟨savedLayerTwo A 0, savedLayerTwo_initial A, (LayerRun.cons (two_0_16 A h) (LayerRun.cons (two_1_16 A h) (LayerRun.cons (two_2_4 A h) (LayerRun.cons (two_3_13 A h) (LayerRun.cons (two_4_6 A h) (LayerRun.cons (two_5_9 A h) (LayerRun.cons (two_6_2 A h) (LayerRun.cons (two_7_7 A h) (LayerRun.nil (savedLayerTwo A 8))))))))))⟩

private theorem certificate_switchAlias (A : DFA BaseSize) (h : BaseFacts A) :
    PrefixCertificate A (observer A A) switchAlias.pairs
      (savedLayerTwo A 8) := by
  exact ⟨savedLayerTwo A 0, savedLayerTwo_initial A, (LayerRun.cons (two_0_10 A h) (LayerRun.cons (two_9_3 A h) (LayerRun.cons (two_10_13 A h) (LayerRun.cons (two_11_4 A h) (LayerRun.cons (two_12_17 A h) (LayerRun.cons (two_13_9 A h) (LayerRun.cons (two_14_10 A h) (LayerRun.cons (two_15_7 A h) (LayerRun.nil (savedLayerTwo A 8))))))))))⟩

/-- Both complete paths end in one and the same outer layer. -/
theorem alias_prefix_certificates :
    PrefixCertificate FixedDepthTwoBase.observer
      (observer FixedDepthTwoBase.observer FixedDepthTwoBase.observer)
      switchInput.pairs (savedLayerTwo FixedDepthTwoBase.observer 8) ∧
    PrefixCertificate FixedDepthTwoBase.observer
      (observer FixedDepthTwoBase.observer FixedDepthTwoBase.observer)
      switchAlias.pairs (savedLayerTwo FixedDepthTwoBase.observer 8) :=
  ⟨certificate_switchInput _ concrete_base_facts,
    certificate_switchAlias _ concrete_base_facts⟩

#check alias_prefix_certificates

/-- Exact equality of the public raw keyed signature, including count and carry. -/
theorem full_raw_collision :
    FixedDepthTwoImageProjection.fullRawSignature switchInput =
      FixedDepthTwoImageProjection.fullRawSignature switchAlias := by
  have hp := prefix_eq_of_certificates FixedDepthTwoBase.observer
    (observer FixedDepthTwoBase.observer FixedDepthTwoBase.observer)
    switchInput switchAlias (savedLayerTwo FixedDepthTwoBase.observer 8)
    alias_prefix_certificates.1 alias_prefix_certificates.2 (by decide)
  have hr :
      (fun s => reached FixedDepthTwoBase.observer
        (observer FixedDepthTwoBase.observer FixedDepthTwoBase.observer) switchInput s) =
      (fun s => reached FixedDepthTwoBase.observer
        (observer FixedDepthTwoBase.observer FixedDepthTwoBase.observer) switchAlias s) :=
    by
      funext s
      apply propext
      constructor
      · intro hs
        exact (reached_iff_path FixedDepthTwoBase.observer
          (observer FixedDepthTwoBase.observer FixedDepthTwoBase.observer)
          switchAlias s).mpr
          (Eq.mp (congrFun (congrArg Prod.fst hp) s)
            ((reached_iff_path FixedDepthTwoBase.observer
              (observer FixedDepthTwoBase.observer FixedDepthTwoBase.observer)
              switchInput s).mp hs))
      · intro hs
        exact (reached_iff_path FixedDepthTwoBase.observer
          (observer FixedDepthTwoBase.observer FixedDepthTwoBase.observer)
          switchInput s).mpr
          (Eq.mpr (congrFun (congrArg Prod.fst hp) s)
            ((reached_iff_path FixedDepthTwoBase.observer
              (observer FixedDepthTwoBase.observer FixedDepthTwoBase.observer)
              switchAlias s).mp hs))
  unfold FixedDepthTwoImageProjection.fullRawSignature
  apply Prod.ext (by decide)
  apply Prod.ext (by decide)
  apply Prod.ext
  · funext k
    apply propext
    constructor
    · rintro ⟨s, hs, hk⟩
      exact ⟨s, Eq.mp (congrFun hr s) hs, hk⟩
    · rintro ⟨s, hs, hk⟩
      exact ⟨s, Eq.mpr (congrFun hr s) hs, hk⟩
  · rfl

#check full_raw_collision

/-- No original closed/safe seed invariant factors through this exact full signature. -/
theorem no_safe_full_raw_signature_factor
    (P : Word → Prop) (hSeed : P seed)
    (hClosed : OriginalClosed P) (hSafe : OriginalSafe P)
    (hFactor : FactorsThrough P FixedDepthTwoImageProjection.fullRawSignature) :
    False := by
  exact one_switch_impossible P hSeed hClosed hSafe
    ((hFactor switchInput switchAlias full_raw_collision).mp)

#print axioms concrete_base_facts
#print axioms alias_prefix_certificates
#print axioms full_raw_collision
#print axioms no_safe_full_raw_signature_factor

end P196.OriginalCountObserver.FullDepthTwoCarryCollision
