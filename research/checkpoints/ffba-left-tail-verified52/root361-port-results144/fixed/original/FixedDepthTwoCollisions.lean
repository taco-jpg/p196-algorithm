import P196.OriginalCountObserver.WeightedPrefixComputation
import P196.OriginalCountObserver.FixedDepthTwoBase
import P196.OriginalCountObserver.DepthTwoCountNineObstruction

/-!
Exact finite prefix certificates for the two saved count-nine substitutions.
Only the displayed prefixes are certified. The 29 and 26 saved layers are
not asserted to be a globally closed automaton. Child subset indices remain
symbolic encodeMask terms; no allMasks evaluation is required.
-/
namespace P196.OriginalCountObserver.FixedDepthTwoCollisions

open Agent107.FoldedTransducer Agent107.FoldedDFA
open P196.OriginalForwardImage
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.CorrelatedPredecessorEquality
open P196.OriginalCountObserver.WeightedPrefixComputation
open P196.OriginalCountObserver.DepthTwoCountNineObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

abbrev BaseSize : Nat := 523*30*481*9*11*3

private def idx (n : Nat) : Fin BaseSize :=
  ⟨n % BaseSize, Nat.mod_lt _ (by decide)⟩

private def baseEdges : List (Nat × Nat × Nat) := [
  (0, 3, 17572708),
  (0, 16, 68718326),
  (17572708, 17, 133010635),
  (68718326, 7, 133003604),
  (68718326, 16, 133003895),
  (133003895, 0, 133003895),
  (133003895, 9, 133003625),
  (133010635, 3, 133010428),
  (133003604, 0, 133010456),
  (133010428, 1, 133003930),
  (133003895, 2, 133003967),
  (133010456, 2, 133003676),
  (133003895, 11, 133003664),
  (133010456, 11, 133003967),
  (133003625, 11, 133010798),
  (133003930, 1, 133003663),
  (133003664, 1, 133010828),
  (133003967, 1, 133003727),
  (133010798, 1, 133010558),
  (133003664, 10, 133010558),
  (133003967, 10, 133004018),
  (133010798, 10, 133010849),
  (133003676, 1, 133010849),
  (133003676, 10, 133010546),
  (133003663, 9, 133018540),
  (133003663, 14, 133010371),
  (133004018, 8, 133003961),
  (133010546, 8, 133003670),
  (133010558, 8, 133003691),
  (133010849, 8, 133010792),
  (133004018, 17, 133003691),
  (133010546, 17, 133003961),
  (133010558, 17, 133003982),
  (133010849, 17, 133010522),
  (133003727, 8, 133010522),
  (133010828, 8, 133010813),
  (133003727, 17, 133010813),
  (133010828, 17, 133010510),
  (133003663, 17, 133010776),
  (133018540, 16, 133030051),
  (133003691, 5, 133010681),
  (133003961, 5, 133003547),
  (133003982, 5, 133003559),
  (133010510, 5, 133003829),
  (133010522, 5, 133003850),
  (133010813, 5, 133010390),
  (133003691, 14, 133010378),
  (133003961, 14, 133003838),
  (133003982, 14, 133003850),
  (133010510, 14, 133003559),
  (133010522, 14, 133003547),
  (133010813, 14, 133010681),
  (133010371, 16, 133003471),
  (133003670, 5, 133010669),
  (133010792, 5, 133010378),
  (133003670, 14, 133010366),
  (133010792, 14, 133010669),
  (133010776, 6, 133010659),
  (17572708, 16, 133010302),
  (68718326, 5, 133003532),
  (68718326, 14, 133003856),
  (133003856, 0, 133003835),
  (133003856, 9, 133003532),
  (133010302, 2, 133003531),
  (133003532, 0, 133010363),
  (133003531, 2, 133010434),
  (133003835, 4, 133003967),
  (133010363, 4, 133003676),
  (133003835, 13, 133003664),
  (133010363, 13, 133003967),
  (133003532, 13, 133010798),
  (133010434, 2, 133003663),
  (0, 4, 17287327),
  (0, 17, 73003775),
  (17287327, 4, 17293684),
  (73003775, 0, 407295983),
  (73003775, 9, 415875416),
  (17293684, 5, 98723542),
  (407295983, 9, 1230167744),
  (98723542, 6, 98725807),
  (98725807, 2, 98722309),
  (98722309, 5, 98726938),
  (98726938, 10, 133014439),
  (133014439, 7, 133011685),
  (0, 2, 13000951),
  (0, 14, 60146834),
  (0, 18, 77289521),
  (13000951, 9, 137295466),
  (13000951, 14, 115861123),
  (60146834, 4, 300146423),
  (60146834, 13, 325860413),
  (137295466, 11, 115869646),
  (115861123, 10, 115861180),
  (115869646, 4, 493011058),
  (115869646, 9, 115869946),
  (115861180, 14, 488717806),
  (493011058, 0, 463011088),
  (463011088, 2, 463011457),
  (463011457, 8, 133014439),
  (0, 7, 30145456),
  (0, 15, 64432283),
  (30145456, 14, 193013293),
  (64432283, 8, 133010441),
  (193013293, 7, 133007623),
  (133010441, 15, 133003796),
  (133007623, 2, 133008289),
  (133003796, 4, 133003940),
  (133008289, 3, 133008088),
  (133003940, 7, 133003574),
  (133008088, 9, 133025038),
  (133008088, 14, 133010335),
  (133003574, 9, 133018433),
  (133025038, 13, 133031992),
  (133010335, 13, 133003927),
  (133018433, 7, 133029935),
  (30145456, 12, 133012687),
  (64432283, 4, 133010297),
  (133012687, 5, 133007788),
  (133010297, 11, 133003829),
  (133007788, 4, 133008823),
  (133003829, 8, 133003820),
  (133008823, 5, 133008088),
  (133003820, 11, 133003574),
  (0, 8, 34431499),
  (34431499, 8, 98722141),
  (68718326, 17, 133003634),
  (98722141, 10, 133003429),
  (133003634, 1, 133010792),
  (133003429, 12, 133003801),
  (133003801, 4, 133003933),
  (133010378, 10, 133003580),
  (133003933, 11, 133003723),
  (133003580, 2, 133010486),
  (133003723, 0, 133010533),
  (133010486, 2, 133003712),
  (133010533, 15, 133003900),
  (133003712, 11, 133010612),
  (0, 5, 21573370),
  (0, 9, 38717244),
  (0, 10, 43003289),
  (21573370, 9, 171585691),
  (43003289, 18, 338717867),
  (171585691, 2, 98744443),
  (338717867, 4, 1135860056),
  (98744443, 9, 98740258),
  (1135860056, 18, 338717975),
  (98740258, 0, 98718280),
  (338717975, 0, 1165860005),
  (98718280, 4, 98718127),
  (1165860005, 9, 1118716925),
  (98718127, 16, 133003732),
  (1118716925, 13, 1915865933),
  (133003732, 14, 133003900),
  (1915865933, 10, 133010612)]

def BaseFacts (A : DFA BaseSize) : Prop :=
  ∀ r ∈ baseEdges, A.step (idx r.1) r.2.1 = idx r.2.2

theorem concrete_base_facts : BaseFacts FixedDepthTwoBase.observer := by
  intro r hr
  simp only [baseEdges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem base_0 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 3 = idx 17572708 :=
  h (0, 3, 17572708) (by decide)

private theorem base_1 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 16 = idx 68718326 :=
  h (0, 16, 68718326) (by decide)

private theorem base_2 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 17572708) 17 = idx 133010635 :=
  h (17572708, 17, 133010635) (by decide)

private theorem base_3 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 68718326) 7 = idx 133003604 :=
  h (68718326, 7, 133003604) (by decide)

private theorem base_4 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 68718326) 16 = idx 133003895 :=
  h (68718326, 16, 133003895) (by decide)

private theorem base_5 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003895) 0 = idx 133003895 :=
  h (133003895, 0, 133003895) (by decide)

private theorem base_6 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003895) 9 = idx 133003625 :=
  h (133003895, 9, 133003625) (by decide)

private theorem base_7 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010635) 3 = idx 133010428 :=
  h (133010635, 3, 133010428) (by decide)

private theorem base_8 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003604) 0 = idx 133010456 :=
  h (133003604, 0, 133010456) (by decide)

private theorem base_9 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010428) 1 = idx 133003930 :=
  h (133010428, 1, 133003930) (by decide)

private theorem base_10 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003895) 2 = idx 133003967 :=
  h (133003895, 2, 133003967) (by decide)

private theorem base_11 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010456) 2 = idx 133003676 :=
  h (133010456, 2, 133003676) (by decide)

private theorem base_12 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003895) 11 = idx 133003664 :=
  h (133003895, 11, 133003664) (by decide)

private theorem base_13 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010456) 11 = idx 133003967 :=
  h (133010456, 11, 133003967) (by decide)

private theorem base_14 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003625) 11 = idx 133010798 :=
  h (133003625, 11, 133010798) (by decide)

private theorem base_15 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003930) 1 = idx 133003663 :=
  h (133003930, 1, 133003663) (by decide)

private theorem base_16 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003664) 1 = idx 133010828 :=
  h (133003664, 1, 133010828) (by decide)

private theorem base_17 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003967) 1 = idx 133003727 :=
  h (133003967, 1, 133003727) (by decide)

private theorem base_18 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010798) 1 = idx 133010558 :=
  h (133010798, 1, 133010558) (by decide)

private theorem base_19 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003664) 10 = idx 133010558 :=
  h (133003664, 10, 133010558) (by decide)

private theorem base_20 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003967) 10 = idx 133004018 :=
  h (133003967, 10, 133004018) (by decide)

private theorem base_21 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010798) 10 = idx 133010849 :=
  h (133010798, 10, 133010849) (by decide)

private theorem base_22 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003676) 1 = idx 133010849 :=
  h (133003676, 1, 133010849) (by decide)

private theorem base_23 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003676) 10 = idx 133010546 :=
  h (133003676, 10, 133010546) (by decide)

private theorem base_24 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003663) 9 = idx 133018540 :=
  h (133003663, 9, 133018540) (by decide)

private theorem base_25 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003663) 14 = idx 133010371 :=
  h (133003663, 14, 133010371) (by decide)

private theorem base_26 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133004018) 8 = idx 133003961 :=
  h (133004018, 8, 133003961) (by decide)

private theorem base_27 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010546) 8 = idx 133003670 :=
  h (133010546, 8, 133003670) (by decide)

private theorem base_28 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010558) 8 = idx 133003691 :=
  h (133010558, 8, 133003691) (by decide)

private theorem base_29 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010849) 8 = idx 133010792 :=
  h (133010849, 8, 133010792) (by decide)

private theorem base_30 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133004018) 17 = idx 133003691 :=
  h (133004018, 17, 133003691) (by decide)

private theorem base_31 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010546) 17 = idx 133003961 :=
  h (133010546, 17, 133003961) (by decide)

private theorem base_32 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010558) 17 = idx 133003982 :=
  h (133010558, 17, 133003982) (by decide)

private theorem base_33 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010849) 17 = idx 133010522 :=
  h (133010849, 17, 133010522) (by decide)

private theorem base_34 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003727) 8 = idx 133010522 :=
  h (133003727, 8, 133010522) (by decide)

private theorem base_35 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010828) 8 = idx 133010813 :=
  h (133010828, 8, 133010813) (by decide)

private theorem base_36 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003727) 17 = idx 133010813 :=
  h (133003727, 17, 133010813) (by decide)

private theorem base_37 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010828) 17 = idx 133010510 :=
  h (133010828, 17, 133010510) (by decide)

private theorem base_38 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003663) 17 = idx 133010776 :=
  h (133003663, 17, 133010776) (by decide)

private theorem base_39 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133018540) 16 = idx 133030051 :=
  h (133018540, 16, 133030051) (by decide)

private theorem base_40 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003691) 5 = idx 133010681 :=
  h (133003691, 5, 133010681) (by decide)

private theorem base_41 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003961) 5 = idx 133003547 :=
  h (133003961, 5, 133003547) (by decide)

private theorem base_42 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003982) 5 = idx 133003559 :=
  h (133003982, 5, 133003559) (by decide)

private theorem base_43 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010510) 5 = idx 133003829 :=
  h (133010510, 5, 133003829) (by decide)

private theorem base_44 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010522) 5 = idx 133003850 :=
  h (133010522, 5, 133003850) (by decide)

private theorem base_45 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010813) 5 = idx 133010390 :=
  h (133010813, 5, 133010390) (by decide)

private theorem base_46 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003691) 14 = idx 133010378 :=
  h (133003691, 14, 133010378) (by decide)

private theorem base_47 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003961) 14 = idx 133003838 :=
  h (133003961, 14, 133003838) (by decide)

private theorem base_48 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003982) 14 = idx 133003850 :=
  h (133003982, 14, 133003850) (by decide)

private theorem base_49 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010510) 14 = idx 133003559 :=
  h (133010510, 14, 133003559) (by decide)

private theorem base_50 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010522) 14 = idx 133003547 :=
  h (133010522, 14, 133003547) (by decide)

private theorem base_51 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010813) 14 = idx 133010681 :=
  h (133010813, 14, 133010681) (by decide)

private theorem base_52 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010371) 16 = idx 133003471 :=
  h (133010371, 16, 133003471) (by decide)

private theorem base_53 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003670) 5 = idx 133010669 :=
  h (133003670, 5, 133010669) (by decide)

private theorem base_54 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010792) 5 = idx 133010378 :=
  h (133010792, 5, 133010378) (by decide)

private theorem base_55 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003670) 14 = idx 133010366 :=
  h (133003670, 14, 133010366) (by decide)

private theorem base_56 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010792) 14 = idx 133010669 :=
  h (133010792, 14, 133010669) (by decide)

private theorem base_57 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010776) 6 = idx 133010659 :=
  h (133010776, 6, 133010659) (by decide)

private theorem base_58 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 17572708) 16 = idx 133010302 :=
  h (17572708, 16, 133010302) (by decide)

private theorem base_59 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 68718326) 5 = idx 133003532 :=
  h (68718326, 5, 133003532) (by decide)

private theorem base_60 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 68718326) 14 = idx 133003856 :=
  h (68718326, 14, 133003856) (by decide)

private theorem base_61 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003856) 0 = idx 133003835 :=
  h (133003856, 0, 133003835) (by decide)

private theorem base_62 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003856) 9 = idx 133003532 :=
  h (133003856, 9, 133003532) (by decide)

private theorem base_63 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010302) 2 = idx 133003531 :=
  h (133010302, 2, 133003531) (by decide)

private theorem base_64 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003532) 0 = idx 133010363 :=
  h (133003532, 0, 133010363) (by decide)

private theorem base_65 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003531) 2 = idx 133010434 :=
  h (133003531, 2, 133010434) (by decide)

private theorem base_66 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003835) 4 = idx 133003967 :=
  h (133003835, 4, 133003967) (by decide)

private theorem base_67 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010363) 4 = idx 133003676 :=
  h (133010363, 4, 133003676) (by decide)

private theorem base_68 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003835) 13 = idx 133003664 :=
  h (133003835, 13, 133003664) (by decide)

private theorem base_69 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010363) 13 = idx 133003967 :=
  h (133010363, 13, 133003967) (by decide)

private theorem base_70 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003532) 13 = idx 133010798 :=
  h (133003532, 13, 133010798) (by decide)

private theorem base_71 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010434) 2 = idx 133003663 :=
  h (133010434, 2, 133003663) (by decide)

private theorem base_72 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 4 = idx 17287327 :=
  h (0, 4, 17287327) (by decide)

private theorem base_73 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 17 = idx 73003775 :=
  h (0, 17, 73003775) (by decide)

private theorem base_74 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 17287327) 4 = idx 17293684 :=
  h (17287327, 4, 17293684) (by decide)

private theorem base_75 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 73003775) 0 = idx 407295983 :=
  h (73003775, 0, 407295983) (by decide)

private theorem base_76 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 73003775) 9 = idx 415875416 :=
  h (73003775, 9, 415875416) (by decide)

private theorem base_77 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 17293684) 5 = idx 98723542 :=
  h (17293684, 5, 98723542) (by decide)

private theorem base_78 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 407295983) 9 = idx 1230167744 :=
  h (407295983, 9, 1230167744) (by decide)

private theorem base_79 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98723542) 6 = idx 98725807 :=
  h (98723542, 6, 98725807) (by decide)

private theorem base_80 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98725807) 2 = idx 98722309 :=
  h (98725807, 2, 98722309) (by decide)

private theorem base_81 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98722309) 5 = idx 98726938 :=
  h (98722309, 5, 98726938) (by decide)

private theorem base_82 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98726938) 10 = idx 133014439 :=
  h (98726938, 10, 133014439) (by decide)

private theorem base_83 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133014439) 7 = idx 133011685 :=
  h (133014439, 7, 133011685) (by decide)

private theorem base_84 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 2 = idx 13000951 :=
  h (0, 2, 13000951) (by decide)

private theorem base_85 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 14 = idx 60146834 :=
  h (0, 14, 60146834) (by decide)

private theorem base_86 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 18 = idx 77289521 :=
  h (0, 18, 77289521) (by decide)

private theorem base_87 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 13000951) 9 = idx 137295466 :=
  h (13000951, 9, 137295466) (by decide)

private theorem base_88 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 13000951) 14 = idx 115861123 :=
  h (13000951, 14, 115861123) (by decide)

private theorem base_89 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 60146834) 4 = idx 300146423 :=
  h (60146834, 4, 300146423) (by decide)

private theorem base_90 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 60146834) 13 = idx 325860413 :=
  h (60146834, 13, 325860413) (by decide)

private theorem base_91 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 137295466) 11 = idx 115869646 :=
  h (137295466, 11, 115869646) (by decide)

private theorem base_92 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 115861123) 10 = idx 115861180 :=
  h (115861123, 10, 115861180) (by decide)

private theorem base_93 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 115869646) 4 = idx 493011058 :=
  h (115869646, 4, 493011058) (by decide)

private theorem base_94 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 115869646) 9 = idx 115869946 :=
  h (115869646, 9, 115869946) (by decide)

private theorem base_95 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 115861180) 14 = idx 488717806 :=
  h (115861180, 14, 488717806) (by decide)

private theorem base_96 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 493011058) 0 = idx 463011088 :=
  h (493011058, 0, 463011088) (by decide)

private theorem base_97 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 463011088) 2 = idx 463011457 :=
  h (463011088, 2, 463011457) (by decide)

private theorem base_98 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 463011457) 8 = idx 133014439 :=
  h (463011457, 8, 133014439) (by decide)

private theorem base_99 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 7 = idx 30145456 :=
  h (0, 7, 30145456) (by decide)

private theorem base_100 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 15 = idx 64432283 :=
  h (0, 15, 64432283) (by decide)

private theorem base_101 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 30145456) 14 = idx 193013293 :=
  h (30145456, 14, 193013293) (by decide)

private theorem base_102 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 64432283) 8 = idx 133010441 :=
  h (64432283, 8, 133010441) (by decide)

private theorem base_103 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 193013293) 7 = idx 133007623 :=
  h (193013293, 7, 133007623) (by decide)

private theorem base_104 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010441) 15 = idx 133003796 :=
  h (133010441, 15, 133003796) (by decide)

private theorem base_105 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133007623) 2 = idx 133008289 :=
  h (133007623, 2, 133008289) (by decide)

private theorem base_106 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003796) 4 = idx 133003940 :=
  h (133003796, 4, 133003940) (by decide)

private theorem base_107 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133008289) 3 = idx 133008088 :=
  h (133008289, 3, 133008088) (by decide)

private theorem base_108 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003940) 7 = idx 133003574 :=
  h (133003940, 7, 133003574) (by decide)

private theorem base_109 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133008088) 9 = idx 133025038 :=
  h (133008088, 9, 133025038) (by decide)

private theorem base_110 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133008088) 14 = idx 133010335 :=
  h (133008088, 14, 133010335) (by decide)

private theorem base_111 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003574) 9 = idx 133018433 :=
  h (133003574, 9, 133018433) (by decide)

private theorem base_112 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133025038) 13 = idx 133031992 :=
  h (133025038, 13, 133031992) (by decide)

private theorem base_113 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010335) 13 = idx 133003927 :=
  h (133010335, 13, 133003927) (by decide)

private theorem base_114 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133018433) 7 = idx 133029935 :=
  h (133018433, 7, 133029935) (by decide)

private theorem base_115 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 30145456) 12 = idx 133012687 :=
  h (30145456, 12, 133012687) (by decide)

private theorem base_116 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 64432283) 4 = idx 133010297 :=
  h (64432283, 4, 133010297) (by decide)

private theorem base_117 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133012687) 5 = idx 133007788 :=
  h (133012687, 5, 133007788) (by decide)

private theorem base_118 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010297) 11 = idx 133003829 :=
  h (133010297, 11, 133003829) (by decide)

private theorem base_119 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133007788) 4 = idx 133008823 :=
  h (133007788, 4, 133008823) (by decide)

private theorem base_120 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003829) 8 = idx 133003820 :=
  h (133003829, 8, 133003820) (by decide)

private theorem base_121 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133008823) 5 = idx 133008088 :=
  h (133008823, 5, 133008088) (by decide)

private theorem base_122 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003820) 11 = idx 133003574 :=
  h (133003820, 11, 133003574) (by decide)

private theorem base_123 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 8 = idx 34431499 :=
  h (0, 8, 34431499) (by decide)

private theorem base_124 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 34431499) 8 = idx 98722141 :=
  h (34431499, 8, 98722141) (by decide)

private theorem base_125 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 68718326) 17 = idx 133003634 :=
  h (68718326, 17, 133003634) (by decide)

private theorem base_126 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98722141) 10 = idx 133003429 :=
  h (98722141, 10, 133003429) (by decide)

private theorem base_127 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003634) 1 = idx 133010792 :=
  h (133003634, 1, 133010792) (by decide)

private theorem base_128 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003429) 12 = idx 133003801 :=
  h (133003429, 12, 133003801) (by decide)

private theorem base_129 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003801) 4 = idx 133003933 :=
  h (133003801, 4, 133003933) (by decide)

private theorem base_130 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010378) 10 = idx 133003580 :=
  h (133010378, 10, 133003580) (by decide)

private theorem base_131 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003933) 11 = idx 133003723 :=
  h (133003933, 11, 133003723) (by decide)

private theorem base_132 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003580) 2 = idx 133010486 :=
  h (133003580, 2, 133010486) (by decide)

private theorem base_133 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003723) 0 = idx 133010533 :=
  h (133003723, 0, 133010533) (by decide)

private theorem base_134 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010486) 2 = idx 133003712 :=
  h (133010486, 2, 133003712) (by decide)

private theorem base_135 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133010533) 15 = idx 133003900 :=
  h (133010533, 15, 133003900) (by decide)

private theorem base_136 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003712) 11 = idx 133010612 :=
  h (133003712, 11, 133010612) (by decide)

private theorem base_137 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 5 = idx 21573370 :=
  h (0, 5, 21573370) (by decide)

private theorem base_138 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 9 = idx 38717244 :=
  h (0, 9, 38717244) (by decide)

private theorem base_139 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 0) 10 = idx 43003289 :=
  h (0, 10, 43003289) (by decide)

private theorem base_140 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 21573370) 9 = idx 171585691 :=
  h (21573370, 9, 171585691) (by decide)

private theorem base_141 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 43003289) 18 = idx 338717867 :=
  h (43003289, 18, 338717867) (by decide)

private theorem base_142 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 171585691) 2 = idx 98744443 :=
  h (171585691, 2, 98744443) (by decide)

private theorem base_143 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 338717867) 4 = idx 1135860056 :=
  h (338717867, 4, 1135860056) (by decide)

private theorem base_144 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98744443) 9 = idx 98740258 :=
  h (98744443, 9, 98740258) (by decide)

private theorem base_145 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 1135860056) 18 = idx 338717975 :=
  h (1135860056, 18, 338717975) (by decide)

private theorem base_146 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98740258) 0 = idx 98718280 :=
  h (98740258, 0, 98718280) (by decide)

private theorem base_147 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 338717975) 0 = idx 1165860005 :=
  h (338717975, 0, 1165860005) (by decide)

private theorem base_148 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98718280) 4 = idx 98718127 :=
  h (98718280, 4, 98718127) (by decide)

private theorem base_149 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 1165860005) 9 = idx 1118716925 :=
  h (1165860005, 9, 1118716925) (by decide)

private theorem base_150 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 98718127) 16 = idx 133003732 :=
  h (98718127, 16, 133003732) (by decide)

private theorem base_151 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 1118716925) 13 = idx 1915865933 :=
  h (1118716925, 13, 1915865933) (by decide)

private theorem base_152 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 133003732) 14 = idx 133003900 :=
  h (133003732, 14, 133003900) (by decide)

private theorem base_153 (A : DFA BaseSize) (h : BaseFacts A) :
    A.step (idx 1915865933) 10 = idx 133010612 :=
  h (1915865933, 10, 133010612) (by decide)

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

private def physical5 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, some ⟨0, by decide⟩, true⟩

private def physical6 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, some ⟨1, by decide⟩, true⟩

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

private def physical17 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, some ⟨6, by decide⟩, true⟩

private def physical18 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, some ⟨7, by decide⟩, true⟩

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

private def physical27 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, some ⟨1, by decide⟩, true⟩

private def physical28 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, some ⟨2, by decide⟩, true⟩

private def physical29 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, some ⟨2, by decide⟩, true⟩

private def physical30 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, some ⟨3, by decide⟩, true⟩

private def physical33 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, some ⟨4, by decide⟩, true⟩

private def physical34 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, some ⟨5, by decide⟩, true⟩

private def physical35 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, some ⟨5, by decide⟩, true⟩

private def physical36 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, some ⟨6, by decide⟩, true⟩

private def physical39 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, some ⟨7, by decide⟩, true⟩

private def physical40 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, some ⟨8, by decide⟩, true⟩

private def physical41 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, some ⟨8, by decide⟩, true⟩

private def physical42 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, some ⟨9, by decide⟩, true⟩

private def physical44 : SmallState :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, some ⟨0, by decide⟩, true⟩

private theorem live_0_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical0) 5 =
      [.live (M.step a 2) physical3] := by
  rfl

private theorem live_0_7 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical0) 7 =
      [.live (M.step a 3) physical3] := by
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

private theorem live_0_15 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical0) 15 =
      [.live (M.step a 7) physical3] := by
  rfl

private theorem live_0_16 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical0) 16 =
      [.live (M.step a 8) physical2] := by
  rfl

private theorem live_1_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical1) 5 =
      [.live (M.step a 14) physical13, .live (M.step a 14) physical14, .done a (some ⟨7, by decide⟩)] := by
  rfl

private theorem live_1_7 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical1) 7 =
      [.live (M.step a 16) physical17, .live (M.step a 16) physical18, .done a (some ⟨8, by decide⟩)] := by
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

private theorem live_1_15 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical1) 15 =
      [] := by
  rfl

private theorem live_1_16 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical1) 16 =
      [] := by
  rfl

private theorem live_2_0 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 0 =
      [.live (M.step a 0) physical2] := by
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

private theorem live_2_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 5 =
      [.live (M.step a 2) physical3] := by
  rfl

private theorem live_2_7 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 7 =
      [.live (M.step a 3) physical3] := by
  rfl

private theorem live_2_8 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 8 =
      [.live (M.step a 4) physical2] := by
  rfl

private theorem live_2_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 9 =
      [.live (M.step a 4) physical3] := by
  rfl

private theorem live_2_10 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 10 =
      [.live (M.step a 5) physical2] := by
  rfl

private theorem live_2_11 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 11 =
      [.live (M.step a 5) physical3] := by
  rfl

private theorem live_2_12 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 12 =
      [.live (M.step a 6) physical2] := by
  rfl

private theorem live_2_14 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 14 =
      [.live (M.step a 7) physical2] := by
  rfl

private theorem live_2_16 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 16 =
      [.live (M.step a 8) physical2] := by
  rfl

private theorem live_2_17 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 17 =
      [.live (M.step a 8) physical3] := by
  rfl

private theorem live_2_18 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical2) 18 =
      [.live (M.step a 9) physical2] := by
  rfl

private theorem live_3_0 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 0 =
      [.live (M.step a 10) physical23] := by
  rfl

private theorem live_3_1 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 1 =
      [.live (M.step a 10) physical24] := by
  rfl

private theorem live_3_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 2 =
      [.live (M.step a 11) physical23] := by
  rfl

private theorem live_3_4 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 4 =
      [.live (M.step a 12) physical23] := by
  rfl

private theorem live_3_7 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 7 =
      [.live (M.step a 13) physical24] := by
  rfl

private theorem live_3_8 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 8 =
      [.live (M.step a 14) physical23] := by
  rfl

private theorem live_3_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 9 =
      [.live (M.step a 9) physical3, .live (M.step a 14) physical24] := by
  rfl

private theorem live_3_11 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 11 =
      [.live (M.step a 15) physical24] := by
  rfl

private theorem live_3_12 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 12 =
      [.live (M.step a 16) physical23] := by
  rfl

private theorem live_3_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 13 =
      [.live (M.step a 16) physical24] := by
  rfl

private theorem live_3_14 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical3) 14 =
      [.live (M.step a 17) physical23] := by
  rfl

private theorem live_4_12 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical4) 12 =
      [] := by
  rfl

private theorem live_4_18 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical4) 18 =
      [] := by
  rfl

private theorem live_5_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical5) 9 =
      [.live (M.step a 8) physical41, .live (M.step a 8) physical42, .done a (some ⟨4, by decide⟩)] := by
  rfl

private theorem live_5_14 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical5) 14 =
      [] := by
  rfl

private theorem live_6_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical6) 9 =
      [.live (M.step a 17) physical19, .live (M.step a 17) physical20] := by
  rfl

private theorem live_6_14 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical6) 14 =
      [] := by
  rfl

private theorem live_7_3 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical7) 3 =
      [.live (M.step a 1) physical27, .live (M.step a 1) physical28] := by
  rfl

private theorem live_8_3 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical8) 3 =
      [.live (M.step a 10) physical5, .live (M.step a 10) physical6, .done a (some ⟨5, by decide⟩)] := by
  rfl

private theorem live_11_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical11) 2 =
      [] := by
  rfl

private theorem live_11_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical11) 5 =
      [.live (M.step a 1) physical27, .live (M.step a 1) physical28] := by
  rfl

private theorem live_12_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical12) 2 =
      [] := by
  rfl

private theorem live_12_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical12) 5 =
      [.live (M.step a 10) physical5, .live (M.step a 10) physical6, .done a (some ⟨5, by decide⟩)] := by
  rfl

private theorem live_13_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical13) 5 =
      [.live (M.step a 0) physical25, .live (M.step a 0) physical26, .done a (some ⟨0, by decide⟩)] := by
  rfl

private theorem live_13_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical13) 9 =
      [.live (M.step a 4) physical33, .live (M.step a 4) physical34, .done a (some ⟨2, by decide⟩)] := by
  rfl

private theorem live_14_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical14) 5 =
      [.live (M.step a 9) physical44] := by
  rfl

private theorem live_14_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical14) 9 =
      [.live (M.step a 13) physical11, .live (M.step a 13) physical12] := by
  rfl

private theorem live_17_7 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical17) 7 =
      [.live (M.step a 0) physical25, .live (M.step a 0) physical26, .done a (some ⟨0, by decide⟩)] := by
  rfl

private theorem live_17_12 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical17) 12 =
      [.live (M.step a 5) physical35, .live (M.step a 5) physical36] := by
  rfl

private theorem live_17_14 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical17) 14 =
      [.live (M.step a 7) physical39, .live (M.step a 7) physical40] := by
  rfl

private theorem live_18_7 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical18) 7 =
      [.live (M.step a 9) physical44] := by
  rfl

private theorem live_18_12 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical18) 12 =
      [.live (M.step a 14) physical13, .live (M.step a 14) physical14, .done a (some ⟨7, by decide⟩)] := by
  rfl

private theorem live_18_14 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical18) 14 =
      [.live (M.step a 16) physical17, .live (M.step a 16) physical18, .done a (some ⟨8, by decide⟩)] := by
  rfl

private theorem live_19_8 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical19) 8 =
      [.live (M.step a 0) physical25, .live (M.step a 0) physical26, .done a (some ⟨0, by decide⟩)] := by
  rfl

private theorem live_19_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical19) 13 =
      [.live (M.step a 5) physical35, .live (M.step a 5) physical36] := by
  rfl

private theorem live_20_8 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical20) 8 =
      [.live (M.step a 9) physical44] := by
  rfl

private theorem live_20_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical20) 13 =
      [.live (M.step a 14) physical13, .live (M.step a 14) physical14, .done a (some ⟨7, by decide⟩)] := by
  rfl

private theorem live_23_0 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 0 =
      [] := by
  rfl

private theorem live_23_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 2 =
      [.live (M.step a 0) physical3] := by
  rfl

private theorem live_23_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 5 =
      [.live (M.step a 2) physical2] := by
  rfl

private theorem live_23_7 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 7 =
      [.live (M.step a 3) physical2] := by
  rfl

private theorem live_23_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 9 =
      [.live (M.step a 4) physical2, .live (M.step a 9) physical23] := by
  rfl

private theorem live_23_10 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 10 =
      [.live (M.step a 4) physical3] := by
  rfl

private theorem live_23_11 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 11 =
      [.live (M.step a 5) physical2] := by
  rfl

private theorem live_23_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 13 =
      [.live (M.step a 6) physical2] := by
  rfl

private theorem live_23_15 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical23) 15 =
      [.live (M.step a 7) physical2] := by
  rfl

private theorem live_24_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical24) 2 =
      [.live (M.step a 10) physical24] := by
  rfl

private theorem live_24_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical24) 5 =
      [.live (M.step a 12) physical23] := by
  rfl

private theorem live_24_7 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical24) 7 =
      [.live (M.step a 13) physical23] := by
  rfl

private theorem live_24_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical24) 9 =
      [.live (M.step a 14) physical23] := by
  rfl

private theorem live_24_10 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical24) 10 =
      [.live (M.step a 14) physical24] := by
  rfl

private theorem live_24_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical24) 13 =
      [.live (M.step a 16) physical23] := by
  rfl

private theorem live_25_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical25) 2 =
      [.live (M.step a 2) physical29, .live (M.step a 2) physical30, .done a (some ⟨1, by decide⟩)] := by
  rfl

private theorem live_25_4 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical25) 4 =
      [.live (M.step a 4) physical33, .live (M.step a 4) physical34, .done a (some ⟨2, by decide⟩)] := by
  rfl

private theorem live_25_10 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical25) 10 =
      [] := by
  rfl

private theorem live_26_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical26) 2 =
      [.live (M.step a 11) physical7, .live (M.step a 11) physical8] := by
  rfl

private theorem live_26_4 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical26) 4 =
      [.live (M.step a 13) physical11, .live (M.step a 13) physical12] := by
  rfl

private theorem live_26_10 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical26) 10 =
      [.live (M.step a 9) physical4] := by
  rfl

private theorem live_27_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical27) 9 =
      [.live (M.step a 8) physical41, .live (M.step a 8) physical42, .done a (some ⟨4, by decide⟩)] := by
  rfl

private theorem live_27_14 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical27) 14 =
      [] := by
  rfl

private theorem live_28_9 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical28) 9 =
      [.live (M.step a 17) physical19, .live (M.step a 17) physical20] := by
  rfl

private theorem live_28_14 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical28) 14 =
      [] := by
  rfl

private theorem live_29_3 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical29) 3 =
      [.live (M.step a 1) physical27, .live (M.step a 1) physical28] := by
  rfl

private theorem live_30_3 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical30) 3 =
      [.live (M.step a 10) physical5, .live (M.step a 10) physical6, .done a (some ⟨5, by decide⟩)] := by
  rfl

private theorem live_33_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical33) 2 =
      [] := by
  rfl

private theorem live_33_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical33) 5 =
      [.live (M.step a 1) physical27, .live (M.step a 1) physical28] := by
  rfl

private theorem live_34_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical34) 2 =
      [] := by
  rfl

private theorem live_34_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical34) 5 =
      [.live (M.step a 10) physical5, .live (M.step a 10) physical6, .done a (some ⟨5, by decide⟩)] := by
  rfl

private theorem live_35_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical35) 5 =
      [.live (M.step a 0) physical25, .live (M.step a 0) physical26, .done a (some ⟨0, by decide⟩)] := by
  rfl

private theorem live_36_5 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical36) 5 =
      [] := by
  rfl

private theorem live_39_7 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical39) 7 =
      [.live (M.step a 0) physical25, .live (M.step a 0) physical26, .done a (some ⟨0, by decide⟩)] := by
  rfl

private theorem live_40_7 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical40) 7 =
      [] := by
  rfl

private theorem live_41_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical41) 13 =
      [.live (M.step a 5) physical35, .live (M.step a 5) physical36] := by
  rfl

private theorem live_42_13 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical42) 13 =
      [.live (M.step a 14) physical13, .live (M.step a 14) physical14, .done a (some ⟨7, by decide⟩)] := by
  rfl

private theorem live_44_2 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical44) 2 =
      [.live (M.step a 11) physical7, .live (M.step a 11) physical8] := by
  rfl

private theorem live_44_4 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical44) 4 =
      [.live (M.step a 13) physical11, .live (M.step a 13) physical12] := by
  rfl

private theorem live_44_10 {B P : Nat} (A : DFA B) (M : DFA P) (a : Fin P) :
    stepNode A M (.live a physical44) 10 =
      [] := by
  rfl

def savedLayerOne : Nat → List (Node BaseSize BaseSize)
  | 0 => [.echo (idx 0), .live (idx 0) physical0, .live (idx 0) physical1]
  | 1 => [.echo (idx 30145456), .live (idx 17572708) physical3, .live (idx 68718326) physical17, .live (idx 68718326) physical18, .done (idx 0) (some ⟨8, by decide⟩)]
  | 2 => [.echo (idx 193013293), .live (idx 133003895) physical17, .live (idx 133003895) physical18, .live (idx 133010635) physical23, .live (idx 133003604) physical39, .live (idx 133003604) physical40, .done (idx 68718326) (some ⟨8, by decide⟩)]
  | 3 => [.echo (idx 133007623), .live (idx 133010428) physical2, .live (idx 133003895) physical25, .live (idx 133010456) physical25, .live (idx 133003895) physical26, .live (idx 133010456) physical26, .live (idx 133003625) physical44, .done (idx 133003604) (some ⟨0, by decide⟩), .done (idx 133003895) (some ⟨0, by decide⟩)]
  | 4 => [.echo (idx 133008289), .live (idx 133003930) physical2, .live (idx 133003664) physical7, .live (idx 133003967) physical7, .live (idx 133010798) physical7, .live (idx 133003664) physical8, .live (idx 133003967) physical8, .live (idx 133010798) physical8, .live (idx 133003676) physical29, .live (idx 133003967) physical29, .live (idx 133003676) physical30, .live (idx 133003967) physical30, .done (idx 133003895) (some ⟨1, by decide⟩), .done (idx 133010456) (some ⟨1, by decide⟩)]
  | 5 => [.echo (idx 133008088), .live (idx 133003663) physical3, .live (idx 133004018) physical5, .live (idx 133010546) physical5, .live (idx 133010558) physical5, .live (idx 133010849) physical5, .live (idx 133004018) physical6, .live (idx 133010546) physical6, .live (idx 133010558) physical6, .live (idx 133010849) physical6, .live (idx 133003727) physical27, .live (idx 133010558) physical27, .live (idx 133010828) physical27, .live (idx 133010849) physical27, .live (idx 133003727) physical28, .live (idx 133010558) physical28, .live (idx 133010828) physical28, .live (idx 133010849) physical28, .done (idx 133003664) (some ⟨5, by decide⟩), .done (idx 133003676) (some ⟨5, by decide⟩), .done (idx 133003967) (some ⟨5, by decide⟩), .done (idx 133010798) (some ⟨5, by decide⟩)]
  | 6 => [.echo (idx 133025038), .live (idx 133018540) physical3, .live (idx 133003691) physical19, .live (idx 133003961) physical19, .live (idx 133003982) physical19, .live (idx 133010510) physical19, .live (idx 133010522) physical19, .live (idx 133010813) physical19, .live (idx 133003691) physical20, .live (idx 133003961) physical20, .live (idx 133003982) physical20, .live (idx 133010510) physical20, .live (idx 133010522) physical20, .live (idx 133010813) physical20, .live (idx 133010371) physical24, .live (idx 133003670) physical41, .live (idx 133003691) physical41, .live (idx 133003961) physical41, .live (idx 133010522) physical41, .live (idx 133010792) physical41, .live (idx 133010813) physical41, .live (idx 133003670) physical42, .live (idx 133003691) physical42, .live (idx 133003961) physical42, .live (idx 133010522) physical42, .live (idx 133010792) physical42, .live (idx 133010813) physical42, .done (idx 133003727) (some ⟨4, by decide⟩), .done (idx 133004018) (some ⟨4, by decide⟩), .done (idx 133010546) (some ⟨4, by decide⟩), .done (idx 133010558) (some ⟨4, by decide⟩), .done (idx 133010828) (some ⟨4, by decide⟩), .done (idx 133010849) (some ⟨4, by decide⟩)]
  | 7 => [.echo (idx 133010335), .live (idx 133010776) physical23]
  | 8 => [.echo (idx 133031992), .live (idx 133003547) physical13, .live (idx 133003559) physical13, .live (idx 133003838) physical13, .live (idx 133003850) physical13, .live (idx 133010366) physical13, .live (idx 133010378) physical13, .live (idx 133010669) physical13, .live (idx 133010681) physical13, .live (idx 133003547) physical14, .live (idx 133003559) physical14, .live (idx 133003838) physical14, .live (idx 133003850) physical14, .live (idx 133010366) physical14, .live (idx 133010378) physical14, .live (idx 133010669) physical14, .live (idx 133010681) physical14, .live (idx 133003471) physical23, .live (idx 133030051) physical24, .live (idx 133003547) physical35, .live (idx 133003559) physical35, .live (idx 133003829) physical35, .live (idx 133003850) physical35, .live (idx 133010378) physical35, .live (idx 133010390) physical35, .live (idx 133010669) physical35, .live (idx 133010681) physical35, .live (idx 133003547) physical36, .live (idx 133003559) physical36, .live (idx 133003829) physical36, .live (idx 133003850) physical36, .live (idx 133010378) physical36, .live (idx 133010390) physical36, .live (idx 133010669) physical36, .live (idx 133010681) physical36, .done (idx 133003670) (some ⟨7, by decide⟩), .done (idx 133003691) (some ⟨7, by decide⟩), .done (idx 133003961) (some ⟨7, by decide⟩), .done (idx 133003982) (some ⟨7, by decide⟩), .done (idx 133010510) (some ⟨7, by decide⟩), .done (idx 133010522) (some ⟨7, by decide⟩), .done (idx 133010792) (some ⟨7, by decide⟩), .done (idx 133010813) (some ⟨7, by decide⟩)]
  | 9 => [.echo (idx 133003927), .live (idx 133010659) physical2]
  | 10 => [.echo (idx 133012687), .live (idx 133003856) physical13, .live (idx 133003856) physical14, .live (idx 133010302) physical23, .live (idx 133003532) physical35, .live (idx 133003532) physical36, .done (idx 68718326) (some ⟨7, by decide⟩)]
  | 11 => [.echo (idx 133007788), .live (idx 133003531) physical2, .live (idx 133003835) physical25, .live (idx 133010363) physical25, .live (idx 133003835) physical26, .live (idx 133010363) physical26, .live (idx 133003532) physical44, .done (idx 133003532) (some ⟨0, by decide⟩), .done (idx 133003856) (some ⟨0, by decide⟩)]
  | 12 => [.echo (idx 133008823), .live (idx 133010434) physical2, .live (idx 133003664) physical11, .live (idx 133003967) physical11, .live (idx 133010798) physical11, .live (idx 133003664) physical12, .live (idx 133003967) physical12, .live (idx 133010798) physical12, .live (idx 133003676) physical33, .live (idx 133003967) physical33, .live (idx 133003676) physical34, .live (idx 133003967) physical34, .done (idx 133003835) (some ⟨2, by decide⟩), .done (idx 133010363) (some ⟨2, by decide⟩)]
  | 13 => [.echo (idx 34431499), .live (idx 17287327) physical2, .live (idx 73003775) physical19, .live (idx 73003775) physical20]
  | 14 => [.echo (idx 98722141), .live (idx 17293684) physical2, .live (idx 407295983) physical25, .live (idx 407295983) physical26, .live (idx 415875416) physical44, .done (idx 73003775) (some ⟨0, by decide⟩)]
  | 15 => [.echo (idx 133003429), .live (idx 98723542) physical2, .live (idx 1230167744) physical4]
  | 16 => [.echo (idx 133003801), .live (idx 98725807) physical2]
  | 17 => [.echo (idx 133003933), .live (idx 98722309) physical2]
  | 18 => [.echo (idx 133003723), .live (idx 98726938) physical3]
  | 19 => [.echo (idx 133010533), .live (idx 133014439) physical23]
  | 20 => [.echo (idx 133003900), .live (idx 133011685) physical2]
  | 21 => [.echo (idx 21573370), .live (idx 13000951) physical3, .live (idx 60146834) physical13, .live (idx 60146834) physical14, .done (idx 0) (some ⟨7, by decide⟩)]
  | 22 => [.echo (idx 38717244), .live (idx 17287327) physical3, .live (idx 77289521) physical21, .live (idx 77289521) physical22, .done (idx 0) (some ⟨9, by decide⟩)]
  | 23 => [.echo (idx 171585691), .live (idx 137295466) physical3, .live (idx 325860413) physical11, .live (idx 325860413) physical12, .live (idx 115861123) physical24, .live (idx 300146423) physical33, .live (idx 300146423) physical34, .done (idx 60146834) (some ⟨2, by decide⟩)]
  | 24 => [.echo (idx 98744443), .live (idx 115869646) physical23, .live (idx 115861180) physical24]
  | 25 => [.echo (idx 98740258), .live (idx 493011058) physical2, .live (idx 115869946) physical23, .live (idx 488717806) physical23]
  | 26 => [.echo (idx 98718280), .live (idx 463011088) physical2]
  | 27 => [.echo (idx 98718127), .live (idx 463011457) physical2]
  | 28 => [.echo (idx 133003732), .live (idx 133014439) physical2]
  | _ => []

theorem savedLayerOne_initial (A : DFA BaseSize) :
    InitialLayer A A (savedLayerOne 0) :=
  initialLayer_exact A A

private theorem one_0_7 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 0) 7 (savedLayerOne 1) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_0_7, live_1_7, base_0 A h, base_1 A h, base_99 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_1_14 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 1) 14 (savedLayerOne 2) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_14, live_17_14, live_18_14, base_2 A h, base_3 A h, base_4 A h, base_101 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_2_7 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 2) 7 (savedLayerOne 3) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_17_7, live_18_7, live_23_7, live_39_7, live_40_7, base_5 A h, base_6 A h, base_7 A h, base_8 A h, base_103 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_3_2 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 3) 2 (savedLayerOne 4) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_2, live_25_2, live_26_2, live_44_2, base_9 A h, base_10 A h, base_11 A h, base_12 A h, base_13 A h, base_14 A h, base_105 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_4_3 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 4) 3 (savedLayerOne 5) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_3, live_7_3, live_8_3, live_29_3, live_30_3, base_15 A h, base_16 A h, base_17 A h, base_18 A h, base_19 A h, base_20 A h, base_21 A h, base_22 A h, base_23 A h, base_107 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_5_9 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 5) 9 (savedLayerOne 6) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_9, live_5_9, live_6_9, live_27_9, live_28_9, base_24 A h, base_25 A h, base_26 A h, base_27 A h, base_28 A h, base_29 A h, base_30 A h, base_31 A h, base_32 A h, base_33 A h, base_34 A h, base_35 A h, base_36 A h, base_37 A h, base_109 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_5_14 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 5) 14 (savedLayerOne 7) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_14, live_5_14, live_6_14, live_27_14, live_28_14, base_38 A h, base_110 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_6_13 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 6) 13 (savedLayerOne 8) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_13, live_19_13, live_20_13, live_24_13, live_41_13, live_42_13, base_39 A h, base_40 A h, base_41 A h, base_42 A h, base_43 A h, base_44 A h, base_45 A h, base_46 A h, base_47 A h, base_48 A h, base_49 A h, base_50 A h, base_51 A h, base_52 A h, base_53 A h, base_54 A h, base_55 A h, base_56 A h, base_112 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_7_13 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 7) 13 (savedLayerOne 9) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_13, base_57 A h, base_113 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_1_12 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 1) 12 (savedLayerOne 10) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_12, live_17_12, live_18_12, base_58 A h, base_59 A h, base_60 A h, base_115 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_10_5 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 10) 5 (savedLayerOne 11) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_13_5, live_14_5, live_23_5, live_35_5, live_36_5, base_61 A h, base_62 A h, base_63 A h, base_64 A h, base_117 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_11_4 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 11) 4 (savedLayerOne 12) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_4, live_25_4, live_26_4, live_44_4, base_65 A h, base_66 A h, base_67 A h, base_68 A h, base_69 A h, base_70 A h, base_119 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_12_5 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 12) 5 (savedLayerOne 5) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_5, live_11_5, live_12_5, live_33_5, live_34_5, base_16 A h, base_17 A h, base_18 A h, base_19 A h, base_20 A h, base_21 A h, base_22 A h, base_23 A h, base_71 A h, base_121 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_0_8 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 0) 8 (savedLayerOne 13) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_0_8, live_1_8, base_72 A h, base_73 A h, base_123 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_13_8 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 13) 8 (savedLayerOne 14) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_8, live_19_8, live_20_8, base_74 A h, base_75 A h, base_76 A h, base_124 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_14_10 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 14) 10 (savedLayerOne 15) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_10, live_25_10, live_26_10, live_44_10, base_77 A h, base_78 A h, base_126 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_15_12 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 15) 12 (savedLayerOne 16) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_12, live_4_12, base_79 A h, base_128 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_16_4 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 16) 4 (savedLayerOne 17) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_4, base_80 A h, base_129 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_17_11 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 17) 11 (savedLayerOne 18) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_11, base_81 A h, base_131 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_18_0 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 18) 0 (savedLayerOne 19) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_0, base_82 A h, base_133 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_19_15 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 19) 15 (savedLayerOne 20) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_15, base_83 A h, base_135 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_0_5 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 0) 5 (savedLayerOne 21) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_0_5, live_1_5, base_84 A h, base_85 A h, base_137 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_0_9 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 0) 9 (savedLayerOne 22) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_0_9, live_1_9, base_72 A h, base_86 A h, base_138 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_21_9 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 21) 9 (savedLayerOne 23) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_9, live_13_9, live_14_9, base_87 A h, base_88 A h, base_89 A h, base_90 A h, base_140 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_23_2 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 23) 2 (savedLayerOne 24) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_2, live_11_2, live_12_2, live_24_2, live_33_2, live_34_2, base_91 A h, base_92 A h, base_142 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_24_9 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 24) 9 (savedLayerOne 25) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_9, live_24_9, base_93 A h, base_94 A h, base_95 A h, base_144 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_25_0 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 25) 0 (savedLayerOne 26) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_0, live_23_0, base_96 A h, base_146 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_26_4 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 26) 4 (savedLayerOne 27) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_4, base_97 A h, base_148 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_27_16 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 27) 16 (savedLayerOne 28) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_16, base_98 A h, base_150 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem one_28_14 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A A (savedLayerOne 28) 14 (savedLayerOne 20) := by
  apply advance_exact A A
  intro t
  simp only [savedLayerOne, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_14, base_83 A h, base_152 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

noncomputable def child (A : DFA BaseSize) : Nat →
    Fin (machine A A).maskStates.length
  | 0 => (observer A A).start
  | j+1 => (machine A A).encodeMask (layerMask A A (savedLayerOne (j+1)))

theorem child_decoded (A : DFA BaseSize) (j : Nat) :
    (machine A A).decodeMask (child A j) = layerMask A A (savedLayerOne j) := by
  cases j with
  | zero => exact initial_mask A A
  | succ j => exact (machine A A).decode_encodeMask _

private theorem child_0_7 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 0) 7 = child A 1 := by
  change (observer A A).step (child A 0) 7 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 1))
  exact observer_step_of_layer A A (child A 0) _ _ 7
    (child_decoded A 0) (one_0_7 A h)

private theorem child_1_14 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 1) 14 = child A 2 := by
  change (observer A A).step (child A 1) 14 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 2))
  exact observer_step_of_layer A A (child A 1) _ _ 14
    (child_decoded A 1) (one_1_14 A h)

private theorem child_2_7 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 2) 7 = child A 3 := by
  change (observer A A).step (child A 2) 7 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 3))
  exact observer_step_of_layer A A (child A 2) _ _ 7
    (child_decoded A 2) (one_2_7 A h)

private theorem child_3_2 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 3) 2 = child A 4 := by
  change (observer A A).step (child A 3) 2 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 4))
  exact observer_step_of_layer A A (child A 3) _ _ 2
    (child_decoded A 3) (one_3_2 A h)

private theorem child_4_3 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 4) 3 = child A 5 := by
  change (observer A A).step (child A 4) 3 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 5))
  exact observer_step_of_layer A A (child A 4) _ _ 3
    (child_decoded A 4) (one_4_3 A h)

private theorem child_5_9 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 5) 9 = child A 6 := by
  change (observer A A).step (child A 5) 9 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 6))
  exact observer_step_of_layer A A (child A 5) _ _ 9
    (child_decoded A 5) (one_5_9 A h)

private theorem child_5_14 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 5) 14 = child A 7 := by
  change (observer A A).step (child A 5) 14 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 7))
  exact observer_step_of_layer A A (child A 5) _ _ 14
    (child_decoded A 5) (one_5_14 A h)

private theorem child_6_13 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 6) 13 = child A 8 := by
  change (observer A A).step (child A 6) 13 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 8))
  exact observer_step_of_layer A A (child A 6) _ _ 13
    (child_decoded A 6) (one_6_13 A h)

private theorem child_7_13 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 7) 13 = child A 9 := by
  change (observer A A).step (child A 7) 13 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 9))
  exact observer_step_of_layer A A (child A 7) _ _ 13
    (child_decoded A 7) (one_7_13 A h)

private theorem child_1_12 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 1) 12 = child A 10 := by
  change (observer A A).step (child A 1) 12 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 10))
  exact observer_step_of_layer A A (child A 1) _ _ 12
    (child_decoded A 1) (one_1_12 A h)

private theorem child_10_5 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 10) 5 = child A 11 := by
  change (observer A A).step (child A 10) 5 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 11))
  exact observer_step_of_layer A A (child A 10) _ _ 5
    (child_decoded A 10) (one_10_5 A h)

private theorem child_11_4 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 11) 4 = child A 12 := by
  change (observer A A).step (child A 11) 4 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 12))
  exact observer_step_of_layer A A (child A 11) _ _ 4
    (child_decoded A 11) (one_11_4 A h)

private theorem child_12_5 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 12) 5 = child A 5 := by
  change (observer A A).step (child A 12) 5 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 5))
  exact observer_step_of_layer A A (child A 12) _ _ 5
    (child_decoded A 12) (one_12_5 A h)

private theorem child_0_8 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 0) 8 = child A 13 := by
  change (observer A A).step (child A 0) 8 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 13))
  exact observer_step_of_layer A A (child A 0) _ _ 8
    (child_decoded A 0) (one_0_8 A h)

private theorem child_13_8 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 13) 8 = child A 14 := by
  change (observer A A).step (child A 13) 8 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 14))
  exact observer_step_of_layer A A (child A 13) _ _ 8
    (child_decoded A 13) (one_13_8 A h)

private theorem child_14_10 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 14) 10 = child A 15 := by
  change (observer A A).step (child A 14) 10 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 15))
  exact observer_step_of_layer A A (child A 14) _ _ 10
    (child_decoded A 14) (one_14_10 A h)

private theorem child_15_12 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 15) 12 = child A 16 := by
  change (observer A A).step (child A 15) 12 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 16))
  exact observer_step_of_layer A A (child A 15) _ _ 12
    (child_decoded A 15) (one_15_12 A h)

private theorem child_16_4 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 16) 4 = child A 17 := by
  change (observer A A).step (child A 16) 4 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 17))
  exact observer_step_of_layer A A (child A 16) _ _ 4
    (child_decoded A 16) (one_16_4 A h)

private theorem child_17_11 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 17) 11 = child A 18 := by
  change (observer A A).step (child A 17) 11 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 18))
  exact observer_step_of_layer A A (child A 17) _ _ 11
    (child_decoded A 17) (one_17_11 A h)

private theorem child_18_0 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 18) 0 = child A 19 := by
  change (observer A A).step (child A 18) 0 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 19))
  exact observer_step_of_layer A A (child A 18) _ _ 0
    (child_decoded A 18) (one_18_0 A h)

private theorem child_19_15 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 19) 15 = child A 20 := by
  change (observer A A).step (child A 19) 15 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 20))
  exact observer_step_of_layer A A (child A 19) _ _ 15
    (child_decoded A 19) (one_19_15 A h)

private theorem child_0_5 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 0) 5 = child A 21 := by
  change (observer A A).step (child A 0) 5 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 21))
  exact observer_step_of_layer A A (child A 0) _ _ 5
    (child_decoded A 0) (one_0_5 A h)

private theorem child_0_9 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 0) 9 = child A 22 := by
  change (observer A A).step (child A 0) 9 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 22))
  exact observer_step_of_layer A A (child A 0) _ _ 9
    (child_decoded A 0) (one_0_9 A h)

private theorem child_21_9 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 21) 9 = child A 23 := by
  change (observer A A).step (child A 21) 9 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 23))
  exact observer_step_of_layer A A (child A 21) _ _ 9
    (child_decoded A 21) (one_21_9 A h)

private theorem child_23_2 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 23) 2 = child A 24 := by
  change (observer A A).step (child A 23) 2 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 24))
  exact observer_step_of_layer A A (child A 23) _ _ 2
    (child_decoded A 23) (one_23_2 A h)

private theorem child_24_9 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 24) 9 = child A 25 := by
  change (observer A A).step (child A 24) 9 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 25))
  exact observer_step_of_layer A A (child A 24) _ _ 9
    (child_decoded A 24) (one_24_9 A h)

private theorem child_25_0 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 25) 0 = child A 26 := by
  change (observer A A).step (child A 25) 0 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 26))
  exact observer_step_of_layer A A (child A 25) _ _ 0
    (child_decoded A 25) (one_25_0 A h)

private theorem child_26_4 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 26) 4 = child A 27 := by
  change (observer A A).step (child A 26) 4 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 27))
  exact observer_step_of_layer A A (child A 26) _ _ 4
    (child_decoded A 26) (one_26_4 A h)

private theorem child_27_16 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 27) 16 = child A 28 := by
  change (observer A A).step (child A 27) 16 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 28))
  exact observer_step_of_layer A A (child A 27) _ _ 16
    (child_decoded A 27) (one_27_16 A h)

private theorem child_28_14 (A : DFA BaseSize) (h : BaseFacts A) :
    (observer A A).step (child A 28) 14 = child A 20 := by
  change (observer A A).step (child A 28) 14 =
    (machine A A).encodeMask (layerMask A A (savedLayerOne 20))
  exact observer_step_of_layer A A (child A 28) _ _ 14
    (child_decoded A 28) (one_28_14 A h)

noncomputable def savedLayerTwo (A : DFA BaseSize) : Nat →
    List (Node BaseSize (machine A A).maskStates.length)
  | 0 => [.echo (idx 0), .live (child A 0) physical0, .live (child A 0) physical1]
  | 1 => [.echo (idx 64432283), .live (child A 1) physical3]
  | 2 => [.echo (idx 133010441), .live (child A 2) physical23]
  | 3 => [.echo (idx 133003796), .live (child A 3) physical2]
  | 4 => [.echo (idx 133003940), .live (child A 4) physical2]
  | 5 => [.echo (idx 133003574), .live (child A 5) physical3]
  | 6 => [.echo (idx 133018433), .live (child A 6) physical3, .live (child A 7) physical24]
  | 7 => [.echo (idx 133029935), .live (child A 9) physical23, .live (child A 8) physical24]
  | 8 => [.echo (idx 133010297), .live (child A 10) physical23]
  | 9 => [.echo (idx 133003829), .live (child A 11) physical2]
  | 10 => [.echo (idx 133003820), .live (child A 12) physical2]
  | 11 => [.echo (idx 68718326), .live (child A 13) physical2]
  | 12 => [.echo (idx 133003634), .live (child A 14) physical3]
  | 13 => [.echo (idx 133010792), .live (child A 15) physical24]
  | 14 => [.echo (idx 133010378), .live (child A 16) physical23]
  | 15 => [.echo (idx 133003580), .live (child A 17) physical3]
  | 16 => [.echo (idx 133010486), .live (child A 18) physical23]
  | 17 => [.echo (idx 133003712), .live (child A 19) physical3]
  | 18 => [.echo (idx 133010612), .live (child A 20) physical24]
  | 19 => [.echo (idx 43003289), .live (child A 21) physical2, .live (child A 22) physical4]
  | 20 => [.echo (idx 338717867), .live (child A 23) physical2]
  | 21 => [.echo (idx 1135860056), .live (child A 24) physical2]
  | 22 => [.echo (idx 338717975), .live (child A 25) physical2]
  | 23 => [.echo (idx 1165860005), .live (child A 26) physical2]
  | 24 => [.echo (idx 1118716925), .live (child A 27) physical3]
  | 25 => [.echo (idx 1915865933), .live (child A 28) physical24]
  | _ => []

theorem savedLayerTwo_initial (A : DFA BaseSize) :
    InitialLayer A (observer A A) (savedLayerTwo A 0) :=
  initialLayer_exact A (observer A A)

private theorem two_0_15 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 0) 15
      (savedLayerTwo A 1) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_0_15, live_1_15, base_100 A h, child_0_7 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_1_8 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 1) 8
      (savedLayerTwo A 2) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_8, base_102 A h, child_1_14 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_2_15 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 2) 15
      (savedLayerTwo A 3) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_15, base_104 A h, child_2_7 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_3_4 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 3) 4
      (savedLayerTwo A 4) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_4, base_106 A h, child_3_2 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_4_7 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 4) 7
      (savedLayerTwo A 5) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_7, base_108 A h, child_4_3 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_5_9 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 5) 9
      (savedLayerTwo A 6) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_9, base_111 A h, child_5_9 A h, child_5_14 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_6_7 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 6) 7
      (savedLayerTwo A 7) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_7, live_24_7, base_114 A h, child_6_13 A h, child_7_13 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_1_4 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 1) 4
      (savedLayerTwo A 8) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_4, base_116 A h, child_1_12 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_8_11 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 8) 11
      (savedLayerTwo A 9) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_11, base_118 A h, child_10_5 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_9_8 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 9) 8
      (savedLayerTwo A 10) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_8, base_120 A h, child_11_4 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_10_11 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 10) 11
      (savedLayerTwo A 5) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_11, base_122 A h, child_12_5 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_0_16 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 0) 16
      (savedLayerTwo A 11) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_0_16, live_1_16, base_1 A h, child_0_8 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_11_17 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 11) 17
      (savedLayerTwo A 12) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_17, base_125 A h, child_13_8 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_12_1 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 12) 1
      (savedLayerTwo A 13) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_1, base_127 A h, child_14_10 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_13_5 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 13) 5
      (savedLayerTwo A 14) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_24_5, base_54 A h, child_15_12 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_14_10 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 14) 10
      (savedLayerTwo A 15) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_10, base_130 A h, child_16_4 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_15_2 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 15) 2
      (savedLayerTwo A 16) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_2, base_132 A h, child_17_11 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_16_2 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 16) 2
      (savedLayerTwo A 17) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_23_2, base_134 A h, child_18_0 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_17_11 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 17) 11
      (savedLayerTwo A 18) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_11, base_136 A h, child_19_15 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_0_10 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 0) 10
      (savedLayerTwo A 19) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_0_10, live_1_10, base_139 A h, child_0_5 A h, child_0_9 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_19_18 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 19) 18
      (savedLayerTwo A 20) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_18, live_4_18, base_141 A h, child_21_9 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_20_4 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 20) 4
      (savedLayerTwo A 21) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_4, base_143 A h, child_23_2 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_21_18 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 21) 18
      (savedLayerTwo A 22) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_18, base_145 A h, child_24_9 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_22_0 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 22) 0
      (savedLayerTwo A 23) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_0, base_147 A h, child_25_0 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_23_9 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 23) 9
      (savedLayerTwo A 24) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_2_9, base_149 A h, child_26_4 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_24_13 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 24) 13
      (savedLayerTwo A 25) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_3_13, base_151 A h, child_27_16 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem two_25_10 (A : DFA BaseSize) (h : BaseFacts A) :
    LayerStep A (observer A A) (savedLayerTwo A 25) 10
      (savedLayerTwo A 18) := by
  apply advance_exact A (observer A A)
  intro t
  simp only [savedLayerTwo, advance, List.flatMap_cons, List.flatMap_nil, stepNode_echo, stepNode_done, live_24_10, base_153 A h, child_28_14 A h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self, or_assoc, or_left_comm, or_comm]

private theorem certificate_firstInput (A : DFA BaseSize) (h : BaseFacts A) :
    PrefixCertificate A (observer A A) firstInput.pairs
      (savedLayerTwo A 7) := by
  exact ⟨savedLayerTwo A 0, savedLayerTwo_initial A, (LayerRun.cons (two_0_15 A h) (LayerRun.cons (two_1_8 A h) (LayerRun.cons (two_2_15 A h) (LayerRun.cons (two_3_4 A h) (LayerRun.cons (two_4_7 A h) (LayerRun.cons (two_5_9 A h) (LayerRun.cons (two_6_7 A h) (LayerRun.nil (savedLayerTwo A 7)))))))))⟩

private theorem certificate_firstAlias (A : DFA BaseSize) (h : BaseFacts A) :
    PrefixCertificate A (observer A A) firstAlias.pairs
      (savedLayerTwo A 7) := by
  exact ⟨savedLayerTwo A 0, savedLayerTwo_initial A, (LayerRun.cons (two_0_15 A h) (LayerRun.cons (two_1_4 A h) (LayerRun.cons (two_8_11 A h) (LayerRun.cons (two_9_8 A h) (LayerRun.cons (two_10_11 A h) (LayerRun.cons (two_5_9 A h) (LayerRun.cons (two_6_7 A h) (LayerRun.nil (savedLayerTwo A 7)))))))))⟩

private theorem certificate_secondInput (A : DFA BaseSize) (h : BaseFacts A) :
    PrefixCertificate A (observer A A) secondInput.pairs
      (savedLayerTwo A 18) := by
  exact ⟨savedLayerTwo A 0, savedLayerTwo_initial A, (LayerRun.cons (two_0_16 A h) (LayerRun.cons (two_11_17 A h) (LayerRun.cons (two_12_1 A h) (LayerRun.cons (two_13_5 A h) (LayerRun.cons (two_14_10 A h) (LayerRun.cons (two_15_2 A h) (LayerRun.cons (two_16_2 A h) (LayerRun.cons (two_17_11 A h) (LayerRun.nil (savedLayerTwo A 18))))))))))⟩

private theorem certificate_secondAlias (A : DFA BaseSize) (h : BaseFacts A) :
    PrefixCertificate A (observer A A) secondAlias.pairs
      (savedLayerTwo A 18) := by
  exact ⟨savedLayerTwo A 0, savedLayerTwo_initial A, (LayerRun.cons (two_0_10 A h) (LayerRun.cons (two_19_18 A h) (LayerRun.cons (two_20_4 A h) (LayerRun.cons (two_21_18 A h) (LayerRun.cons (two_22_0 A h) (LayerRun.cons (two_23_9 A h) (LayerRun.cons (two_24_13 A h) (LayerRun.cons (two_25_10 A h) (LayerRun.nil (savedLayerTwo A 18))))))))))⟩

/-- The two displayed paths have the same complete final layer. -/
theorem first_prefix_certificates :
    PrefixCertificate FixedDepthTwoBase.observer
      (observer FixedDepthTwoBase.observer FixedDepthTwoBase.observer)
      firstInput.pairs (savedLayerTwo FixedDepthTwoBase.observer 7) ∧
    PrefixCertificate FixedDepthTwoBase.observer
      (observer FixedDepthTwoBase.observer FixedDepthTwoBase.observer)
      firstAlias.pairs (savedLayerTwo FixedDepthTwoBase.observer 7) :=
  ⟨certificate_firstInput _ concrete_base_facts,
    certificate_firstAlias _ concrete_base_facts⟩

theorem second_prefix_certificates :
    PrefixCertificate FixedDepthTwoBase.observer
      (observer FixedDepthTwoBase.observer FixedDepthTwoBase.observer)
      secondInput.pairs (savedLayerTwo FixedDepthTwoBase.observer 18) ∧
    PrefixCertificate FixedDepthTwoBase.observer
      (observer FixedDepthTwoBase.observer FixedDepthTwoBase.observer)
      secondAlias.pairs (savedLayerTwo FixedDepthTwoBase.observer 18) :=
  ⟨certificate_secondInput _ concrete_base_facts,
    certificate_secondAlias _ concrete_base_facts⟩

noncomputable def depthTwo :=
  observer FixedDepthTwoBase.observer
    (observer FixedDepthTwoBase.observer FixedDepthTwoBase.observer)

/-- Equality includes exact pair count, every reached node, and the center. -/
theorem first_counted_collision :
    Counted (observation depthTwo) firstInput =
      Counted (observation depthTwo) firstAlias := by
  apply Prod.ext (by decide)
  exact observation_eq_of_certificates _ _ firstInput firstAlias _
    first_prefix_certificates.1 first_prefix_certificates.2
    (by decide) (by decide) (by decide)

theorem second_counted_collision :
    Counted (observation depthTwo) secondInput =
      Counted (observation depthTwo) secondAlias := by
  apply Prod.ext (by decide)
  exact observation_eq_of_certificates _ _ secondInput secondAlias _
    second_prefix_certificates.1 second_prefix_certificates.2
    (by decide) (by decide) (by decide)

theorem first_signature_collision :
    Counted (signature FixedDepthTwoBase.observer 2) firstInput =
      Counted (signature FixedDepthTwoBase.observer 2) firstAlias := by
  apply Prod.ext (by decide)
  exact depth_two_signature_eq_of_certificates _ firstInput firstAlias _
    first_prefix_certificates.1 first_prefix_certificates.2
    (by decide) (by decide) (by decide)

theorem second_signature_collision :
    Counted (signature FixedDepthTwoBase.observer 2) secondInput =
      Counted (signature FixedDepthTwoBase.observer 2) secondAlias := by
  apply Prod.ext (by decide)
  exact depth_two_signature_eq_of_certificates _ secondInput secondAlias _
    second_prefix_certificates.1 second_prefix_certificates.2
    (by decide) (by decide) (by decide)

/-- Every predicate factoring through this counted full observation shares
the fixed original physical obstruction. No global layer-bank closure is used. -/
theorem no_safe_counted_observer_factor
    (Q : Word → Prop) (hSeed : Q seed)
    (hClosed : OriginalClosed Q) (hSafe : OriginalSafe Q)
    (hFactor : FactorsThrough Q (Counted (observation depthTwo))) : False :=
  two_switches_impossible Q hSeed hClosed hSafe
    (hFactor firstInput firstAlias first_counted_collision).mp
    (hFactor secondInput secondAlias second_counted_collision).mp

theorem no_safe_counted_signature_factor
    (Q : Word → Prop) (hSeed : Q seed)
    (hClosed : OriginalClosed Q) (hSafe : OriginalSafe Q)
    (hFactor : FactorsThrough Q
      (Counted (signature FixedDepthTwoBase.observer 2))) : False :=
  two_switches_impossible Q hSeed hClosed hSafe
    (hFactor firstInput firstAlias first_signature_collision).mp
    (hFactor secondInput secondAlias second_signature_collision).mp

#print axioms concrete_base_facts
#print axioms first_prefix_certificates
#print axioms second_prefix_certificates
#print axioms first_counted_collision
#print axioms second_counted_collision
#print axioms first_signature_collision
#print axioms second_signature_collision
#print axioms no_safe_counted_observer_factor
#print axioms no_safe_counted_signature_factor

end P196.OriginalCountObserver.FixedDepthTwoCollisions
