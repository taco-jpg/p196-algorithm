import P196.Agent104P620Witness.PrefixInverse
import P196.Agent104P620Witness.PrefixCertificate

namespace P196.Direct196Nongrowth.NeighborSixSavedComponent
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def region : List Word :=
  [[8,14,13,6,12],[17,9,7,14,4],[8,7,17,12,9],[16,15,15,5,9],[7,13,12,11,14],[15,7,6,4,9],[6,13,13,10,14],[13,7,8,2,9],[4,11,15,10,12],[9,3,12,2,5],[18,7,4,5,11],[9,16,11,9,7],[10,6,9,1,17],[1,7,15,10,9],[2,15,11,2,0],[5,11,3,5,1],[11,2,7,10,3],[2,4,9,8,4],[4,8,18,16,9],[8,17,17,14,0],[17,15,16,9,1],[8,14,13,6,11],[17,9,7,14,3],[8,7,17,12,8],[16,15,15,5,18],[17,15,16,9,2],[6,13,13,10,13],[13,7,8,2,8],[4,11,15,10,10],[9,3,12,2,1],[18,7,4,5,2]]

def certificate : RankTree :=
  (.node 69804793 [9,3,12,2,1,9] 5 (.node 63689686 [6,13,13,10,13,14] 2 (.node 58122270 [4,8,18,16,9,16] 1 (.node 52584075 [2,4,9,8,4,17] 0 (.node 50540911 [1,7,15,10,9,18] 0 (.node 50540902 [1,7,15,10,9,9] 13 (.node 50540897 [1,7,15,10,9,4] 0 (.node 50540895 [1,7,15,10,9,2] 0 (.node 50540894 [1,7,15,10,9,1] 0 (.node 50540893 [1,7,15,10,9,0] 0 .empty .empty) .empty) (.node 50540896 [1,7,15,10,9,3] 0 .empty .empty)) (.node 50540900 [1,7,15,10,9,7] 13 (.node 50540899 [1,7,15,10,9,6] 0 (.node 50540898 [1,7,15,10,9,5] 0 .empty .empty) .empty) (.node 50540901 [1,7,15,10,9,8] 13 .empty .empty))) (.node 50540907 [1,7,15,10,9,14] 13 (.node 50540905 [1,7,15,10,9,12] 13 (.node 50540904 [1,7,15,10,9,11] 13 (.node 50540903 [1,7,15,10,9,10] 13 .empty .empty) .empty) (.node 50540906 [1,7,15,10,9,13] 13 .empty .empty)) (.node 50540909 [1,7,15,10,9,16] 13 (.node 50540908 [1,7,15,10,9,15] 13 .empty .empty) (.node 50540910 [1,7,15,10,9,17] 1 .empty .empty)))) (.node 52584066 [2,4,9,8,4,8] 5 (.node 52584062 [2,4,9,8,4,4] 5 (.node 52584060 [2,4,9,8,4,2] 0 (.node 52584059 [2,4,9,8,4,1] 0 (.node 52584058 [2,4,9,8,4,0] 0 .empty .empty) .empty) (.node 52584061 [2,4,9,8,4,3] 5 .empty .empty)) (.node 52584064 [2,4,9,8,4,6] 5 (.node 52584063 [2,4,9,8,4,5] 5 .empty .empty) (.node 52584065 [2,4,9,8,4,7] 5 .empty .empty))) (.node 52584071 [2,4,9,8,4,13] 17 (.node 52584069 [2,4,9,8,4,11] 4 (.node 52584068 [2,4,9,8,4,10] 5 (.node 52584067 [2,4,9,8,4,9] 5 .empty .empty) .empty) (.node 52584070 [2,4,9,8,4,12] 17 .empty .empty)) (.node 52584073 [2,4,9,8,4,15] 0 (.node 52584072 [2,4,9,8,4,14] 0 .empty .empty) (.node 52584074 [2,4,9,8,4,16] 0 .empty .empty))))) (.node 54029082 [2,15,11,2,0,17] 1 (.node 54029073 [2,15,11,2,0,8] 14 (.node 54029068 [2,15,11,2,0,3] 14 (.node 54029066 [2,15,11,2,0,1] 14 (.node 54029065 [2,15,11,2,0,0] 14 (.node 52584076 [2,4,9,8,4,18] 0 .empty .empty) .empty) (.node 54029067 [2,15,11,2,0,2] 14 .empty .empty)) (.node 54029071 [2,15,11,2,0,6] 14 (.node 54029070 [2,15,11,2,0,5] 14 (.node 54029069 [2,15,11,2,0,4] 14 .empty .empty) .empty) (.node 54029072 [2,15,11,2,0,7] 14 .empty .empty))) (.node 54029078 [2,15,11,2,0,13] 14 (.node 54029076 [2,15,11,2,0,11] 14 (.node 54029075 [2,15,11,2,0,10] 14 (.node 54029074 [2,15,11,2,0,9] 14 .empty .empty) .empty) (.node 54029077 [2,15,11,2,0,12] 14 .empty .empty)) (.node 54029080 [2,15,11,2,0,15] 2 (.node 54029079 [2,15,11,2,0,14] 14 .empty .empty) (.node 54029081 [2,15,11,2,0,16] 2 .empty .empty)))) (.node 58122261 [4,8,18,16,9,7] 18 (.node 58122257 [4,8,18,16,9,3] 5 (.node 58122255 [4,8,18,16,9,1] 6 (.node 58122254 [4,8,18,16,9,0] 6 (.node 54029083 [2,15,11,2,0,18] 1 .empty .empty) .empty) (.node 58122256 [4,8,18,16,9,2] 5 .empty .empty)) (.node 58122259 [4,8,18,16,9,5] 18 (.node 58122258 [4,8,18,16,9,4] 18 .empty .empty) (.node 58122260 [4,8,18,16,9,6] 18 .empty .empty))) (.node 58122266 [4,8,18,16,9,12] 1 (.node 58122264 [4,8,18,16,9,10] 1 (.node 58122263 [4,8,18,16,9,9] 6 (.node 58122262 [4,8,18,16,9,8] 1 .empty .empty) .empty) (.node 58122265 [4,8,18,16,9,11] 1 .empty .empty)) (.node 58122268 [4,8,18,16,9,14] 1 (.node 58122267 [4,8,18,16,9,13] 1 .empty .empty) (.node 58122269 [4,8,18,16,9,15] 1 .empty .empty)))))) (.node 58490546 [4,11,15,10,12,15] 0 (.node 58490509 [4,11,15,10,10,16] 8 (.node 58490500 [4,11,15,10,10,7] 0 (.node 58490495 [4,11,15,10,10,2] 0 (.node 58490493 [4,11,15,10,10,0] 0 (.node 58122272 [4,8,18,16,9,18] 0 (.node 58122271 [4,8,18,16,9,17] 1 .empty .empty) .empty) (.node 58490494 [4,11,15,10,10,1] 0 .empty .empty)) (.node 58490498 [4,11,15,10,10,5] 0 (.node 58490497 [4,11,15,10,10,4] 0 (.node 58490496 [4,11,15,10,10,3] 0 .empty .empty) .empty) (.node 58490499 [4,11,15,10,10,6] 0 .empty .empty))) (.node 58490505 [4,11,15,10,10,12] 4 (.node 58490503 [4,11,15,10,10,10] 4 (.node 58490502 [4,11,15,10,10,9] 4 (.node 58490501 [4,11,15,10,10,8] 3 .empty .empty) .empty) (.node 58490504 [4,11,15,10,10,11] 4 .empty .empty)) (.node 58490507 [4,11,15,10,10,14] 4 (.node 58490506 [4,11,15,10,10,13] 4 .empty .empty) (.node 58490508 [4,11,15,10,10,15] 4 .empty .empty)))) (.node 58490537 [4,11,15,10,12,6] 8 (.node 58490533 [4,11,15,10,12,2] 4 (.node 58490531 [4,11,15,10,12,0] 4 (.node 58490511 [4,11,15,10,10,18] 4 (.node 58490510 [4,11,15,10,10,17] 8 .empty .empty) .empty) (.node 58490532 [4,11,15,10,12,1] 4 .empty .empty)) (.node 58490535 [4,11,15,10,12,4] 4 (.node 58490534 [4,11,15,10,12,3] 4 .empty .empty) (.node 58490536 [4,11,15,10,12,5] 8 .empty .empty))) (.node 58490542 [4,11,15,10,12,11] 0 (.node 58490540 [4,11,15,10,12,9] 8 (.node 58490539 [4,11,15,10,12,8] 8 (.node 58490538 [4,11,15,10,12,7] 8 .empty .empty) .empty) (.node 58490541 [4,11,15,10,12,10] 0 .empty .empty)) (.node 58490544 [4,11,15,10,12,13] 0 (.node 58490543 [4,11,15,10,12,12] 0 .empty .empty) (.node 58490545 [4,11,15,10,12,14] 0 .empty .empty))))) (.node 60882323 [5,11,3,5,1,15] 2 (.node 60882314 [5,11,3,5,1,6] 15 (.node 60882309 [5,11,3,5,1,1] 15 (.node 58490549 [4,11,15,10,12,18] 0 (.node 58490548 [4,11,15,10,12,17] 0 (.node 58490547 [4,11,15,10,12,16] 0 .empty .empty) .empty) (.node 60882308 [5,11,3,5,1,0] 15 .empty .empty)) (.node 60882312 [5,11,3,5,1,4] 15 (.node 60882311 [5,11,3,5,1,3] 15 (.node 60882310 [5,11,3,5,1,2] 15 .empty .empty) .empty) (.node 60882313 [5,11,3,5,1,5] 15 .empty .empty))) (.node 60882319 [5,11,3,5,1,11] 3 (.node 60882317 [5,11,3,5,1,9] 15 (.node 60882316 [5,11,3,5,1,8] 15 (.node 60882315 [5,11,3,5,1,7] 15 .empty .empty) .empty) (.node 60882318 [5,11,3,5,1,10] 3 .empty .empty)) (.node 60882321 [5,11,3,5,1,13] 3 (.node 60882320 [5,11,3,5,1,12] 3 .empty .empty) (.node 60882322 [5,11,3,5,1,14] 2 .empty .empty)))) (.node 63689677 [6,13,13,10,13,5] 0 (.node 63689673 [6,13,13,10,13,1] 0 (.node 60882326 [5,11,3,5,1,18] 0 (.node 60882325 [5,11,3,5,1,17] 2 (.node 60882324 [5,11,3,5,1,16] 2 .empty .empty) .empty) (.node 63689672 [6,13,13,10,13,0] 0 .empty .empty)) (.node 63689675 [6,13,13,10,13,3] 0 (.node 63689674 [6,13,13,10,13,2] 0 .empty .empty) (.node 63689676 [6,13,13,10,13,4] 0 .empty .empty))) (.node 63689682 [6,13,13,10,13,10] 2 (.node 63689680 [6,13,13,10,13,8] 0 (.node 63689679 [6,13,13,10,13,7] 0 (.node 63689678 [6,13,13,10,13,6] 0 .empty .empty) .empty) (.node 63689681 [6,13,13,10,13,9] 1 .empty .empty)) (.node 63689684 [6,13,13,10,13,12] 2 (.node 63689683 [6,13,13,10,13,11] 2 .empty .empty) (.node 63689685 [6,13,13,10,13,13] 2 .empty .empty))))))) (.node 67888038 [8,7,17,12,9,12] 6 (.node 66159305 [7,13,12,11,14,13] 4 (.node 63689705 [6,13,13,10,14,14] 0 (.node 63689696 [6,13,13,10,14,5] 2 (.node 63689691 [6,13,13,10,14,0] 2 (.node 63689689 [6,13,13,10,13,17] 2 (.node 63689688 [6,13,13,10,13,16] 2 (.node 63689687 [6,13,13,10,13,15] 2 .empty .empty) .empty) (.node 63689690 [6,13,13,10,13,18] 6 .empty .empty)) (.node 63689694 [6,13,13,10,14,3] 2 (.node 63689693 [6,13,13,10,14,2] 2 (.node 63689692 [6,13,13,10,14,1] 2 .empty .empty) .empty) (.node 63689695 [6,13,13,10,14,4] 2 .empty .empty))) (.node 63689701 [6,13,13,10,14,10] 0 (.node 63689699 [6,13,13,10,14,8] 6 (.node 63689698 [6,13,13,10,14,7] 6 (.node 63689697 [6,13,13,10,14,6] 2 .empty .empty) .empty) (.node 63689700 [6,13,13,10,14,9] 6 .empty .empty)) (.node 63689703 [6,13,13,10,14,12] 0 (.node 63689702 [6,13,13,10,14,11] 0 .empty .empty) (.node 63689704 [6,13,13,10,14,13] 0 .empty .empty)))) (.node 66159296 [7,13,12,11,14,4] 0 (.node 66159292 [7,13,12,11,14,0] 0 (.node 63689708 [6,13,13,10,14,17] 0 (.node 63689707 [6,13,13,10,14,16] 0 (.node 63689706 [6,13,13,10,14,15] 0 .empty .empty) .empty) (.node 63689709 [6,13,13,10,14,18] 0 .empty .empty)) (.node 66159294 [7,13,12,11,14,2] 0 (.node 66159293 [7,13,12,11,14,1] 0 .empty .empty) (.node 66159295 [7,13,12,11,14,3] 0 .empty .empty))) (.node 66159301 [7,13,12,11,14,9] 4 (.node 66159299 [7,13,12,11,14,7] 0 (.node 66159298 [7,13,12,11,14,6] 0 (.node 66159297 [7,13,12,11,14,5] 0 .empty .empty) .empty) (.node 66159300 [7,13,12,11,14,8] 4 .empty .empty)) (.node 66159303 [7,13,12,11,14,11] 4 (.node 66159302 [7,13,12,11,14,10] 4 .empty .empty) (.node 66159304 [7,13,12,11,14,12] 4 .empty .empty))))) (.node 67888020 [8,7,17,12,8,13] 2 (.node 67888011 [8,7,17,12,8,4] 6 (.node 66159310 [7,13,12,11,14,18] 8 (.node 66159308 [7,13,12,11,14,16] 4 (.node 66159307 [7,13,12,11,14,15] 4 (.node 66159306 [7,13,12,11,14,14] 4 .empty .empty) .empty) (.node 66159309 [7,13,12,11,14,17] 2 .empty .empty)) (.node 67888009 [8,7,17,12,8,2] 0 (.node 67888008 [8,7,17,12,8,1] 0 (.node 67888007 [8,7,17,12,8,0] 0 .empty .empty) .empty) (.node 67888010 [8,7,17,12,8,3] 6 .empty .empty))) (.node 67888016 [8,7,17,12,8,9] 2 (.node 67888014 [8,7,17,12,8,7] 6 (.node 67888013 [8,7,17,12,8,6] 6 (.node 67888012 [8,7,17,12,8,5] 6 .empty .empty) .empty) (.node 67888015 [8,7,17,12,8,8] 2 .empty .empty)) (.node 67888018 [8,7,17,12,8,11] 2 (.node 67888017 [8,7,17,12,8,10] 2 .empty .empty) (.node 67888019 [8,7,17,12,8,12] 2 .empty .empty)))) (.node 67888029 [8,7,17,12,9,3] 0 (.node 67888025 [8,7,17,12,8,18] 0 (.node 67888023 [8,7,17,12,8,16] 0 (.node 67888022 [8,7,17,12,8,15] 0 (.node 67888021 [8,7,17,12,8,14] 0 .empty .empty) .empty) (.node 67888024 [8,7,17,12,8,17] 0 .empty .empty)) (.node 67888027 [8,7,17,12,9,1] 0 (.node 67888026 [8,7,17,12,9,0] 0 .empty .empty) (.node 67888028 [8,7,17,12,9,2] 0 .empty .empty))) (.node 67888034 [8,7,17,12,9,8] 6 (.node 67888032 [8,7,17,12,9,6] 6 (.node 67888031 [8,7,17,12,9,5] 6 (.node 67888030 [8,7,17,12,9,4] 1 .empty .empty) .empty) (.node 67888033 [8,7,17,12,9,7] 6 .empty .empty)) (.node 67888036 [8,7,17,12,9,10] 6 (.node 67888035 [8,7,17,12,9,9] 6 .empty .empty) (.node 67888037 [8,7,17,12,9,11] 6 .empty .empty)))))) (.node 68770739 [8,14,13,6,12,11] 4 (.node 68770721 [8,14,13,6,11,12] 0 (.node 68770712 [8,14,13,6,11,3] 4 (.node 67888043 [8,7,17,12,9,17] 0 (.node 67888041 [8,7,17,12,9,15] 0 (.node 67888040 [8,7,17,12,9,14] 6 (.node 67888039 [8,7,17,12,9,13] 6 .empty .empty) .empty) (.node 67888042 [8,7,17,12,9,16] 0 .empty .empty)) (.node 68770710 [8,14,13,6,11,1] 9 (.node 68770709 [8,14,13,6,11,0] 0 (.node 67888044 [8,7,17,12,9,18] 0 .empty .empty) .empty) (.node 68770711 [8,14,13,6,11,2] 9 .empty .empty))) (.node 68770717 [8,14,13,6,11,8] 4 (.node 68770715 [8,14,13,6,11,6] 4 (.node 68770714 [8,14,13,6,11,5] 4 (.node 68770713 [8,14,13,6,11,4] 4 .empty .empty) .empty) (.node 68770716 [8,14,13,6,11,7] 4 .empty .empty)) (.node 68770719 [8,14,13,6,11,10] 4 (.node 68770718 [8,14,13,6,11,9] 4 .empty .empty) (.node 68770720 [8,14,13,6,11,11] 4 .empty .empty)))) (.node 68770730 [8,14,13,6,12,2] 4 (.node 68770726 [8,14,13,6,11,17] 0 (.node 68770724 [8,14,13,6,11,15] 0 (.node 68770723 [8,14,13,6,11,14] 0 (.node 68770722 [8,14,13,6,11,13] 0 .empty .empty) .empty) (.node 68770725 [8,14,13,6,11,16] 0 .empty .empty)) (.node 68770728 [8,14,13,6,12,0] 0 (.node 68770727 [8,14,13,6,11,18] 0 .empty .empty) (.node 68770729 [8,14,13,6,12,1] 0 .empty .empty))) (.node 68770735 [8,14,13,6,12,7] 4 (.node 68770733 [8,14,13,6,12,5] 4 (.node 68770732 [8,14,13,6,12,4] 4 (.node 68770731 [8,14,13,6,12,3] 4 .empty .empty) .empty) (.node 68770734 [8,14,13,6,12,6] 4 .empty .empty)) (.node 68770737 [8,14,13,6,12,9] 4 (.node 68770736 [8,14,13,6,12,8] 4 .empty .empty) (.node 68770738 [8,14,13,6,12,10] 4 .empty .empty))))) (.node 69191797 [8,17,17,14,0,10] 2 (.node 69191788 [8,17,17,14,0,1] 2 (.node 68770744 [8,14,13,6,12,16] 0 (.node 68770742 [8,14,13,6,12,14] 0 (.node 68770741 [8,14,13,6,12,13] 0 (.node 68770740 [8,14,13,6,12,12] 4 .empty .empty) .empty) (.node 68770743 [8,14,13,6,12,15] 0 .empty .empty)) (.node 68770746 [8,14,13,6,12,18] 0 (.node 68770745 [8,14,13,6,12,17] 0 .empty .empty) (.node 69191787 [8,17,17,14,0,0] 7 .empty .empty))) (.node 69191793 [8,17,17,14,0,6] 2 (.node 69191791 [8,17,17,14,0,4] 2 (.node 69191790 [8,17,17,14,0,3] 2 (.node 69191789 [8,17,17,14,0,2] 2 .empty .empty) .empty) (.node 69191792 [8,17,17,14,0,5] 2 .empty .empty)) (.node 69191795 [8,17,17,14,0,8] 2 (.node 69191794 [8,17,17,14,0,7] 2 .empty .empty) (.node 69191796 [8,17,17,14,0,9] 2 .empty .empty)))) (.node 69804784 [9,3,12,2,1,0] 0 (.node 69191802 [8,17,17,14,0,15] 2 (.node 69191800 [8,17,17,14,0,13] 2 (.node 69191799 [8,17,17,14,0,12] 2 (.node 69191798 [8,17,17,14,0,11] 2 .empty .empty) .empty) (.node 69191801 [8,17,17,14,0,14] 2 .empty .empty)) (.node 69191804 [8,17,17,14,0,17] 1 (.node 69191803 [8,17,17,14,0,16] 2 .empty .empty) (.node 69191805 [8,17,17,14,0,18] 1 .empty .empty))) (.node 69804789 [9,3,12,2,1,5] 1 (.node 69804787 [9,3,12,2,1,3] 1 (.node 69804786 [9,3,12,2,1,2] 1 (.node 69804785 [9,3,12,2,1,1] 1 .empty .empty) .empty) (.node 69804788 [9,3,12,2,1,4] 1 .empty .empty)) (.node 69804791 [9,3,12,2,1,7] 1 (.node 69804790 [9,3,12,2,1,6] 1 .empty .empty) (.node 69804792 [9,3,12,2,1,8] 1 .empty .empty)))))))) (.node 88723146 [16,15,15,5,9,5] 1 (.node 74595299 [11,2,7,10,3,7] 4 (.node 71494747 [9,16,11,9,7,8] 11 (.node 69804869 [9,3,12,2,5,9] 9 (.node 69804860 [9,3,12,2,5,0] 0 (.node 69804798 [9,3,12,2,1,14] 1 (.node 69804796 [9,3,12,2,1,12] 1 (.node 69804795 [9,3,12,2,1,11] 1 (.node 69804794 [9,3,12,2,1,10] 1 .empty .empty) .empty) (.node 69804797 [9,3,12,2,1,13] 1 .empty .empty)) (.node 69804801 [9,3,12,2,1,17] 4 (.node 69804800 [9,3,12,2,1,16] 1 (.node 69804799 [9,3,12,2,1,15] 1 .empty .empty) .empty) (.node 69804802 [9,3,12,2,1,18] 4 .empty .empty))) (.node 69804865 [9,3,12,2,5,5] 5 (.node 69804863 [9,3,12,2,5,3] 5 (.node 69804862 [9,3,12,2,5,2] 5 (.node 69804861 [9,3,12,2,5,1] 5 .empty .empty) .empty) (.node 69804864 [9,3,12,2,5,4] 5 .empty .empty)) (.node 69804867 [9,3,12,2,5,7] 5 (.node 69804866 [9,3,12,2,5,6] 5 .empty .empty) (.node 69804868 [9,3,12,2,5,8] 5 .empty .empty)))) (.node 69804878 [9,3,12,2,5,18] 9 (.node 69804874 [9,3,12,2,5,14] 9 (.node 69804872 [9,3,12,2,5,12] 9 (.node 69804871 [9,3,12,2,5,11] 9 (.node 69804870 [9,3,12,2,5,10] 5 .empty .empty) .empty) (.node 69804873 [9,3,12,2,5,13] 9 .empty .empty)) (.node 69804876 [9,3,12,2,5,16] 9 (.node 69804875 [9,3,12,2,5,15] 9 .empty .empty) (.node 69804877 [9,3,12,2,5,17] 9 .empty .empty))) (.node 71494743 [9,16,11,9,7,4] 11 (.node 71494741 [9,16,11,9,7,2] 11 (.node 71494740 [9,16,11,9,7,1] 11 (.node 71494739 [9,16,11,9,7,0] 0 .empty .empty) .empty) (.node 71494742 [9,16,11,9,7,3] 11 .empty .empty)) (.node 71494745 [9,16,11,9,7,6] 11 (.node 71494744 [9,16,11,9,7,5] 11 .empty .empty) (.node 71494746 [9,16,11,9,7,7] 11 .empty .empty))))) (.node 72651220 [10,6,9,1,17,8] 12 (.node 71494757 [9,16,11,9,7,18] 0 (.node 71494752 [9,16,11,9,7,13] 0 (.node 71494750 [9,16,11,9,7,11] 7 (.node 71494749 [9,16,11,9,7,10] 11 (.node 71494748 [9,16,11,9,7,9] 11 .empty .empty) .empty) (.node 71494751 [9,16,11,9,7,12] 3 .empty .empty)) (.node 71494755 [9,16,11,9,7,16] 0 (.node 71494754 [9,16,11,9,7,15] 0 (.node 71494753 [9,16,11,9,7,14] 0 .empty .empty) .empty) (.node 71494756 [9,16,11,9,7,17] 0 .empty .empty))) (.node 72651216 [10,6,9,1,17,4] 0 (.node 72651214 [10,6,9,1,17,2] 0 (.node 72651213 [10,6,9,1,17,1] 0 (.node 72651212 [10,6,9,1,17,0] 0 .empty .empty) .empty) (.node 72651215 [10,6,9,1,17,3] 0 .empty .empty)) (.node 72651218 [10,6,9,1,17,6] 0 (.node 72651217 [10,6,9,1,17,5] 0 .empty .empty) (.node 72651219 [10,6,9,1,17,7] 1 .empty .empty)))) (.node 72651229 [10,6,9,1,17,17] 12 (.node 72651225 [10,6,9,1,17,13] 12 (.node 72651223 [10,6,9,1,17,11] 12 (.node 72651222 [10,6,9,1,17,10] 12 (.node 72651221 [10,6,9,1,17,9] 12 .empty .empty) .empty) (.node 72651224 [10,6,9,1,17,12] 12 .empty .empty)) (.node 72651227 [10,6,9,1,17,15] 12 (.node 72651226 [10,6,9,1,17,14] 12 .empty .empty) (.node 72651228 [10,6,9,1,17,16] 12 .empty .empty))) (.node 74595295 [11,2,7,10,3,3] 4 (.node 74595293 [11,2,7,10,3,1] 4 (.node 74595292 [11,2,7,10,3,0] 4 (.node 72651230 [10,6,9,1,17,18] 0 .empty .empty) .empty) (.node 74595294 [11,2,7,10,3,2] 4 .empty .empty)) (.node 74595297 [11,2,7,10,3,5] 4 (.node 74595296 [11,2,7,10,3,4] 4 .empty .empty) (.node 74595298 [11,2,7,10,3,6] 4 .empty .empty)))))) (.node 80203186 [13,7,8,2,9,6] 3 (.node 80203168 [13,7,8,2,8,7] 3 (.node 74595309 [11,2,7,10,3,17] 1 (.node 74595304 [11,2,7,10,3,12] 3 (.node 74595302 [11,2,7,10,3,10] 3 (.node 74595301 [11,2,7,10,3,9] 16 (.node 74595300 [11,2,7,10,3,8] 3 .empty .empty) .empty) (.node 74595303 [11,2,7,10,3,11] 3 .empty .empty)) (.node 74595307 [11,2,7,10,3,15] 3 (.node 74595306 [11,2,7,10,3,14] 3 (.node 74595305 [11,2,7,10,3,13] 3 .empty .empty) .empty) (.node 74595308 [11,2,7,10,3,16] 1 .empty .empty))) (.node 80203164 [13,7,8,2,8,3] 3 (.node 80203162 [13,7,8,2,8,1] 3 (.node 80203161 [13,7,8,2,8,0] 2 (.node 74595310 [11,2,7,10,3,18] 0 .empty .empty) .empty) (.node 80203163 [13,7,8,2,8,2] 3 .empty .empty)) (.node 80203166 [13,7,8,2,8,5] 3 (.node 80203165 [13,7,8,2,8,4] 3 .empty .empty) (.node 80203167 [13,7,8,2,8,6] 3 .empty .empty)))) (.node 80203177 [13,7,8,2,8,16] 3 (.node 80203173 [13,7,8,2,8,12] 3 (.node 80203171 [13,7,8,2,8,10] 3 (.node 80203170 [13,7,8,2,8,9] 3 (.node 80203169 [13,7,8,2,8,8] 3 .empty .empty) .empty) (.node 80203172 [13,7,8,2,8,11] 3 .empty .empty)) (.node 80203175 [13,7,8,2,8,14] 3 (.node 80203174 [13,7,8,2,8,13] 3 .empty .empty) (.node 80203176 [13,7,8,2,8,15] 3 .empty .empty))) (.node 80203182 [13,7,8,2,9,2] 3 (.node 80203180 [13,7,8,2,9,0] 0 (.node 80203179 [13,7,8,2,8,18] 7 (.node 80203178 [13,7,8,2,8,17] 7 .empty .empty) .empty) (.node 80203181 [13,7,8,2,9,1] 3 .empty .empty)) (.node 80203184 [13,7,8,2,9,4] 3 (.node 80203183 [13,7,8,2,9,3] 3 .empty .empty) (.node 80203185 [13,7,8,2,9,5] 3 .empty .empty))))) (.node 85142388 [15,7,6,4,9,6] 1 (.node 80203196 [13,7,8,2,9,16] 7 (.node 80203191 [13,7,8,2,9,11] 3 (.node 80203189 [13,7,8,2,9,9] 7 (.node 80203188 [13,7,8,2,9,8] 3 (.node 80203187 [13,7,8,2,9,7] 3 .empty .empty) .empty) (.node 80203190 [13,7,8,2,9,10] 3 .empty .empty)) (.node 80203194 [13,7,8,2,9,14] 3 (.node 80203193 [13,7,8,2,9,13] 3 (.node 80203192 [13,7,8,2,9,12] 3 .empty .empty) .empty) (.node 80203195 [13,7,8,2,9,15] 7 .empty .empty))) (.node 85142384 [15,7,6,4,9,2] 1 (.node 85142382 [15,7,6,4,9,0] 0 (.node 80203198 [13,7,8,2,9,18] 7 (.node 80203197 [13,7,8,2,9,17] 7 .empty .empty) .empty) (.node 85142383 [15,7,6,4,9,1] 1 .empty .empty)) (.node 85142386 [15,7,6,4,9,4] 1 (.node 85142385 [15,7,6,4,9,3] 1 .empty .empty) (.node 85142387 [15,7,6,4,9,5] 1 .empty .empty)))) (.node 85142397 [15,7,6,4,9,15] 1 (.node 85142393 [15,7,6,4,9,11] 1 (.node 85142391 [15,7,6,4,9,9] 5 (.node 85142390 [15,7,6,4,9,8] 1 (.node 85142389 [15,7,6,4,9,7] 1 .empty .empty) .empty) (.node 85142392 [15,7,6,4,9,10] 1 .empty .empty)) (.node 85142395 [15,7,6,4,9,13] 1 (.node 85142394 [15,7,6,4,9,12] 1 .empty .empty) (.node 85142396 [15,7,6,4,9,14] 1 .empty .empty))) (.node 88723142 [16,15,15,5,9,1] 1 (.node 85142400 [15,7,6,4,9,18] 5 (.node 85142399 [15,7,6,4,9,17] 5 (.node 85142398 [15,7,6,4,9,16] 1 .empty .empty) .empty) (.node 88723141 [16,15,15,5,9,0] 0 .empty .empty)) (.node 88723144 [16,15,15,5,9,3] 1 (.node 88723143 [16,15,15,5,9,2] 1 .empty .empty) (.node 88723145 [16,15,15,5,9,4] 1 .empty .empty))))))) (.node 91207394 [17,15,16,9,1,3] 3 (.node 90365581 [17,9,7,14,3,4] 5 (.node 88723317 [16,15,15,5,18,5] 3 (.node 88723156 [16,15,15,5,9,15] 7 (.node 88723151 [16,15,15,5,9,10] 2 (.node 88723149 [16,15,15,5,9,8] 1 (.node 88723148 [16,15,15,5,9,7] 1 (.node 88723147 [16,15,15,5,9,6] 1 .empty .empty) .empty) (.node 88723150 [16,15,15,5,9,9] 7 .empty .empty)) (.node 88723154 [16,15,15,5,9,13] 7 (.node 88723153 [16,15,15,5,9,12] 7 (.node 88723152 [16,15,15,5,9,11] 7 .empty .empty) .empty) (.node 88723155 [16,15,15,5,9,14] 7 .empty .empty))) (.node 88723313 [16,15,15,5,18,1] 3 (.node 88723159 [16,15,15,5,9,18] 7 (.node 88723158 [16,15,15,5,9,17] 7 (.node 88723157 [16,15,15,5,9,16] 7 .empty .empty) .empty) (.node 88723312 [16,15,15,5,18,0] 3 .empty .empty)) (.node 88723315 [16,15,15,5,18,3] 3 (.node 88723314 [16,15,15,5,18,2] 3 .empty .empty) (.node 88723316 [16,15,15,5,18,4] 3 .empty .empty)))) (.node 88723326 [16,15,15,5,18,14] 1 (.node 88723322 [16,15,15,5,18,10] 1 (.node 88723320 [16,15,15,5,18,8] 1 (.node 88723319 [16,15,15,5,18,7] 3 (.node 88723318 [16,15,15,5,18,6] 3 .empty .empty) .empty) (.node 88723321 [16,15,15,5,18,9] 3 .empty .empty)) (.node 88723324 [16,15,15,5,18,12] 1 (.node 88723323 [16,15,15,5,18,11] 1 .empty .empty) (.node 88723325 [16,15,15,5,18,13] 1 .empty .empty))) (.node 90365577 [17,9,7,14,3,0] 5 (.node 88723329 [16,15,15,5,18,17] 1 (.node 88723328 [16,15,15,5,18,16] 1 (.node 88723327 [16,15,15,5,18,15] 1 .empty .empty) .empty) (.node 88723330 [16,15,15,5,18,18] 0 .empty .empty)) (.node 90365579 [17,9,7,14,3,2] 5 (.node 90365578 [17,9,7,14,3,1] 5 .empty .empty) (.node 90365580 [17,9,7,14,3,3] 5 .empty .empty))))) (.node 90365600 [17,9,7,14,4,4] 1 (.node 90365591 [17,9,7,14,3,14] 1 (.node 90365586 [17,9,7,14,3,9] 1 (.node 90365584 [17,9,7,14,3,7] 1 (.node 90365583 [17,9,7,14,3,6] 1 (.node 90365582 [17,9,7,14,3,5] 1 .empty .empty) .empty) (.node 90365585 [17,9,7,14,3,8] 1 .empty .empty)) (.node 90365589 [17,9,7,14,3,12] 1 (.node 90365588 [17,9,7,14,3,11] 1 (.node 90365587 [17,9,7,14,3,10] 1 .empty .empty) .empty) (.node 90365590 [17,9,7,14,3,13] 1 .empty .empty))) (.node 90365596 [17,9,7,14,4,0] 0 (.node 90365594 [17,9,7,14,3,17] 1 (.node 90365593 [17,9,7,14,3,16] 1 (.node 90365592 [17,9,7,14,3,15] 1 .empty .empty) .empty) (.node 90365595 [17,9,7,14,3,18] 1 .empty .empty)) (.node 90365598 [17,9,7,14,4,2] 1 (.node 90365597 [17,9,7,14,4,1] 1 .empty .empty) (.node 90365599 [17,9,7,14,4,3] 1 .empty .empty)))) (.node 90365609 [17,9,7,14,4,13] 5 (.node 90365605 [17,9,7,14,4,9] 5 (.node 90365603 [17,9,7,14,4,7] 5 (.node 90365602 [17,9,7,14,4,6] 5 (.node 90365601 [17,9,7,14,4,5] 5 .empty .empty) .empty) (.node 90365604 [17,9,7,14,4,8] 5 .empty .empty)) (.node 90365607 [17,9,7,14,4,11] 5 (.node 90365606 [17,9,7,14,4,10] 5 .empty .empty) (.node 90365608 [17,9,7,14,4,12] 5 .empty .empty))) (.node 90365614 [17,9,7,14,4,18] 5 (.node 90365612 [17,9,7,14,4,16] 5 (.node 90365611 [17,9,7,14,4,15] 5 (.node 90365610 [17,9,7,14,4,14] 5 .empty .empty) .empty) (.node 90365613 [17,9,7,14,4,17] 5 .empty .empty)) (.node 91207392 [17,15,16,9,1,1] 8 (.node 91207391 [17,15,16,9,1,0] 8 .empty .empty) (.node 91207393 [17,15,16,9,1,2] 3 .empty .empty)))))) (.node 92557191 [18,7,4,5,2,2] 2 (.node 91207413 [17,15,16,9,2,3] 3 (.node 91207404 [17,15,16,9,1,13] 3 (.node 91207399 [17,15,16,9,1,8] 3 (.node 91207397 [17,15,16,9,1,6] 3 (.node 91207396 [17,15,16,9,1,5] 3 (.node 91207395 [17,15,16,9,1,4] 3 .empty .empty) .empty) (.node 91207398 [17,15,16,9,1,7] 3 .empty .empty)) (.node 91207402 [17,15,16,9,1,11] 3 (.node 91207401 [17,15,16,9,1,10] 3 (.node 91207400 [17,15,16,9,1,9] 3 .empty .empty) .empty) (.node 91207403 [17,15,16,9,1,12] 3 .empty .empty))) (.node 91207409 [17,15,16,9,1,18] 3 (.node 91207407 [17,15,16,9,1,16] 3 (.node 91207406 [17,15,16,9,1,15] 3 (.node 91207405 [17,15,16,9,1,14] 3 .empty .empty) .empty) (.node 91207408 [17,15,16,9,1,17] 3 .empty .empty)) (.node 91207411 [17,15,16,9,2,1] 3 (.node 91207410 [17,15,16,9,2,0] 3 .empty .empty) (.node 91207412 [17,15,16,9,2,2] 3 .empty .empty)))) (.node 91207422 [17,15,16,9,2,12] 3 (.node 91207418 [17,15,16,9,2,8] 3 (.node 91207416 [17,15,16,9,2,6] 3 (.node 91207415 [17,15,16,9,2,5] 3 (.node 91207414 [17,15,16,9,2,4] 3 .empty .empty) .empty) (.node 91207417 [17,15,16,9,2,7] 3 .empty .empty)) (.node 91207420 [17,15,16,9,2,10] 3 (.node 91207419 [17,15,16,9,2,9] 3 .empty .empty) (.node 91207421 [17,15,16,9,2,11] 3 .empty .empty))) (.node 91207427 [17,15,16,9,2,17] 2 (.node 91207425 [17,15,16,9,2,15] 2 (.node 91207424 [17,15,16,9,2,14] 2 (.node 91207423 [17,15,16,9,2,13] 3 .empty .empty) .empty) (.node 91207426 [17,15,16,9,2,16] 2 .empty .empty)) (.node 92557189 [18,7,4,5,2,0] 1 (.node 91207428 [17,15,16,9,2,18] 0 .empty .empty) (.node 92557190 [18,7,4,5,2,1] 1 .empty .empty))))) (.node 92557361 [18,7,4,5,11,1] 6 (.node 92557200 [18,7,4,5,2,11] 2 (.node 92557196 [18,7,4,5,2,7] 2 (.node 92557194 [18,7,4,5,2,5] 2 (.node 92557193 [18,7,4,5,2,4] 2 (.node 92557192 [18,7,4,5,2,3] 2 .empty .empty) .empty) (.node 92557195 [18,7,4,5,2,6] 2 .empty .empty)) (.node 92557198 [18,7,4,5,2,9] 2 (.node 92557197 [18,7,4,5,2,8] 2 .empty .empty) (.node 92557199 [18,7,4,5,2,10] 2 .empty .empty))) (.node 92557205 [18,7,4,5,2,16] 2 (.node 92557203 [18,7,4,5,2,14] 2 (.node 92557202 [18,7,4,5,2,13] 2 (.node 92557201 [18,7,4,5,2,12] 2 .empty .empty) .empty) (.node 92557204 [18,7,4,5,2,15] 2 .empty .empty)) (.node 92557207 [18,7,4,5,2,18] 6 (.node 92557206 [18,7,4,5,2,17] 2 .empty .empty) (.node 92557360 [18,7,4,5,11,0] 6 .empty .empty)))) (.node 92557370 [18,7,4,5,11,10] 10 (.node 92557366 [18,7,4,5,11,6] 10 (.node 92557364 [18,7,4,5,11,4] 10 (.node 92557363 [18,7,4,5,11,3] 10 (.node 92557362 [18,7,4,5,11,2] 10 .empty .empty) .empty) (.node 92557365 [18,7,4,5,11,5] 10 .empty .empty)) (.node 92557368 [18,7,4,5,11,8] 10 (.node 92557367 [18,7,4,5,11,7] 10 .empty .empty) (.node 92557369 [18,7,4,5,11,9] 10 .empty .empty))) (.node 92557375 [18,7,4,5,11,15] 10 (.node 92557373 [18,7,4,5,11,13] 10 (.node 92557372 [18,7,4,5,11,12] 10 (.node 92557371 [18,7,4,5,11,11] 10 .empty .empty) .empty) (.node 92557374 [18,7,4,5,11,14] 10 .empty .empty)) (.node 92557377 [18,7,4,5,11,17] 10 (.node 92557376 [18,7,4,5,11,16] 10 .empty .empty) (.node 92557378 [18,7,4,5,11,18] 0 .empty .empty)))))))))

def restrictedPred (p : Word) : List Word :=
  (prefixPredecessors p).filter (fun q => decide (q.take 5 ∈ region))

def RegionEdge (p q : Word) : Prop :=
  q ∈ prefixPredecessors p ∧ q.take 5 ∈ region

private theorem row_000 :
    checkRow certificate restrictedPred [1,7,15,10,9,0] 0 = true := by
  decide

private theorem row_001 :
    checkRow certificate restrictedPred [1,7,15,10,9,1] 0 = true := by
  decide

private theorem row_002 :
    checkRow certificate restrictedPred [1,7,15,10,9,2] 0 = true := by
  decide

private theorem row_003 :
    checkRow certificate restrictedPred [1,7,15,10,9,3] 0 = true := by
  decide

private theorem row_004 :
    checkRow certificate restrictedPred [1,7,15,10,9,4] 0 = true := by
  decide

private theorem row_005 :
    checkRow certificate restrictedPred [1,7,15,10,9,5] 0 = true := by
  decide

private theorem row_006 :
    checkRow certificate restrictedPred [1,7,15,10,9,6] 0 = true := by
  decide

private theorem row_007 :
    checkRow certificate restrictedPred [1,7,15,10,9,7] 13 = true := by
  decide

private theorem row_008 :
    checkRow certificate restrictedPred [1,7,15,10,9,8] 13 = true := by
  decide

private theorem row_009 :
    checkRow certificate restrictedPred [1,7,15,10,9,9] 13 = true := by
  decide

private theorem row_010 :
    checkRow certificate restrictedPred [1,7,15,10,9,10] 13 = true := by
  decide

private theorem row_011 :
    checkRow certificate restrictedPred [1,7,15,10,9,11] 13 = true := by
  decide

private theorem row_012 :
    checkRow certificate restrictedPred [1,7,15,10,9,12] 13 = true := by
  decide

private theorem row_013 :
    checkRow certificate restrictedPred [1,7,15,10,9,13] 13 = true := by
  decide

private theorem row_014 :
    checkRow certificate restrictedPred [1,7,15,10,9,14] 13 = true := by
  decide

private theorem row_015 :
    checkRow certificate restrictedPred [1,7,15,10,9,15] 13 = true := by
  decide

private theorem row_016 :
    checkRow certificate restrictedPred [1,7,15,10,9,16] 13 = true := by
  decide

private theorem row_017 :
    checkRow certificate restrictedPred [1,7,15,10,9,17] 1 = true := by
  decide

private theorem row_018 :
    checkRow certificate restrictedPred [1,7,15,10,9,18] 0 = true := by
  decide

private theorem row_019 :
    checkRow certificate restrictedPred [2,4,9,8,4,0] 0 = true := by
  decide

private theorem row_020 :
    checkRow certificate restrictedPred [2,4,9,8,4,1] 0 = true := by
  decide

private theorem row_021 :
    checkRow certificate restrictedPred [2,4,9,8,4,2] 0 = true := by
  decide

private theorem row_022 :
    checkRow certificate restrictedPred [2,4,9,8,4,3] 5 = true := by
  decide

private theorem row_023 :
    checkRow certificate restrictedPred [2,4,9,8,4,4] 5 = true := by
  decide

private theorem row_024 :
    checkRow certificate restrictedPred [2,4,9,8,4,5] 5 = true := by
  decide

private theorem row_025 :
    checkRow certificate restrictedPred [2,4,9,8,4,6] 5 = true := by
  decide

private theorem row_026 :
    checkRow certificate restrictedPred [2,4,9,8,4,7] 5 = true := by
  decide

private theorem row_027 :
    checkRow certificate restrictedPred [2,4,9,8,4,8] 5 = true := by
  decide

private theorem row_028 :
    checkRow certificate restrictedPred [2,4,9,8,4,9] 5 = true := by
  decide

private theorem row_029 :
    checkRow certificate restrictedPred [2,4,9,8,4,10] 5 = true := by
  decide

private theorem row_030 :
    checkRow certificate restrictedPred [2,4,9,8,4,11] 4 = true := by
  decide

private theorem row_031 :
    checkRow certificate restrictedPred [2,4,9,8,4,12] 17 = true := by
  decide

private theorem row_032 :
    checkRow certificate restrictedPred [2,4,9,8,4,13] 17 = true := by
  decide

private theorem row_033 :
    checkRow certificate restrictedPred [2,4,9,8,4,14] 0 = true := by
  decide

private theorem row_034 :
    checkRow certificate restrictedPred [2,4,9,8,4,15] 0 = true := by
  decide

private theorem row_035 :
    checkRow certificate restrictedPred [2,4,9,8,4,16] 0 = true := by
  decide

private theorem row_036 :
    checkRow certificate restrictedPred [2,4,9,8,4,17] 0 = true := by
  decide

private theorem row_037 :
    checkRow certificate restrictedPred [2,4,9,8,4,18] 0 = true := by
  decide

private theorem row_038 :
    checkRow certificate restrictedPred [2,15,11,2,0,0] 14 = true := by
  decide

private theorem row_039 :
    checkRow certificate restrictedPred [2,15,11,2,0,1] 14 = true := by
  decide

private theorem row_040 :
    checkRow certificate restrictedPred [2,15,11,2,0,2] 14 = true := by
  decide

private theorem row_041 :
    checkRow certificate restrictedPred [2,15,11,2,0,3] 14 = true := by
  decide

private theorem row_042 :
    checkRow certificate restrictedPred [2,15,11,2,0,4] 14 = true := by
  decide

private theorem row_043 :
    checkRow certificate restrictedPred [2,15,11,2,0,5] 14 = true := by
  decide

private theorem row_044 :
    checkRow certificate restrictedPred [2,15,11,2,0,6] 14 = true := by
  decide

private theorem row_045 :
    checkRow certificate restrictedPred [2,15,11,2,0,7] 14 = true := by
  decide

private theorem row_046 :
    checkRow certificate restrictedPred [2,15,11,2,0,8] 14 = true := by
  decide

private theorem row_047 :
    checkRow certificate restrictedPred [2,15,11,2,0,9] 14 = true := by
  decide

private theorem row_048 :
    checkRow certificate restrictedPred [2,15,11,2,0,10] 14 = true := by
  decide

private theorem row_049 :
    checkRow certificate restrictedPred [2,15,11,2,0,11] 14 = true := by
  decide

private theorem row_050 :
    checkRow certificate restrictedPred [2,15,11,2,0,12] 14 = true := by
  decide

private theorem row_051 :
    checkRow certificate restrictedPred [2,15,11,2,0,13] 14 = true := by
  decide

private theorem row_052 :
    checkRow certificate restrictedPred [2,15,11,2,0,14] 14 = true := by
  decide

private theorem row_053 :
    checkRow certificate restrictedPred [2,15,11,2,0,15] 2 = true := by
  decide

private theorem row_054 :
    checkRow certificate restrictedPred [2,15,11,2,0,16] 2 = true := by
  decide

private theorem row_055 :
    checkRow certificate restrictedPred [2,15,11,2,0,17] 1 = true := by
  decide

private theorem row_056 :
    checkRow certificate restrictedPred [2,15,11,2,0,18] 1 = true := by
  decide

private theorem row_057 :
    checkRow certificate restrictedPred [4,8,18,16,9,0] 6 = true := by
  decide

private theorem row_058 :
    checkRow certificate restrictedPred [4,8,18,16,9,1] 6 = true := by
  decide

private theorem row_059 :
    checkRow certificate restrictedPred [4,8,18,16,9,2] 5 = true := by
  decide

private theorem row_060 :
    checkRow certificate restrictedPred [4,8,18,16,9,3] 5 = true := by
  decide

private theorem row_061 :
    checkRow certificate restrictedPred [4,8,18,16,9,4] 18 = true := by
  decide

private theorem row_062 :
    checkRow certificate restrictedPred [4,8,18,16,9,5] 18 = true := by
  decide

private theorem row_063 :
    checkRow certificate restrictedPred [4,8,18,16,9,6] 18 = true := by
  decide

private theorem row_064 :
    checkRow certificate restrictedPred [4,8,18,16,9,7] 18 = true := by
  decide

private theorem row_065 :
    checkRow certificate restrictedPred [4,8,18,16,9,8] 1 = true := by
  decide

private theorem row_066 :
    checkRow certificate restrictedPred [4,8,18,16,9,9] 6 = true := by
  decide

private theorem row_067 :
    checkRow certificate restrictedPred [4,8,18,16,9,10] 1 = true := by
  decide

private theorem row_068 :
    checkRow certificate restrictedPred [4,8,18,16,9,11] 1 = true := by
  decide

private theorem row_069 :
    checkRow certificate restrictedPred [4,8,18,16,9,12] 1 = true := by
  decide

private theorem row_070 :
    checkRow certificate restrictedPred [4,8,18,16,9,13] 1 = true := by
  decide

private theorem row_071 :
    checkRow certificate restrictedPred [4,8,18,16,9,14] 1 = true := by
  decide

private theorem row_072 :
    checkRow certificate restrictedPred [4,8,18,16,9,15] 1 = true := by
  decide

private theorem row_073 :
    checkRow certificate restrictedPred [4,8,18,16,9,16] 1 = true := by
  decide

private theorem row_074 :
    checkRow certificate restrictedPred [4,8,18,16,9,17] 1 = true := by
  decide

private theorem row_075 :
    checkRow certificate restrictedPred [4,8,18,16,9,18] 0 = true := by
  decide

private theorem row_076 :
    checkRow certificate restrictedPred [4,11,15,10,10,0] 0 = true := by
  decide

private theorem row_077 :
    checkRow certificate restrictedPred [4,11,15,10,10,1] 0 = true := by
  decide

private theorem row_078 :
    checkRow certificate restrictedPred [4,11,15,10,10,2] 0 = true := by
  decide

private theorem row_079 :
    checkRow certificate restrictedPred [4,11,15,10,10,3] 0 = true := by
  decide

private theorem row_080 :
    checkRow certificate restrictedPred [4,11,15,10,10,4] 0 = true := by
  decide

private theorem row_081 :
    checkRow certificate restrictedPred [4,11,15,10,10,5] 0 = true := by
  decide

private theorem row_082 :
    checkRow certificate restrictedPred [4,11,15,10,10,6] 0 = true := by
  decide

private theorem row_083 :
    checkRow certificate restrictedPred [4,11,15,10,10,7] 0 = true := by
  decide

private theorem row_084 :
    checkRow certificate restrictedPred [4,11,15,10,10,8] 3 = true := by
  decide

private theorem row_085 :
    checkRow certificate restrictedPred [4,11,15,10,10,9] 4 = true := by
  decide

private theorem row_086 :
    checkRow certificate restrictedPred [4,11,15,10,10,10] 4 = true := by
  decide

private theorem row_087 :
    checkRow certificate restrictedPred [4,11,15,10,10,11] 4 = true := by
  decide

private theorem row_088 :
    checkRow certificate restrictedPred [4,11,15,10,10,12] 4 = true := by
  decide

private theorem row_089 :
    checkRow certificate restrictedPred [4,11,15,10,10,13] 4 = true := by
  decide

private theorem row_090 :
    checkRow certificate restrictedPred [4,11,15,10,10,14] 4 = true := by
  decide

private theorem row_091 :
    checkRow certificate restrictedPred [4,11,15,10,10,15] 4 = true := by
  decide

private theorem row_092 :
    checkRow certificate restrictedPred [4,11,15,10,10,16] 8 = true := by
  decide

private theorem row_093 :
    checkRow certificate restrictedPred [4,11,15,10,10,17] 8 = true := by
  decide

private theorem row_094 :
    checkRow certificate restrictedPred [4,11,15,10,10,18] 4 = true := by
  decide

private theorem row_095 :
    checkRow certificate restrictedPred [4,11,15,10,12,0] 4 = true := by
  decide

private theorem row_096 :
    checkRow certificate restrictedPred [4,11,15,10,12,1] 4 = true := by
  decide

private theorem row_097 :
    checkRow certificate restrictedPred [4,11,15,10,12,2] 4 = true := by
  decide

private theorem row_098 :
    checkRow certificate restrictedPred [4,11,15,10,12,3] 4 = true := by
  decide

private theorem row_099 :
    checkRow certificate restrictedPred [4,11,15,10,12,4] 4 = true := by
  decide

private theorem row_100 :
    checkRow certificate restrictedPred [4,11,15,10,12,5] 8 = true := by
  decide

private theorem row_101 :
    checkRow certificate restrictedPred [4,11,15,10,12,6] 8 = true := by
  decide

private theorem row_102 :
    checkRow certificate restrictedPred [4,11,15,10,12,7] 8 = true := by
  decide

private theorem row_103 :
    checkRow certificate restrictedPred [4,11,15,10,12,8] 8 = true := by
  decide

private theorem row_104 :
    checkRow certificate restrictedPred [4,11,15,10,12,9] 8 = true := by
  decide

private theorem row_105 :
    checkRow certificate restrictedPred [4,11,15,10,12,10] 0 = true := by
  decide

private theorem row_106 :
    checkRow certificate restrictedPred [4,11,15,10,12,11] 0 = true := by
  decide

private theorem row_107 :
    checkRow certificate restrictedPred [4,11,15,10,12,12] 0 = true := by
  decide

private theorem row_108 :
    checkRow certificate restrictedPred [4,11,15,10,12,13] 0 = true := by
  decide

private theorem row_109 :
    checkRow certificate restrictedPred [4,11,15,10,12,14] 0 = true := by
  decide

private theorem row_110 :
    checkRow certificate restrictedPred [4,11,15,10,12,15] 0 = true := by
  decide

private theorem row_111 :
    checkRow certificate restrictedPred [4,11,15,10,12,16] 0 = true := by
  decide

private theorem row_112 :
    checkRow certificate restrictedPred [4,11,15,10,12,17] 0 = true := by
  decide

private theorem row_113 :
    checkRow certificate restrictedPred [4,11,15,10,12,18] 0 = true := by
  decide

private theorem row_114 :
    checkRow certificate restrictedPred [5,11,3,5,1,0] 15 = true := by
  decide

private theorem row_115 :
    checkRow certificate restrictedPred [5,11,3,5,1,1] 15 = true := by
  decide

private theorem row_116 :
    checkRow certificate restrictedPred [5,11,3,5,1,2] 15 = true := by
  decide

private theorem row_117 :
    checkRow certificate restrictedPred [5,11,3,5,1,3] 15 = true := by
  decide

private theorem row_118 :
    checkRow certificate restrictedPred [5,11,3,5,1,4] 15 = true := by
  decide

private theorem row_119 :
    checkRow certificate restrictedPred [5,11,3,5,1,5] 15 = true := by
  decide

private theorem row_120 :
    checkRow certificate restrictedPred [5,11,3,5,1,6] 15 = true := by
  decide

private theorem row_121 :
    checkRow certificate restrictedPred [5,11,3,5,1,7] 15 = true := by
  decide

private theorem row_122 :
    checkRow certificate restrictedPred [5,11,3,5,1,8] 15 = true := by
  decide

private theorem row_123 :
    checkRow certificate restrictedPred [5,11,3,5,1,9] 15 = true := by
  decide

private theorem row_124 :
    checkRow certificate restrictedPred [5,11,3,5,1,10] 3 = true := by
  decide

private theorem row_125 :
    checkRow certificate restrictedPred [5,11,3,5,1,11] 3 = true := by
  decide

private theorem row_126 :
    checkRow certificate restrictedPred [5,11,3,5,1,12] 3 = true := by
  decide

private theorem row_127 :
    checkRow certificate restrictedPred [5,11,3,5,1,13] 3 = true := by
  decide

private theorem row_128 :
    checkRow certificate restrictedPred [5,11,3,5,1,14] 2 = true := by
  decide

private theorem row_129 :
    checkRow certificate restrictedPred [5,11,3,5,1,15] 2 = true := by
  decide

private theorem row_130 :
    checkRow certificate restrictedPred [5,11,3,5,1,16] 2 = true := by
  decide

private theorem row_131 :
    checkRow certificate restrictedPred [5,11,3,5,1,17] 2 = true := by
  decide

private theorem row_132 :
    checkRow certificate restrictedPred [5,11,3,5,1,18] 0 = true := by
  decide

private theorem row_133 :
    checkRow certificate restrictedPred [6,13,13,10,13,0] 0 = true := by
  decide

private theorem row_134 :
    checkRow certificate restrictedPred [6,13,13,10,13,1] 0 = true := by
  decide

private theorem row_135 :
    checkRow certificate restrictedPred [6,13,13,10,13,2] 0 = true := by
  decide

private theorem row_136 :
    checkRow certificate restrictedPred [6,13,13,10,13,3] 0 = true := by
  decide

private theorem row_137 :
    checkRow certificate restrictedPred [6,13,13,10,13,4] 0 = true := by
  decide

private theorem row_138 :
    checkRow certificate restrictedPred [6,13,13,10,13,5] 0 = true := by
  decide

private theorem row_139 :
    checkRow certificate restrictedPred [6,13,13,10,13,6] 0 = true := by
  decide

private theorem row_140 :
    checkRow certificate restrictedPred [6,13,13,10,13,7] 0 = true := by
  decide

private theorem row_141 :
    checkRow certificate restrictedPred [6,13,13,10,13,8] 0 = true := by
  decide

private theorem row_142 :
    checkRow certificate restrictedPred [6,13,13,10,13,9] 1 = true := by
  decide

private theorem row_143 :
    checkRow certificate restrictedPred [6,13,13,10,13,10] 2 = true := by
  decide

private theorem row_144 :
    checkRow certificate restrictedPred [6,13,13,10,13,11] 2 = true := by
  decide

private theorem row_145 :
    checkRow certificate restrictedPred [6,13,13,10,13,12] 2 = true := by
  decide

private theorem row_146 :
    checkRow certificate restrictedPred [6,13,13,10,13,13] 2 = true := by
  decide

private theorem row_147 :
    checkRow certificate restrictedPred [6,13,13,10,13,14] 2 = true := by
  decide

private theorem row_148 :
    checkRow certificate restrictedPred [6,13,13,10,13,15] 2 = true := by
  decide

private theorem row_149 :
    checkRow certificate restrictedPred [6,13,13,10,13,16] 2 = true := by
  decide

private theorem row_150 :
    checkRow certificate restrictedPred [6,13,13,10,13,17] 2 = true := by
  decide

private theorem row_151 :
    checkRow certificate restrictedPred [6,13,13,10,13,18] 6 = true := by
  decide

private theorem row_152 :
    checkRow certificate restrictedPred [6,13,13,10,14,0] 2 = true := by
  decide

private theorem row_153 :
    checkRow certificate restrictedPred [6,13,13,10,14,1] 2 = true := by
  decide

private theorem row_154 :
    checkRow certificate restrictedPred [6,13,13,10,14,2] 2 = true := by
  decide

private theorem row_155 :
    checkRow certificate restrictedPred [6,13,13,10,14,3] 2 = true := by
  decide

private theorem row_156 :
    checkRow certificate restrictedPred [6,13,13,10,14,4] 2 = true := by
  decide

private theorem row_157 :
    checkRow certificate restrictedPred [6,13,13,10,14,5] 2 = true := by
  decide

private theorem row_158 :
    checkRow certificate restrictedPred [6,13,13,10,14,6] 2 = true := by
  decide

private theorem row_159 :
    checkRow certificate restrictedPred [6,13,13,10,14,7] 6 = true := by
  decide

private theorem row_160 :
    checkRow certificate restrictedPred [6,13,13,10,14,8] 6 = true := by
  decide

private theorem row_161 :
    checkRow certificate restrictedPred [6,13,13,10,14,9] 6 = true := by
  decide

private theorem row_162 :
    checkRow certificate restrictedPred [6,13,13,10,14,10] 0 = true := by
  decide

private theorem row_163 :
    checkRow certificate restrictedPred [6,13,13,10,14,11] 0 = true := by
  decide

private theorem row_164 :
    checkRow certificate restrictedPred [6,13,13,10,14,12] 0 = true := by
  decide

private theorem row_165 :
    checkRow certificate restrictedPred [6,13,13,10,14,13] 0 = true := by
  decide

private theorem row_166 :
    checkRow certificate restrictedPred [6,13,13,10,14,14] 0 = true := by
  decide

private theorem row_167 :
    checkRow certificate restrictedPred [6,13,13,10,14,15] 0 = true := by
  decide

private theorem row_168 :
    checkRow certificate restrictedPred [6,13,13,10,14,16] 0 = true := by
  decide

private theorem row_169 :
    checkRow certificate restrictedPred [6,13,13,10,14,17] 0 = true := by
  decide

private theorem row_170 :
    checkRow certificate restrictedPred [6,13,13,10,14,18] 0 = true := by
  decide

private theorem row_171 :
    checkRow certificate restrictedPred [7,13,12,11,14,0] 0 = true := by
  decide

private theorem row_172 :
    checkRow certificate restrictedPred [7,13,12,11,14,1] 0 = true := by
  decide

private theorem row_173 :
    checkRow certificate restrictedPred [7,13,12,11,14,2] 0 = true := by
  decide

private theorem row_174 :
    checkRow certificate restrictedPred [7,13,12,11,14,3] 0 = true := by
  decide

private theorem row_175 :
    checkRow certificate restrictedPred [7,13,12,11,14,4] 0 = true := by
  decide

private theorem row_176 :
    checkRow certificate restrictedPred [7,13,12,11,14,5] 0 = true := by
  decide

private theorem row_177 :
    checkRow certificate restrictedPred [7,13,12,11,14,6] 0 = true := by
  decide

private theorem row_178 :
    checkRow certificate restrictedPred [7,13,12,11,14,7] 0 = true := by
  decide

private theorem row_179 :
    checkRow certificate restrictedPred [7,13,12,11,14,8] 4 = true := by
  decide

private theorem row_180 :
    checkRow certificate restrictedPred [7,13,12,11,14,9] 4 = true := by
  decide

private theorem row_181 :
    checkRow certificate restrictedPred [7,13,12,11,14,10] 4 = true := by
  decide

private theorem row_182 :
    checkRow certificate restrictedPred [7,13,12,11,14,11] 4 = true := by
  decide

private theorem row_183 :
    checkRow certificate restrictedPred [7,13,12,11,14,12] 4 = true := by
  decide

private theorem row_184 :
    checkRow certificate restrictedPred [7,13,12,11,14,13] 4 = true := by
  decide

private theorem row_185 :
    checkRow certificate restrictedPred [7,13,12,11,14,14] 4 = true := by
  decide

private theorem row_186 :
    checkRow certificate restrictedPred [7,13,12,11,14,15] 4 = true := by
  decide

private theorem row_187 :
    checkRow certificate restrictedPred [7,13,12,11,14,16] 4 = true := by
  decide

private theorem row_188 :
    checkRow certificate restrictedPred [7,13,12,11,14,17] 2 = true := by
  decide

private theorem row_189 :
    checkRow certificate restrictedPred [7,13,12,11,14,18] 8 = true := by
  decide

private theorem row_190 :
    checkRow certificate restrictedPred [8,7,17,12,8,0] 0 = true := by
  decide

private theorem row_191 :
    checkRow certificate restrictedPred [8,7,17,12,8,1] 0 = true := by
  decide

private theorem row_192 :
    checkRow certificate restrictedPred [8,7,17,12,8,2] 0 = true := by
  decide

private theorem row_193 :
    checkRow certificate restrictedPred [8,7,17,12,8,3] 6 = true := by
  decide

private theorem row_194 :
    checkRow certificate restrictedPred [8,7,17,12,8,4] 6 = true := by
  decide

private theorem row_195 :
    checkRow certificate restrictedPred [8,7,17,12,8,5] 6 = true := by
  decide

private theorem row_196 :
    checkRow certificate restrictedPred [8,7,17,12,8,6] 6 = true := by
  decide

private theorem row_197 :
    checkRow certificate restrictedPred [8,7,17,12,8,7] 6 = true := by
  decide

private theorem row_198 :
    checkRow certificate restrictedPred [8,7,17,12,8,8] 2 = true := by
  decide

private theorem row_199 :
    checkRow certificate restrictedPred [8,7,17,12,8,9] 2 = true := by
  decide

private theorem row_200 :
    checkRow certificate restrictedPred [8,7,17,12,8,10] 2 = true := by
  decide

private theorem row_201 :
    checkRow certificate restrictedPred [8,7,17,12,8,11] 2 = true := by
  decide

private theorem row_202 :
    checkRow certificate restrictedPred [8,7,17,12,8,12] 2 = true := by
  decide

private theorem row_203 :
    checkRow certificate restrictedPred [8,7,17,12,8,13] 2 = true := by
  decide

private theorem row_204 :
    checkRow certificate restrictedPred [8,7,17,12,8,14] 0 = true := by
  decide

private theorem row_205 :
    checkRow certificate restrictedPred [8,7,17,12,8,15] 0 = true := by
  decide

private theorem row_206 :
    checkRow certificate restrictedPred [8,7,17,12,8,16] 0 = true := by
  decide

private theorem row_207 :
    checkRow certificate restrictedPred [8,7,17,12,8,17] 0 = true := by
  decide

private theorem row_208 :
    checkRow certificate restrictedPred [8,7,17,12,8,18] 0 = true := by
  decide

private theorem row_209 :
    checkRow certificate restrictedPred [8,7,17,12,9,0] 0 = true := by
  decide

private theorem row_210 :
    checkRow certificate restrictedPred [8,7,17,12,9,1] 0 = true := by
  decide

private theorem row_211 :
    checkRow certificate restrictedPred [8,7,17,12,9,2] 0 = true := by
  decide

private theorem row_212 :
    checkRow certificate restrictedPred [8,7,17,12,9,3] 0 = true := by
  decide

private theorem row_213 :
    checkRow certificate restrictedPred [8,7,17,12,9,4] 1 = true := by
  decide

private theorem row_214 :
    checkRow certificate restrictedPred [8,7,17,12,9,5] 6 = true := by
  decide

private theorem row_215 :
    checkRow certificate restrictedPred [8,7,17,12,9,6] 6 = true := by
  decide

private theorem row_216 :
    checkRow certificate restrictedPred [8,7,17,12,9,7] 6 = true := by
  decide

private theorem row_217 :
    checkRow certificate restrictedPred [8,7,17,12,9,8] 6 = true := by
  decide

private theorem row_218 :
    checkRow certificate restrictedPred [8,7,17,12,9,9] 6 = true := by
  decide

private theorem row_219 :
    checkRow certificate restrictedPred [8,7,17,12,9,10] 6 = true := by
  decide

private theorem row_220 :
    checkRow certificate restrictedPred [8,7,17,12,9,11] 6 = true := by
  decide

private theorem row_221 :
    checkRow certificate restrictedPred [8,7,17,12,9,12] 6 = true := by
  decide

private theorem row_222 :
    checkRow certificate restrictedPred [8,7,17,12,9,13] 6 = true := by
  decide

private theorem row_223 :
    checkRow certificate restrictedPred [8,7,17,12,9,14] 6 = true := by
  decide

private theorem row_224 :
    checkRow certificate restrictedPred [8,7,17,12,9,15] 0 = true := by
  decide

private theorem row_225 :
    checkRow certificate restrictedPred [8,7,17,12,9,16] 0 = true := by
  decide

private theorem row_226 :
    checkRow certificate restrictedPred [8,7,17,12,9,17] 0 = true := by
  decide

private theorem row_227 :
    checkRow certificate restrictedPred [8,7,17,12,9,18] 0 = true := by
  decide

private theorem row_228 :
    checkRow certificate restrictedPred [8,14,13,6,11,0] 0 = true := by
  decide

private theorem row_229 :
    checkRow certificate restrictedPred [8,14,13,6,11,1] 9 = true := by
  decide

private theorem row_230 :
    checkRow certificate restrictedPred [8,14,13,6,11,2] 9 = true := by
  decide

private theorem row_231 :
    checkRow certificate restrictedPred [8,14,13,6,11,3] 4 = true := by
  decide

private theorem row_232 :
    checkRow certificate restrictedPred [8,14,13,6,11,4] 4 = true := by
  decide

private theorem row_233 :
    checkRow certificate restrictedPred [8,14,13,6,11,5] 4 = true := by
  decide

private theorem row_234 :
    checkRow certificate restrictedPred [8,14,13,6,11,6] 4 = true := by
  decide

private theorem row_235 :
    checkRow certificate restrictedPred [8,14,13,6,11,7] 4 = true := by
  decide

private theorem row_236 :
    checkRow certificate restrictedPred [8,14,13,6,11,8] 4 = true := by
  decide

private theorem row_237 :
    checkRow certificate restrictedPred [8,14,13,6,11,9] 4 = true := by
  decide

private theorem row_238 :
    checkRow certificate restrictedPred [8,14,13,6,11,10] 4 = true := by
  decide

private theorem row_239 :
    checkRow certificate restrictedPred [8,14,13,6,11,11] 4 = true := by
  decide

private theorem row_240 :
    checkRow certificate restrictedPred [8,14,13,6,11,12] 0 = true := by
  decide

private theorem row_241 :
    checkRow certificate restrictedPred [8,14,13,6,11,13] 0 = true := by
  decide

private theorem row_242 :
    checkRow certificate restrictedPred [8,14,13,6,11,14] 0 = true := by
  decide

private theorem row_243 :
    checkRow certificate restrictedPred [8,14,13,6,11,15] 0 = true := by
  decide

private theorem row_244 :
    checkRow certificate restrictedPred [8,14,13,6,11,16] 0 = true := by
  decide

private theorem row_245 :
    checkRow certificate restrictedPred [8,14,13,6,11,17] 0 = true := by
  decide

private theorem row_246 :
    checkRow certificate restrictedPred [8,14,13,6,11,18] 0 = true := by
  decide

private theorem row_247 :
    checkRow certificate restrictedPred [8,14,13,6,12,0] 0 = true := by
  decide

private theorem row_248 :
    checkRow certificate restrictedPred [8,14,13,6,12,1] 0 = true := by
  decide

private theorem row_249 :
    checkRow certificate restrictedPred [8,14,13,6,12,2] 4 = true := by
  decide

private theorem row_250 :
    checkRow certificate restrictedPred [8,14,13,6,12,3] 4 = true := by
  decide

private theorem row_251 :
    checkRow certificate restrictedPred [8,14,13,6,12,4] 4 = true := by
  decide

private theorem row_252 :
    checkRow certificate restrictedPred [8,14,13,6,12,5] 4 = true := by
  decide

private theorem row_253 :
    checkRow certificate restrictedPred [8,14,13,6,12,6] 4 = true := by
  decide

private theorem row_254 :
    checkRow certificate restrictedPred [8,14,13,6,12,7] 4 = true := by
  decide

private theorem row_255 :
    checkRow certificate restrictedPred [8,14,13,6,12,8] 4 = true := by
  decide

private theorem row_256 :
    checkRow certificate restrictedPred [8,14,13,6,12,9] 4 = true := by
  decide

private theorem row_257 :
    checkRow certificate restrictedPred [8,14,13,6,12,10] 4 = true := by
  decide

private theorem row_258 :
    checkRow certificate restrictedPred [8,14,13,6,12,11] 4 = true := by
  decide

private theorem row_259 :
    checkRow certificate restrictedPred [8,14,13,6,12,12] 4 = true := by
  decide

private theorem row_260 :
    checkRow certificate restrictedPred [8,14,13,6,12,13] 0 = true := by
  decide

private theorem row_261 :
    checkRow certificate restrictedPred [8,14,13,6,12,14] 0 = true := by
  decide

private theorem row_262 :
    checkRow certificate restrictedPred [8,14,13,6,12,15] 0 = true := by
  decide

private theorem row_263 :
    checkRow certificate restrictedPred [8,14,13,6,12,16] 0 = true := by
  decide

private theorem row_264 :
    checkRow certificate restrictedPred [8,14,13,6,12,17] 0 = true := by
  decide

private theorem row_265 :
    checkRow certificate restrictedPred [8,14,13,6,12,18] 0 = true := by
  decide

private theorem row_266 :
    checkRow certificate restrictedPred [8,17,17,14,0,0] 7 = true := by
  decide

private theorem row_267 :
    checkRow certificate restrictedPred [8,17,17,14,0,1] 2 = true := by
  decide

private theorem row_268 :
    checkRow certificate restrictedPred [8,17,17,14,0,2] 2 = true := by
  decide

private theorem row_269 :
    checkRow certificate restrictedPred [8,17,17,14,0,3] 2 = true := by
  decide

private theorem row_270 :
    checkRow certificate restrictedPred [8,17,17,14,0,4] 2 = true := by
  decide

private theorem row_271 :
    checkRow certificate restrictedPred [8,17,17,14,0,5] 2 = true := by
  decide

private theorem row_272 :
    checkRow certificate restrictedPred [8,17,17,14,0,6] 2 = true := by
  decide

private theorem row_273 :
    checkRow certificate restrictedPred [8,17,17,14,0,7] 2 = true := by
  decide

private theorem row_274 :
    checkRow certificate restrictedPred [8,17,17,14,0,8] 2 = true := by
  decide

private theorem row_275 :
    checkRow certificate restrictedPred [8,17,17,14,0,9] 2 = true := by
  decide

private theorem row_276 :
    checkRow certificate restrictedPred [8,17,17,14,0,10] 2 = true := by
  decide

private theorem row_277 :
    checkRow certificate restrictedPred [8,17,17,14,0,11] 2 = true := by
  decide

private theorem row_278 :
    checkRow certificate restrictedPred [8,17,17,14,0,12] 2 = true := by
  decide

private theorem row_279 :
    checkRow certificate restrictedPred [8,17,17,14,0,13] 2 = true := by
  decide

private theorem row_280 :
    checkRow certificate restrictedPred [8,17,17,14,0,14] 2 = true := by
  decide

private theorem row_281 :
    checkRow certificate restrictedPred [8,17,17,14,0,15] 2 = true := by
  decide

private theorem row_282 :
    checkRow certificate restrictedPred [8,17,17,14,0,16] 2 = true := by
  decide

private theorem row_283 :
    checkRow certificate restrictedPred [8,17,17,14,0,17] 1 = true := by
  decide

private theorem row_284 :
    checkRow certificate restrictedPred [8,17,17,14,0,18] 1 = true := by
  decide

private theorem row_285 :
    checkRow certificate restrictedPred [9,3,12,2,1,0] 0 = true := by
  decide

private theorem row_286 :
    checkRow certificate restrictedPred [9,3,12,2,1,1] 1 = true := by
  decide

private theorem row_287 :
    checkRow certificate restrictedPred [9,3,12,2,1,2] 1 = true := by
  decide

private theorem row_288 :
    checkRow certificate restrictedPred [9,3,12,2,1,3] 1 = true := by
  decide

private theorem row_289 :
    checkRow certificate restrictedPred [9,3,12,2,1,4] 1 = true := by
  decide

private theorem row_290 :
    checkRow certificate restrictedPred [9,3,12,2,1,5] 1 = true := by
  decide

private theorem row_291 :
    checkRow certificate restrictedPred [9,3,12,2,1,6] 1 = true := by
  decide

private theorem row_292 :
    checkRow certificate restrictedPred [9,3,12,2,1,7] 1 = true := by
  decide

private theorem row_293 :
    checkRow certificate restrictedPred [9,3,12,2,1,8] 1 = true := by
  decide

private theorem row_294 :
    checkRow certificate restrictedPred [9,3,12,2,1,9] 5 = true := by
  decide

private theorem row_295 :
    checkRow certificate restrictedPred [9,3,12,2,1,10] 1 = true := by
  decide

private theorem row_296 :
    checkRow certificate restrictedPred [9,3,12,2,1,11] 1 = true := by
  decide

private theorem row_297 :
    checkRow certificate restrictedPred [9,3,12,2,1,12] 1 = true := by
  decide

private theorem row_298 :
    checkRow certificate restrictedPred [9,3,12,2,1,13] 1 = true := by
  decide

private theorem row_299 :
    checkRow certificate restrictedPred [9,3,12,2,1,14] 1 = true := by
  decide

private theorem row_300 :
    checkRow certificate restrictedPred [9,3,12,2,1,15] 1 = true := by
  decide

private theorem row_301 :
    checkRow certificate restrictedPred [9,3,12,2,1,16] 1 = true := by
  decide

private theorem row_302 :
    checkRow certificate restrictedPred [9,3,12,2,1,17] 4 = true := by
  decide

private theorem row_303 :
    checkRow certificate restrictedPred [9,3,12,2,1,18] 4 = true := by
  decide

private theorem row_304 :
    checkRow certificate restrictedPred [9,3,12,2,5,0] 0 = true := by
  decide

private theorem row_305 :
    checkRow certificate restrictedPred [9,3,12,2,5,1] 5 = true := by
  decide

private theorem row_306 :
    checkRow certificate restrictedPred [9,3,12,2,5,2] 5 = true := by
  decide

private theorem row_307 :
    checkRow certificate restrictedPred [9,3,12,2,5,3] 5 = true := by
  decide

private theorem row_308 :
    checkRow certificate restrictedPred [9,3,12,2,5,4] 5 = true := by
  decide

private theorem row_309 :
    checkRow certificate restrictedPred [9,3,12,2,5,5] 5 = true := by
  decide

private theorem row_310 :
    checkRow certificate restrictedPred [9,3,12,2,5,6] 5 = true := by
  decide

private theorem row_311 :
    checkRow certificate restrictedPred [9,3,12,2,5,7] 5 = true := by
  decide

private theorem row_312 :
    checkRow certificate restrictedPred [9,3,12,2,5,8] 5 = true := by
  decide

private theorem row_313 :
    checkRow certificate restrictedPred [9,3,12,2,5,9] 9 = true := by
  decide

private theorem row_314 :
    checkRow certificate restrictedPred [9,3,12,2,5,10] 5 = true := by
  decide

private theorem row_315 :
    checkRow certificate restrictedPred [9,3,12,2,5,11] 9 = true := by
  decide

private theorem row_316 :
    checkRow certificate restrictedPred [9,3,12,2,5,12] 9 = true := by
  decide

private theorem row_317 :
    checkRow certificate restrictedPred [9,3,12,2,5,13] 9 = true := by
  decide

private theorem row_318 :
    checkRow certificate restrictedPred [9,3,12,2,5,14] 9 = true := by
  decide

private theorem row_319 :
    checkRow certificate restrictedPred [9,3,12,2,5,15] 9 = true := by
  decide

private theorem row_320 :
    checkRow certificate restrictedPred [9,3,12,2,5,16] 9 = true := by
  decide

private theorem row_321 :
    checkRow certificate restrictedPred [9,3,12,2,5,17] 9 = true := by
  decide

private theorem row_322 :
    checkRow certificate restrictedPred [9,3,12,2,5,18] 9 = true := by
  decide

private theorem row_323 :
    checkRow certificate restrictedPred [9,16,11,9,7,0] 0 = true := by
  decide

private theorem row_324 :
    checkRow certificate restrictedPred [9,16,11,9,7,1] 11 = true := by
  decide

private theorem row_325 :
    checkRow certificate restrictedPred [9,16,11,9,7,2] 11 = true := by
  decide

private theorem row_326 :
    checkRow certificate restrictedPred [9,16,11,9,7,3] 11 = true := by
  decide

private theorem row_327 :
    checkRow certificate restrictedPred [9,16,11,9,7,4] 11 = true := by
  decide

private theorem row_328 :
    checkRow certificate restrictedPred [9,16,11,9,7,5] 11 = true := by
  decide

private theorem row_329 :
    checkRow certificate restrictedPred [9,16,11,9,7,6] 11 = true := by
  decide

private theorem row_330 :
    checkRow certificate restrictedPred [9,16,11,9,7,7] 11 = true := by
  decide

private theorem row_331 :
    checkRow certificate restrictedPred [9,16,11,9,7,8] 11 = true := by
  decide

private theorem row_332 :
    checkRow certificate restrictedPred [9,16,11,9,7,9] 11 = true := by
  decide

private theorem row_333 :
    checkRow certificate restrictedPred [9,16,11,9,7,10] 11 = true := by
  decide

private theorem row_334 :
    checkRow certificate restrictedPred [9,16,11,9,7,11] 7 = true := by
  decide

private theorem row_335 :
    checkRow certificate restrictedPred [9,16,11,9,7,12] 3 = true := by
  decide

private theorem row_336 :
    checkRow certificate restrictedPred [9,16,11,9,7,13] 0 = true := by
  decide

private theorem row_337 :
    checkRow certificate restrictedPred [9,16,11,9,7,14] 0 = true := by
  decide

private theorem row_338 :
    checkRow certificate restrictedPred [9,16,11,9,7,15] 0 = true := by
  decide

private theorem row_339 :
    checkRow certificate restrictedPred [9,16,11,9,7,16] 0 = true := by
  decide

private theorem row_340 :
    checkRow certificate restrictedPred [9,16,11,9,7,17] 0 = true := by
  decide

private theorem row_341 :
    checkRow certificate restrictedPred [9,16,11,9,7,18] 0 = true := by
  decide

private theorem row_342 :
    checkRow certificate restrictedPred [10,6,9,1,17,0] 0 = true := by
  decide

private theorem row_343 :
    checkRow certificate restrictedPred [10,6,9,1,17,1] 0 = true := by
  decide

private theorem row_344 :
    checkRow certificate restrictedPred [10,6,9,1,17,2] 0 = true := by
  decide

private theorem row_345 :
    checkRow certificate restrictedPred [10,6,9,1,17,3] 0 = true := by
  decide

private theorem row_346 :
    checkRow certificate restrictedPred [10,6,9,1,17,4] 0 = true := by
  decide

private theorem row_347 :
    checkRow certificate restrictedPred [10,6,9,1,17,5] 0 = true := by
  decide

private theorem row_348 :
    checkRow certificate restrictedPred [10,6,9,1,17,6] 0 = true := by
  decide

private theorem row_349 :
    checkRow certificate restrictedPred [10,6,9,1,17,7] 1 = true := by
  decide

private theorem row_350 :
    checkRow certificate restrictedPred [10,6,9,1,17,8] 12 = true := by
  decide

private theorem row_351 :
    checkRow certificate restrictedPred [10,6,9,1,17,9] 12 = true := by
  decide

private theorem row_352 :
    checkRow certificate restrictedPred [10,6,9,1,17,10] 12 = true := by
  decide

private theorem row_353 :
    checkRow certificate restrictedPred [10,6,9,1,17,11] 12 = true := by
  decide

private theorem row_354 :
    checkRow certificate restrictedPred [10,6,9,1,17,12] 12 = true := by
  decide

private theorem row_355 :
    checkRow certificate restrictedPred [10,6,9,1,17,13] 12 = true := by
  decide

private theorem row_356 :
    checkRow certificate restrictedPred [10,6,9,1,17,14] 12 = true := by
  decide

private theorem row_357 :
    checkRow certificate restrictedPred [10,6,9,1,17,15] 12 = true := by
  decide

private theorem row_358 :
    checkRow certificate restrictedPred [10,6,9,1,17,16] 12 = true := by
  decide

private theorem row_359 :
    checkRow certificate restrictedPred [10,6,9,1,17,17] 12 = true := by
  decide

private theorem row_360 :
    checkRow certificate restrictedPred [10,6,9,1,17,18] 0 = true := by
  decide

private theorem row_361 :
    checkRow certificate restrictedPred [11,2,7,10,3,0] 4 = true := by
  decide

private theorem row_362 :
    checkRow certificate restrictedPred [11,2,7,10,3,1] 4 = true := by
  decide

private theorem row_363 :
    checkRow certificate restrictedPred [11,2,7,10,3,2] 4 = true := by
  decide

private theorem row_364 :
    checkRow certificate restrictedPred [11,2,7,10,3,3] 4 = true := by
  decide

private theorem row_365 :
    checkRow certificate restrictedPred [11,2,7,10,3,4] 4 = true := by
  decide

private theorem row_366 :
    checkRow certificate restrictedPred [11,2,7,10,3,5] 4 = true := by
  decide

private theorem row_367 :
    checkRow certificate restrictedPred [11,2,7,10,3,6] 4 = true := by
  decide

private theorem row_368 :
    checkRow certificate restrictedPred [11,2,7,10,3,7] 4 = true := by
  decide

private theorem row_369 :
    checkRow certificate restrictedPred [11,2,7,10,3,8] 3 = true := by
  decide

private theorem row_370 :
    checkRow certificate restrictedPred [11,2,7,10,3,9] 16 = true := by
  decide

private theorem row_371 :
    checkRow certificate restrictedPred [11,2,7,10,3,10] 3 = true := by
  decide

private theorem row_372 :
    checkRow certificate restrictedPred [11,2,7,10,3,11] 3 = true := by
  decide

private theorem row_373 :
    checkRow certificate restrictedPred [11,2,7,10,3,12] 3 = true := by
  decide

private theorem row_374 :
    checkRow certificate restrictedPred [11,2,7,10,3,13] 3 = true := by
  decide

private theorem row_375 :
    checkRow certificate restrictedPred [11,2,7,10,3,14] 3 = true := by
  decide

private theorem row_376 :
    checkRow certificate restrictedPred [11,2,7,10,3,15] 3 = true := by
  decide

private theorem row_377 :
    checkRow certificate restrictedPred [11,2,7,10,3,16] 1 = true := by
  decide

private theorem row_378 :
    checkRow certificate restrictedPred [11,2,7,10,3,17] 1 = true := by
  decide

private theorem row_379 :
    checkRow certificate restrictedPred [11,2,7,10,3,18] 0 = true := by
  decide

private theorem row_380 :
    checkRow certificate restrictedPred [13,7,8,2,8,0] 2 = true := by
  decide

private theorem row_381 :
    checkRow certificate restrictedPred [13,7,8,2,8,1] 3 = true := by
  decide

private theorem row_382 :
    checkRow certificate restrictedPred [13,7,8,2,8,2] 3 = true := by
  decide

private theorem row_383 :
    checkRow certificate restrictedPred [13,7,8,2,8,3] 3 = true := by
  decide

private theorem row_384 :
    checkRow certificate restrictedPred [13,7,8,2,8,4] 3 = true := by
  decide

private theorem row_385 :
    checkRow certificate restrictedPred [13,7,8,2,8,5] 3 = true := by
  decide

private theorem row_386 :
    checkRow certificate restrictedPred [13,7,8,2,8,6] 3 = true := by
  decide

private theorem row_387 :
    checkRow certificate restrictedPred [13,7,8,2,8,7] 3 = true := by
  decide

private theorem row_388 :
    checkRow certificate restrictedPred [13,7,8,2,8,8] 3 = true := by
  decide

private theorem row_389 :
    checkRow certificate restrictedPred [13,7,8,2,8,9] 3 = true := by
  decide

private theorem row_390 :
    checkRow certificate restrictedPred [13,7,8,2,8,10] 3 = true := by
  decide

private theorem row_391 :
    checkRow certificate restrictedPred [13,7,8,2,8,11] 3 = true := by
  decide

private theorem row_392 :
    checkRow certificate restrictedPred [13,7,8,2,8,12] 3 = true := by
  decide

private theorem row_393 :
    checkRow certificate restrictedPred [13,7,8,2,8,13] 3 = true := by
  decide

private theorem row_394 :
    checkRow certificate restrictedPred [13,7,8,2,8,14] 3 = true := by
  decide

private theorem row_395 :
    checkRow certificate restrictedPred [13,7,8,2,8,15] 3 = true := by
  decide

private theorem row_396 :
    checkRow certificate restrictedPred [13,7,8,2,8,16] 3 = true := by
  decide

private theorem row_397 :
    checkRow certificate restrictedPred [13,7,8,2,8,17] 7 = true := by
  decide

private theorem row_398 :
    checkRow certificate restrictedPred [13,7,8,2,8,18] 7 = true := by
  decide

private theorem row_399 :
    checkRow certificate restrictedPred [13,7,8,2,9,0] 0 = true := by
  decide

private theorem row_400 :
    checkRow certificate restrictedPred [13,7,8,2,9,1] 3 = true := by
  decide

private theorem row_401 :
    checkRow certificate restrictedPred [13,7,8,2,9,2] 3 = true := by
  decide

private theorem row_402 :
    checkRow certificate restrictedPred [13,7,8,2,9,3] 3 = true := by
  decide

private theorem row_403 :
    checkRow certificate restrictedPred [13,7,8,2,9,4] 3 = true := by
  decide

private theorem row_404 :
    checkRow certificate restrictedPred [13,7,8,2,9,5] 3 = true := by
  decide

private theorem row_405 :
    checkRow certificate restrictedPred [13,7,8,2,9,6] 3 = true := by
  decide

private theorem row_406 :
    checkRow certificate restrictedPred [13,7,8,2,9,7] 3 = true := by
  decide

private theorem row_407 :
    checkRow certificate restrictedPred [13,7,8,2,9,8] 3 = true := by
  decide

private theorem row_408 :
    checkRow certificate restrictedPred [13,7,8,2,9,9] 7 = true := by
  decide

private theorem row_409 :
    checkRow certificate restrictedPred [13,7,8,2,9,10] 3 = true := by
  decide

private theorem row_410 :
    checkRow certificate restrictedPred [13,7,8,2,9,11] 3 = true := by
  decide

private theorem row_411 :
    checkRow certificate restrictedPred [13,7,8,2,9,12] 3 = true := by
  decide

private theorem row_412 :
    checkRow certificate restrictedPred [13,7,8,2,9,13] 3 = true := by
  decide

private theorem row_413 :
    checkRow certificate restrictedPred [13,7,8,2,9,14] 3 = true := by
  decide

private theorem row_414 :
    checkRow certificate restrictedPred [13,7,8,2,9,15] 7 = true := by
  decide

private theorem row_415 :
    checkRow certificate restrictedPred [13,7,8,2,9,16] 7 = true := by
  decide

private theorem row_416 :
    checkRow certificate restrictedPred [13,7,8,2,9,17] 7 = true := by
  decide

private theorem row_417 :
    checkRow certificate restrictedPred [13,7,8,2,9,18] 7 = true := by
  decide

private theorem row_418 :
    checkRow certificate restrictedPred [15,7,6,4,9,0] 0 = true := by
  decide

private theorem row_419 :
    checkRow certificate restrictedPred [15,7,6,4,9,1] 1 = true := by
  decide

private theorem row_420 :
    checkRow certificate restrictedPred [15,7,6,4,9,2] 1 = true := by
  decide

private theorem row_421 :
    checkRow certificate restrictedPred [15,7,6,4,9,3] 1 = true := by
  decide

private theorem row_422 :
    checkRow certificate restrictedPred [15,7,6,4,9,4] 1 = true := by
  decide

private theorem row_423 :
    checkRow certificate restrictedPred [15,7,6,4,9,5] 1 = true := by
  decide

private theorem row_424 :
    checkRow certificate restrictedPred [15,7,6,4,9,6] 1 = true := by
  decide

private theorem row_425 :
    checkRow certificate restrictedPred [15,7,6,4,9,7] 1 = true := by
  decide

private theorem row_426 :
    checkRow certificate restrictedPred [15,7,6,4,9,8] 1 = true := by
  decide

private theorem row_427 :
    checkRow certificate restrictedPred [15,7,6,4,9,9] 5 = true := by
  decide

private theorem row_428 :
    checkRow certificate restrictedPred [15,7,6,4,9,10] 1 = true := by
  decide

private theorem row_429 :
    checkRow certificate restrictedPred [15,7,6,4,9,11] 1 = true := by
  decide

private theorem row_430 :
    checkRow certificate restrictedPred [15,7,6,4,9,12] 1 = true := by
  decide

private theorem row_431 :
    checkRow certificate restrictedPred [15,7,6,4,9,13] 1 = true := by
  decide

private theorem row_432 :
    checkRow certificate restrictedPred [15,7,6,4,9,14] 1 = true := by
  decide

private theorem row_433 :
    checkRow certificate restrictedPred [15,7,6,4,9,15] 1 = true := by
  decide

private theorem row_434 :
    checkRow certificate restrictedPred [15,7,6,4,9,16] 1 = true := by
  decide

private theorem row_435 :
    checkRow certificate restrictedPred [15,7,6,4,9,17] 5 = true := by
  decide

private theorem row_436 :
    checkRow certificate restrictedPred [15,7,6,4,9,18] 5 = true := by
  decide

private theorem row_437 :
    checkRow certificate restrictedPred [16,15,15,5,9,0] 0 = true := by
  decide

private theorem row_438 :
    checkRow certificate restrictedPred [16,15,15,5,9,1] 1 = true := by
  decide

private theorem row_439 :
    checkRow certificate restrictedPred [16,15,15,5,9,2] 1 = true := by
  decide

private theorem row_440 :
    checkRow certificate restrictedPred [16,15,15,5,9,3] 1 = true := by
  decide

private theorem row_441 :
    checkRow certificate restrictedPred [16,15,15,5,9,4] 1 = true := by
  decide

private theorem row_442 :
    checkRow certificate restrictedPred [16,15,15,5,9,5] 1 = true := by
  decide

private theorem row_443 :
    checkRow certificate restrictedPred [16,15,15,5,9,6] 1 = true := by
  decide

private theorem row_444 :
    checkRow certificate restrictedPred [16,15,15,5,9,7] 1 = true := by
  decide

private theorem row_445 :
    checkRow certificate restrictedPred [16,15,15,5,9,8] 1 = true := by
  decide

private theorem row_446 :
    checkRow certificate restrictedPred [16,15,15,5,9,9] 7 = true := by
  decide

private theorem row_447 :
    checkRow certificate restrictedPred [16,15,15,5,9,10] 2 = true := by
  decide

private theorem row_448 :
    checkRow certificate restrictedPred [16,15,15,5,9,11] 7 = true := by
  decide

private theorem row_449 :
    checkRow certificate restrictedPred [16,15,15,5,9,12] 7 = true := by
  decide

private theorem row_450 :
    checkRow certificate restrictedPred [16,15,15,5,9,13] 7 = true := by
  decide

private theorem row_451 :
    checkRow certificate restrictedPred [16,15,15,5,9,14] 7 = true := by
  decide

private theorem row_452 :
    checkRow certificate restrictedPred [16,15,15,5,9,15] 7 = true := by
  decide

private theorem row_453 :
    checkRow certificate restrictedPred [16,15,15,5,9,16] 7 = true := by
  decide

private theorem row_454 :
    checkRow certificate restrictedPred [16,15,15,5,9,17] 7 = true := by
  decide

private theorem row_455 :
    checkRow certificate restrictedPred [16,15,15,5,9,18] 7 = true := by
  decide

private theorem row_456 :
    checkRow certificate restrictedPred [16,15,15,5,18,0] 3 = true := by
  decide

private theorem row_457 :
    checkRow certificate restrictedPred [16,15,15,5,18,1] 3 = true := by
  decide

private theorem row_458 :
    checkRow certificate restrictedPred [16,15,15,5,18,2] 3 = true := by
  decide

private theorem row_459 :
    checkRow certificate restrictedPred [16,15,15,5,18,3] 3 = true := by
  decide

private theorem row_460 :
    checkRow certificate restrictedPred [16,15,15,5,18,4] 3 = true := by
  decide

private theorem row_461 :
    checkRow certificate restrictedPred [16,15,15,5,18,5] 3 = true := by
  decide

private theorem row_462 :
    checkRow certificate restrictedPred [16,15,15,5,18,6] 3 = true := by
  decide

private theorem row_463 :
    checkRow certificate restrictedPred [16,15,15,5,18,7] 3 = true := by
  decide

private theorem row_464 :
    checkRow certificate restrictedPred [16,15,15,5,18,8] 1 = true := by
  decide

private theorem row_465 :
    checkRow certificate restrictedPred [16,15,15,5,18,9] 3 = true := by
  decide

private theorem row_466 :
    checkRow certificate restrictedPred [16,15,15,5,18,10] 1 = true := by
  decide

private theorem row_467 :
    checkRow certificate restrictedPred [16,15,15,5,18,11] 1 = true := by
  decide

private theorem row_468 :
    checkRow certificate restrictedPred [16,15,15,5,18,12] 1 = true := by
  decide

private theorem row_469 :
    checkRow certificate restrictedPred [16,15,15,5,18,13] 1 = true := by
  decide

private theorem row_470 :
    checkRow certificate restrictedPred [16,15,15,5,18,14] 1 = true := by
  decide

private theorem row_471 :
    checkRow certificate restrictedPred [16,15,15,5,18,15] 1 = true := by
  decide

private theorem row_472 :
    checkRow certificate restrictedPred [16,15,15,5,18,16] 1 = true := by
  decide

private theorem row_473 :
    checkRow certificate restrictedPred [16,15,15,5,18,17] 1 = true := by
  decide

private theorem row_474 :
    checkRow certificate restrictedPred [16,15,15,5,18,18] 0 = true := by
  decide

private theorem row_475 :
    checkRow certificate restrictedPred [17,9,7,14,3,0] 5 = true := by
  decide

private theorem row_476 :
    checkRow certificate restrictedPred [17,9,7,14,3,1] 5 = true := by
  decide

private theorem row_477 :
    checkRow certificate restrictedPred [17,9,7,14,3,2] 5 = true := by
  decide

private theorem row_478 :
    checkRow certificate restrictedPred [17,9,7,14,3,3] 5 = true := by
  decide

private theorem row_479 :
    checkRow certificate restrictedPred [17,9,7,14,3,4] 5 = true := by
  decide

private theorem row_480 :
    checkRow certificate restrictedPred [17,9,7,14,3,5] 1 = true := by
  decide

private theorem row_481 :
    checkRow certificate restrictedPred [17,9,7,14,3,6] 1 = true := by
  decide

private theorem row_482 :
    checkRow certificate restrictedPred [17,9,7,14,3,7] 1 = true := by
  decide

private theorem row_483 :
    checkRow certificate restrictedPred [17,9,7,14,3,8] 1 = true := by
  decide

private theorem row_484 :
    checkRow certificate restrictedPred [17,9,7,14,3,9] 1 = true := by
  decide

private theorem row_485 :
    checkRow certificate restrictedPred [17,9,7,14,3,10] 1 = true := by
  decide

private theorem row_486 :
    checkRow certificate restrictedPred [17,9,7,14,3,11] 1 = true := by
  decide

private theorem row_487 :
    checkRow certificate restrictedPred [17,9,7,14,3,12] 1 = true := by
  decide

private theorem row_488 :
    checkRow certificate restrictedPred [17,9,7,14,3,13] 1 = true := by
  decide

private theorem row_489 :
    checkRow certificate restrictedPred [17,9,7,14,3,14] 1 = true := by
  decide

private theorem row_490 :
    checkRow certificate restrictedPred [17,9,7,14,3,15] 1 = true := by
  decide

private theorem row_491 :
    checkRow certificate restrictedPred [17,9,7,14,3,16] 1 = true := by
  decide

private theorem row_492 :
    checkRow certificate restrictedPred [17,9,7,14,3,17] 1 = true := by
  decide

private theorem row_493 :
    checkRow certificate restrictedPred [17,9,7,14,3,18] 1 = true := by
  decide

private theorem row_494 :
    checkRow certificate restrictedPred [17,9,7,14,4,0] 0 = true := by
  decide

private theorem row_495 :
    checkRow certificate restrictedPred [17,9,7,14,4,1] 1 = true := by
  decide

private theorem row_496 :
    checkRow certificate restrictedPred [17,9,7,14,4,2] 1 = true := by
  decide

private theorem row_497 :
    checkRow certificate restrictedPred [17,9,7,14,4,3] 1 = true := by
  decide

private theorem row_498 :
    checkRow certificate restrictedPred [17,9,7,14,4,4] 1 = true := by
  decide

private theorem row_499 :
    checkRow certificate restrictedPred [17,9,7,14,4,5] 5 = true := by
  decide

private theorem row_500 :
    checkRow certificate restrictedPred [17,9,7,14,4,6] 5 = true := by
  decide

private theorem row_501 :
    checkRow certificate restrictedPred [17,9,7,14,4,7] 5 = true := by
  decide

private theorem row_502 :
    checkRow certificate restrictedPred [17,9,7,14,4,8] 5 = true := by
  decide

private theorem row_503 :
    checkRow certificate restrictedPred [17,9,7,14,4,9] 5 = true := by
  decide

private theorem row_504 :
    checkRow certificate restrictedPred [17,9,7,14,4,10] 5 = true := by
  decide

private theorem row_505 :
    checkRow certificate restrictedPred [17,9,7,14,4,11] 5 = true := by
  decide

private theorem row_506 :
    checkRow certificate restrictedPred [17,9,7,14,4,12] 5 = true := by
  decide

private theorem row_507 :
    checkRow certificate restrictedPred [17,9,7,14,4,13] 5 = true := by
  decide

private theorem row_508 :
    checkRow certificate restrictedPred [17,9,7,14,4,14] 5 = true := by
  decide

private theorem row_509 :
    checkRow certificate restrictedPred [17,9,7,14,4,15] 5 = true := by
  decide

private theorem row_510 :
    checkRow certificate restrictedPred [17,9,7,14,4,16] 5 = true := by
  decide

private theorem row_511 :
    checkRow certificate restrictedPred [17,9,7,14,4,17] 5 = true := by
  decide

private theorem row_512 :
    checkRow certificate restrictedPred [17,9,7,14,4,18] 5 = true := by
  decide

private theorem row_513 :
    checkRow certificate restrictedPred [17,15,16,9,1,0] 8 = true := by
  decide

private theorem row_514 :
    checkRow certificate restrictedPred [17,15,16,9,1,1] 8 = true := by
  decide

private theorem row_515 :
    checkRow certificate restrictedPred [17,15,16,9,1,2] 3 = true := by
  decide

private theorem row_516 :
    checkRow certificate restrictedPred [17,15,16,9,1,3] 3 = true := by
  decide

private theorem row_517 :
    checkRow certificate restrictedPred [17,15,16,9,1,4] 3 = true := by
  decide

private theorem row_518 :
    checkRow certificate restrictedPred [17,15,16,9,1,5] 3 = true := by
  decide

private theorem row_519 :
    checkRow certificate restrictedPred [17,15,16,9,1,6] 3 = true := by
  decide

private theorem row_520 :
    checkRow certificate restrictedPred [17,15,16,9,1,7] 3 = true := by
  decide

private theorem row_521 :
    checkRow certificate restrictedPred [17,15,16,9,1,8] 3 = true := by
  decide

private theorem row_522 :
    checkRow certificate restrictedPred [17,15,16,9,1,9] 3 = true := by
  decide

private theorem row_523 :
    checkRow certificate restrictedPred [17,15,16,9,1,10] 3 = true := by
  decide

private theorem row_524 :
    checkRow certificate restrictedPred [17,15,16,9,1,11] 3 = true := by
  decide

private theorem row_525 :
    checkRow certificate restrictedPred [17,15,16,9,1,12] 3 = true := by
  decide

private theorem row_526 :
    checkRow certificate restrictedPred [17,15,16,9,1,13] 3 = true := by
  decide

private theorem row_527 :
    checkRow certificate restrictedPred [17,15,16,9,1,14] 3 = true := by
  decide

private theorem row_528 :
    checkRow certificate restrictedPred [17,15,16,9,1,15] 3 = true := by
  decide

private theorem row_529 :
    checkRow certificate restrictedPred [17,15,16,9,1,16] 3 = true := by
  decide

private theorem row_530 :
    checkRow certificate restrictedPred [17,15,16,9,1,17] 3 = true := by
  decide

private theorem row_531 :
    checkRow certificate restrictedPred [17,15,16,9,1,18] 3 = true := by
  decide

private theorem row_532 :
    checkRow certificate restrictedPred [17,15,16,9,2,0] 3 = true := by
  decide

private theorem row_533 :
    checkRow certificate restrictedPred [17,15,16,9,2,1] 3 = true := by
  decide

private theorem row_534 :
    checkRow certificate restrictedPred [17,15,16,9,2,2] 3 = true := by
  decide

private theorem row_535 :
    checkRow certificate restrictedPred [17,15,16,9,2,3] 3 = true := by
  decide

private theorem row_536 :
    checkRow certificate restrictedPred [17,15,16,9,2,4] 3 = true := by
  decide

private theorem row_537 :
    checkRow certificate restrictedPred [17,15,16,9,2,5] 3 = true := by
  decide

private theorem row_538 :
    checkRow certificate restrictedPred [17,15,16,9,2,6] 3 = true := by
  decide

private theorem row_539 :
    checkRow certificate restrictedPred [17,15,16,9,2,7] 3 = true := by
  decide

private theorem row_540 :
    checkRow certificate restrictedPred [17,15,16,9,2,8] 3 = true := by
  decide

private theorem row_541 :
    checkRow certificate restrictedPred [17,15,16,9,2,9] 3 = true := by
  decide

private theorem row_542 :
    checkRow certificate restrictedPred [17,15,16,9,2,10] 3 = true := by
  decide

private theorem row_543 :
    checkRow certificate restrictedPred [17,15,16,9,2,11] 3 = true := by
  decide

private theorem row_544 :
    checkRow certificate restrictedPred [17,15,16,9,2,12] 3 = true := by
  decide

private theorem row_545 :
    checkRow certificate restrictedPred [17,15,16,9,2,13] 3 = true := by
  decide

private theorem row_546 :
    checkRow certificate restrictedPred [17,15,16,9,2,14] 2 = true := by
  decide

private theorem row_547 :
    checkRow certificate restrictedPred [17,15,16,9,2,15] 2 = true := by
  decide

private theorem row_548 :
    checkRow certificate restrictedPred [17,15,16,9,2,16] 2 = true := by
  decide

private theorem row_549 :
    checkRow certificate restrictedPred [17,15,16,9,2,17] 2 = true := by
  decide

private theorem row_550 :
    checkRow certificate restrictedPred [17,15,16,9,2,18] 0 = true := by
  decide

private theorem row_551 :
    checkRow certificate restrictedPred [18,7,4,5,2,0] 1 = true := by
  decide

private theorem row_552 :
    checkRow certificate restrictedPred [18,7,4,5,2,1] 1 = true := by
  decide

private theorem row_553 :
    checkRow certificate restrictedPred [18,7,4,5,2,2] 2 = true := by
  decide

private theorem row_554 :
    checkRow certificate restrictedPred [18,7,4,5,2,3] 2 = true := by
  decide

private theorem row_555 :
    checkRow certificate restrictedPred [18,7,4,5,2,4] 2 = true := by
  decide

private theorem row_556 :
    checkRow certificate restrictedPred [18,7,4,5,2,5] 2 = true := by
  decide

private theorem row_557 :
    checkRow certificate restrictedPred [18,7,4,5,2,6] 2 = true := by
  decide

private theorem row_558 :
    checkRow certificate restrictedPred [18,7,4,5,2,7] 2 = true := by
  decide

private theorem row_559 :
    checkRow certificate restrictedPred [18,7,4,5,2,8] 2 = true := by
  decide

private theorem row_560 :
    checkRow certificate restrictedPred [18,7,4,5,2,9] 2 = true := by
  decide

private theorem row_561 :
    checkRow certificate restrictedPred [18,7,4,5,2,10] 2 = true := by
  decide

private theorem row_562 :
    checkRow certificate restrictedPred [18,7,4,5,2,11] 2 = true := by
  decide

private theorem row_563 :
    checkRow certificate restrictedPred [18,7,4,5,2,12] 2 = true := by
  decide

private theorem row_564 :
    checkRow certificate restrictedPred [18,7,4,5,2,13] 2 = true := by
  decide

private theorem row_565 :
    checkRow certificate restrictedPred [18,7,4,5,2,14] 2 = true := by
  decide

private theorem row_566 :
    checkRow certificate restrictedPred [18,7,4,5,2,15] 2 = true := by
  decide

private theorem row_567 :
    checkRow certificate restrictedPred [18,7,4,5,2,16] 2 = true := by
  decide

private theorem row_568 :
    checkRow certificate restrictedPred [18,7,4,5,2,17] 2 = true := by
  decide

private theorem row_569 :
    checkRow certificate restrictedPred [18,7,4,5,2,18] 6 = true := by
  decide

private theorem row_570 :
    checkRow certificate restrictedPred [18,7,4,5,11,0] 6 = true := by
  decide

private theorem row_571 :
    checkRow certificate restrictedPred [18,7,4,5,11,1] 6 = true := by
  decide

private theorem row_572 :
    checkRow certificate restrictedPred [18,7,4,5,11,2] 10 = true := by
  decide

private theorem row_573 :
    checkRow certificate restrictedPred [18,7,4,5,11,3] 10 = true := by
  decide

private theorem row_574 :
    checkRow certificate restrictedPred [18,7,4,5,11,4] 10 = true := by
  decide

private theorem row_575 :
    checkRow certificate restrictedPred [18,7,4,5,11,5] 10 = true := by
  decide

private theorem row_576 :
    checkRow certificate restrictedPred [18,7,4,5,11,6] 10 = true := by
  decide

private theorem row_577 :
    checkRow certificate restrictedPred [18,7,4,5,11,7] 10 = true := by
  decide

private theorem row_578 :
    checkRow certificate restrictedPred [18,7,4,5,11,8] 10 = true := by
  decide

private theorem row_579 :
    checkRow certificate restrictedPred [18,7,4,5,11,9] 10 = true := by
  decide

private theorem row_580 :
    checkRow certificate restrictedPred [18,7,4,5,11,10] 10 = true := by
  decide

private theorem row_581 :
    checkRow certificate restrictedPred [18,7,4,5,11,11] 10 = true := by
  decide

private theorem row_582 :
    checkRow certificate restrictedPred [18,7,4,5,11,12] 10 = true := by
  decide

private theorem row_583 :
    checkRow certificate restrictedPred [18,7,4,5,11,13] 10 = true := by
  decide

private theorem row_584 :
    checkRow certificate restrictedPred [18,7,4,5,11,14] 10 = true := by
  decide

private theorem row_585 :
    checkRow certificate restrictedPred [18,7,4,5,11,15] 10 = true := by
  decide

private theorem row_586 :
    checkRow certificate restrictedPred [18,7,4,5,11,16] 10 = true := by
  decide

private theorem row_587 :
    checkRow certificate restrictedPred [18,7,4,5,11,17] 10 = true := by
  decide

private theorem row_588 :
    checkRow certificate restrictedPred [18,7,4,5,11,18] 0 = true := by
  decide

theorem checked_rows : CheckedRows certificate restrictedPred := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, row_000, True.intro⟩, row_001, True.intro⟩, row_002, ⟨True.intro, row_003, True.intro⟩⟩, row_004, ⟨⟨⟨True.intro, row_005, True.intro⟩, row_006, True.intro⟩, row_007, ⟨True.intro, row_008, True.intro⟩⟩⟩, row_009, ⟨⟨⟨⟨True.intro, row_010, True.intro⟩, row_011, True.intro⟩, row_012, ⟨True.intro, row_013, True.intro⟩⟩, row_014, ⟨⟨True.intro, row_015, True.intro⟩, row_016, ⟨True.intro, row_017, True.intro⟩⟩⟩⟩, row_018, ⟨⟨⟨⟨⟨True.intro, row_019, True.intro⟩, row_020, True.intro⟩, row_021, ⟨True.intro, row_022, True.intro⟩⟩, row_023, ⟨⟨True.intro, row_024, True.intro⟩, row_025, ⟨True.intro, row_026, True.intro⟩⟩⟩, row_027, ⟨⟨⟨⟨True.intro, row_028, True.intro⟩, row_029, True.intro⟩, row_030, ⟨True.intro, row_031, True.intro⟩⟩, row_032, ⟨⟨True.intro, row_033, True.intro⟩, row_034, ⟨True.intro, row_035, True.intro⟩⟩⟩⟩⟩, row_036, ⟨⟨⟨⟨⟨⟨True.intro, row_037, True.intro⟩, row_038, True.intro⟩, row_039, ⟨True.intro, row_040, True.intro⟩⟩, row_041, ⟨⟨⟨True.intro, row_042, True.intro⟩, row_043, True.intro⟩, row_044, ⟨True.intro, row_045, True.intro⟩⟩⟩, row_046, ⟨⟨⟨⟨True.intro, row_047, True.intro⟩, row_048, True.intro⟩, row_049, ⟨True.intro, row_050, True.intro⟩⟩, row_051, ⟨⟨True.intro, row_052, True.intro⟩, row_053, ⟨True.intro, row_054, True.intro⟩⟩⟩⟩, row_055, ⟨⟨⟨⟨⟨True.intro, row_056, True.intro⟩, row_057, True.intro⟩, row_058, ⟨True.intro, row_059, True.intro⟩⟩, row_060, ⟨⟨True.intro, row_061, True.intro⟩, row_062, ⟨True.intro, row_063, True.intro⟩⟩⟩, row_064, ⟨⟨⟨⟨True.intro, row_065, True.intro⟩, row_066, True.intro⟩, row_067, ⟨True.intro, row_068, True.intro⟩⟩, row_069, ⟨⟨True.intro, row_070, True.intro⟩, row_071, ⟨True.intro, row_072, True.intro⟩⟩⟩⟩⟩⟩, row_073, ⟨⟨⟨⟨⟨⟨⟨True.intro, row_074, True.intro⟩, row_075, True.intro⟩, row_076, ⟨True.intro, row_077, True.intro⟩⟩, row_078, ⟨⟨⟨True.intro, row_079, True.intro⟩, row_080, True.intro⟩, row_081, ⟨True.intro, row_082, True.intro⟩⟩⟩, row_083, ⟨⟨⟨⟨True.intro, row_084, True.intro⟩, row_085, True.intro⟩, row_086, ⟨True.intro, row_087, True.intro⟩⟩, row_088, ⟨⟨True.intro, row_089, True.intro⟩, row_090, ⟨True.intro, row_091, True.intro⟩⟩⟩⟩, row_092, ⟨⟨⟨⟨⟨True.intro, row_093, True.intro⟩, row_094, True.intro⟩, row_095, ⟨True.intro, row_096, True.intro⟩⟩, row_097, ⟨⟨True.intro, row_098, True.intro⟩, row_099, ⟨True.intro, row_100, True.intro⟩⟩⟩, row_101, ⟨⟨⟨⟨True.intro, row_102, True.intro⟩, row_103, True.intro⟩, row_104, ⟨True.intro, row_105, True.intro⟩⟩, row_106, ⟨⟨True.intro, row_107, True.intro⟩, row_108, ⟨True.intro, row_109, True.intro⟩⟩⟩⟩⟩, row_110, ⟨⟨⟨⟨⟨⟨True.intro, row_111, True.intro⟩, row_112, True.intro⟩, row_113, ⟨True.intro, row_114, True.intro⟩⟩, row_115, ⟨⟨⟨True.intro, row_116, True.intro⟩, row_117, True.intro⟩, row_118, ⟨True.intro, row_119, True.intro⟩⟩⟩, row_120, ⟨⟨⟨⟨True.intro, row_121, True.intro⟩, row_122, True.intro⟩, row_123, ⟨True.intro, row_124, True.intro⟩⟩, row_125, ⟨⟨True.intro, row_126, True.intro⟩, row_127, ⟨True.intro, row_128, True.intro⟩⟩⟩⟩, row_129, ⟨⟨⟨⟨⟨True.intro, row_130, True.intro⟩, row_131, True.intro⟩, row_132, ⟨True.intro, row_133, True.intro⟩⟩, row_134, ⟨⟨True.intro, row_135, True.intro⟩, row_136, ⟨True.intro, row_137, True.intro⟩⟩⟩, row_138, ⟨⟨⟨⟨True.intro, row_139, True.intro⟩, row_140, True.intro⟩, row_141, ⟨True.intro, row_142, True.intro⟩⟩, row_143, ⟨⟨True.intro, row_144, True.intro⟩, row_145, ⟨True.intro, row_146, True.intro⟩⟩⟩⟩⟩⟩⟩, row_147, ⟨⟨⟨⟨⟨⟨⟨⟨True.intro, row_148, True.intro⟩, row_149, True.intro⟩, row_150, ⟨True.intro, row_151, True.intro⟩⟩, row_152, ⟨⟨⟨True.intro, row_153, True.intro⟩, row_154, True.intro⟩, row_155, ⟨True.intro, row_156, True.intro⟩⟩⟩, row_157, ⟨⟨⟨⟨True.intro, row_158, True.intro⟩, row_159, True.intro⟩, row_160, ⟨True.intro, row_161, True.intro⟩⟩, row_162, ⟨⟨True.intro, row_163, True.intro⟩, row_164, ⟨True.intro, row_165, True.intro⟩⟩⟩⟩, row_166, ⟨⟨⟨⟨⟨True.intro, row_167, True.intro⟩, row_168, True.intro⟩, row_169, ⟨True.intro, row_170, True.intro⟩⟩, row_171, ⟨⟨True.intro, row_172, True.intro⟩, row_173, ⟨True.intro, row_174, True.intro⟩⟩⟩, row_175, ⟨⟨⟨⟨True.intro, row_176, True.intro⟩, row_177, True.intro⟩, row_178, ⟨True.intro, row_179, True.intro⟩⟩, row_180, ⟨⟨True.intro, row_181, True.intro⟩, row_182, ⟨True.intro, row_183, True.intro⟩⟩⟩⟩⟩, row_184, ⟨⟨⟨⟨⟨⟨True.intro, row_185, True.intro⟩, row_186, True.intro⟩, row_187, ⟨True.intro, row_188, True.intro⟩⟩, row_189, ⟨⟨⟨True.intro, row_190, True.intro⟩, row_191, True.intro⟩, row_192, ⟨True.intro, row_193, True.intro⟩⟩⟩, row_194, ⟨⟨⟨⟨True.intro, row_195, True.intro⟩, row_196, True.intro⟩, row_197, ⟨True.intro, row_198, True.intro⟩⟩, row_199, ⟨⟨True.intro, row_200, True.intro⟩, row_201, ⟨True.intro, row_202, True.intro⟩⟩⟩⟩, row_203, ⟨⟨⟨⟨⟨True.intro, row_204, True.intro⟩, row_205, True.intro⟩, row_206, ⟨True.intro, row_207, True.intro⟩⟩, row_208, ⟨⟨True.intro, row_209, True.intro⟩, row_210, ⟨True.intro, row_211, True.intro⟩⟩⟩, row_212, ⟨⟨⟨⟨True.intro, row_213, True.intro⟩, row_214, True.intro⟩, row_215, ⟨True.intro, row_216, True.intro⟩⟩, row_217, ⟨⟨True.intro, row_218, True.intro⟩, row_219, ⟨True.intro, row_220, True.intro⟩⟩⟩⟩⟩⟩, row_221, ⟨⟨⟨⟨⟨⟨⟨True.intro, row_222, True.intro⟩, row_223, True.intro⟩, row_224, ⟨True.intro, row_225, True.intro⟩⟩, row_226, ⟨⟨⟨True.intro, row_227, True.intro⟩, row_228, True.intro⟩, row_229, ⟨True.intro, row_230, True.intro⟩⟩⟩, row_231, ⟨⟨⟨⟨True.intro, row_232, True.intro⟩, row_233, True.intro⟩, row_234, ⟨True.intro, row_235, True.intro⟩⟩, row_236, ⟨⟨True.intro, row_237, True.intro⟩, row_238, ⟨True.intro, row_239, True.intro⟩⟩⟩⟩, row_240, ⟨⟨⟨⟨⟨True.intro, row_241, True.intro⟩, row_242, True.intro⟩, row_243, ⟨True.intro, row_244, True.intro⟩⟩, row_245, ⟨⟨True.intro, row_246, True.intro⟩, row_247, ⟨True.intro, row_248, True.intro⟩⟩⟩, row_249, ⟨⟨⟨⟨True.intro, row_250, True.intro⟩, row_251, True.intro⟩, row_252, ⟨True.intro, row_253, True.intro⟩⟩, row_254, ⟨⟨True.intro, row_255, True.intro⟩, row_256, ⟨True.intro, row_257, True.intro⟩⟩⟩⟩⟩, row_258, ⟨⟨⟨⟨⟨⟨True.intro, row_259, True.intro⟩, row_260, True.intro⟩, row_261, ⟨True.intro, row_262, True.intro⟩⟩, row_263, ⟨⟨True.intro, row_264, True.intro⟩, row_265, ⟨True.intro, row_266, True.intro⟩⟩⟩, row_267, ⟨⟨⟨⟨True.intro, row_268, True.intro⟩, row_269, True.intro⟩, row_270, ⟨True.intro, row_271, True.intro⟩⟩, row_272, ⟨⟨True.intro, row_273, True.intro⟩, row_274, ⟨True.intro, row_275, True.intro⟩⟩⟩⟩, row_276, ⟨⟨⟨⟨⟨True.intro, row_277, True.intro⟩, row_278, True.intro⟩, row_279, ⟨True.intro, row_280, True.intro⟩⟩, row_281, ⟨⟨True.intro, row_282, True.intro⟩, row_283, ⟨True.intro, row_284, True.intro⟩⟩⟩, row_285, ⟨⟨⟨⟨True.intro, row_286, True.intro⟩, row_287, True.intro⟩, row_288, ⟨True.intro, row_289, True.intro⟩⟩, row_290, ⟨⟨True.intro, row_291, True.intro⟩, row_292, ⟨True.intro, row_293, True.intro⟩⟩⟩⟩⟩⟩⟩⟩, row_294, ⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, row_295, True.intro⟩, row_296, True.intro⟩, row_297, ⟨True.intro, row_298, True.intro⟩⟩, row_299, ⟨⟨⟨True.intro, row_300, True.intro⟩, row_301, True.intro⟩, row_302, ⟨True.intro, row_303, True.intro⟩⟩⟩, row_304, ⟨⟨⟨⟨True.intro, row_305, True.intro⟩, row_306, True.intro⟩, row_307, ⟨True.intro, row_308, True.intro⟩⟩, row_309, ⟨⟨True.intro, row_310, True.intro⟩, row_311, ⟨True.intro, row_312, True.intro⟩⟩⟩⟩, row_313, ⟨⟨⟨⟨⟨True.intro, row_314, True.intro⟩, row_315, True.intro⟩, row_316, ⟨True.intro, row_317, True.intro⟩⟩, row_318, ⟨⟨True.intro, row_319, True.intro⟩, row_320, ⟨True.intro, row_321, True.intro⟩⟩⟩, row_322, ⟨⟨⟨⟨True.intro, row_323, True.intro⟩, row_324, True.intro⟩, row_325, ⟨True.intro, row_326, True.intro⟩⟩, row_327, ⟨⟨True.intro, row_328, True.intro⟩, row_329, ⟨True.intro, row_330, True.intro⟩⟩⟩⟩⟩, row_331, ⟨⟨⟨⟨⟨⟨True.intro, row_332, True.intro⟩, row_333, True.intro⟩, row_334, ⟨True.intro, row_335, True.intro⟩⟩, row_336, ⟨⟨⟨True.intro, row_337, True.intro⟩, row_338, True.intro⟩, row_339, ⟨True.intro, row_340, True.intro⟩⟩⟩, row_341, ⟨⟨⟨⟨True.intro, row_342, True.intro⟩, row_343, True.intro⟩, row_344, ⟨True.intro, row_345, True.intro⟩⟩, row_346, ⟨⟨True.intro, row_347, True.intro⟩, row_348, ⟨True.intro, row_349, True.intro⟩⟩⟩⟩, row_350, ⟨⟨⟨⟨⟨True.intro, row_351, True.intro⟩, row_352, True.intro⟩, row_353, ⟨True.intro, row_354, True.intro⟩⟩, row_355, ⟨⟨True.intro, row_356, True.intro⟩, row_357, ⟨True.intro, row_358, True.intro⟩⟩⟩, row_359, ⟨⟨⟨⟨True.intro, row_360, True.intro⟩, row_361, True.intro⟩, row_362, ⟨True.intro, row_363, True.intro⟩⟩, row_364, ⟨⟨True.intro, row_365, True.intro⟩, row_366, ⟨True.intro, row_367, True.intro⟩⟩⟩⟩⟩⟩, row_368, ⟨⟨⟨⟨⟨⟨⟨True.intro, row_369, True.intro⟩, row_370, True.intro⟩, row_371, ⟨True.intro, row_372, True.intro⟩⟩, row_373, ⟨⟨⟨True.intro, row_374, True.intro⟩, row_375, True.intro⟩, row_376, ⟨True.intro, row_377, True.intro⟩⟩⟩, row_378, ⟨⟨⟨⟨True.intro, row_379, True.intro⟩, row_380, True.intro⟩, row_381, ⟨True.intro, row_382, True.intro⟩⟩, row_383, ⟨⟨True.intro, row_384, True.intro⟩, row_385, ⟨True.intro, row_386, True.intro⟩⟩⟩⟩, row_387, ⟨⟨⟨⟨⟨True.intro, row_388, True.intro⟩, row_389, True.intro⟩, row_390, ⟨True.intro, row_391, True.intro⟩⟩, row_392, ⟨⟨True.intro, row_393, True.intro⟩, row_394, ⟨True.intro, row_395, True.intro⟩⟩⟩, row_396, ⟨⟨⟨⟨True.intro, row_397, True.intro⟩, row_398, True.intro⟩, row_399, ⟨True.intro, row_400, True.intro⟩⟩, row_401, ⟨⟨True.intro, row_402, True.intro⟩, row_403, ⟨True.intro, row_404, True.intro⟩⟩⟩⟩⟩, row_405, ⟨⟨⟨⟨⟨⟨True.intro, row_406, True.intro⟩, row_407, True.intro⟩, row_408, ⟨True.intro, row_409, True.intro⟩⟩, row_410, ⟨⟨⟨True.intro, row_411, True.intro⟩, row_412, True.intro⟩, row_413, ⟨True.intro, row_414, True.intro⟩⟩⟩, row_415, ⟨⟨⟨⟨True.intro, row_416, True.intro⟩, row_417, True.intro⟩, row_418, ⟨True.intro, row_419, True.intro⟩⟩, row_420, ⟨⟨True.intro, row_421, True.intro⟩, row_422, ⟨True.intro, row_423, True.intro⟩⟩⟩⟩, row_424, ⟨⟨⟨⟨⟨True.intro, row_425, True.intro⟩, row_426, True.intro⟩, row_427, ⟨True.intro, row_428, True.intro⟩⟩, row_429, ⟨⟨True.intro, row_430, True.intro⟩, row_431, ⟨True.intro, row_432, True.intro⟩⟩⟩, row_433, ⟨⟨⟨⟨True.intro, row_434, True.intro⟩, row_435, True.intro⟩, row_436, ⟨True.intro, row_437, True.intro⟩⟩, row_438, ⟨⟨True.intro, row_439, True.intro⟩, row_440, ⟨True.intro, row_441, True.intro⟩⟩⟩⟩⟩⟩⟩, row_442, ⟨⟨⟨⟨⟨⟨⟨⟨True.intro, row_443, True.intro⟩, row_444, True.intro⟩, row_445, ⟨True.intro, row_446, True.intro⟩⟩, row_447, ⟨⟨⟨True.intro, row_448, True.intro⟩, row_449, True.intro⟩, row_450, ⟨True.intro, row_451, True.intro⟩⟩⟩, row_452, ⟨⟨⟨⟨True.intro, row_453, True.intro⟩, row_454, True.intro⟩, row_455, ⟨True.intro, row_456, True.intro⟩⟩, row_457, ⟨⟨True.intro, row_458, True.intro⟩, row_459, ⟨True.intro, row_460, True.intro⟩⟩⟩⟩, row_461, ⟨⟨⟨⟨⟨True.intro, row_462, True.intro⟩, row_463, True.intro⟩, row_464, ⟨True.intro, row_465, True.intro⟩⟩, row_466, ⟨⟨True.intro, row_467, True.intro⟩, row_468, ⟨True.intro, row_469, True.intro⟩⟩⟩, row_470, ⟨⟨⟨⟨True.intro, row_471, True.intro⟩, row_472, True.intro⟩, row_473, ⟨True.intro, row_474, True.intro⟩⟩, row_475, ⟨⟨True.intro, row_476, True.intro⟩, row_477, ⟨True.intro, row_478, True.intro⟩⟩⟩⟩⟩, row_479, ⟨⟨⟨⟨⟨⟨True.intro, row_480, True.intro⟩, row_481, True.intro⟩, row_482, ⟨True.intro, row_483, True.intro⟩⟩, row_484, ⟨⟨⟨True.intro, row_485, True.intro⟩, row_486, True.intro⟩, row_487, ⟨True.intro, row_488, True.intro⟩⟩⟩, row_489, ⟨⟨⟨⟨True.intro, row_490, True.intro⟩, row_491, True.intro⟩, row_492, ⟨True.intro, row_493, True.intro⟩⟩, row_494, ⟨⟨True.intro, row_495, True.intro⟩, row_496, ⟨True.intro, row_497, True.intro⟩⟩⟩⟩, row_498, ⟨⟨⟨⟨⟨True.intro, row_499, True.intro⟩, row_500, True.intro⟩, row_501, ⟨True.intro, row_502, True.intro⟩⟩, row_503, ⟨⟨True.intro, row_504, True.intro⟩, row_505, ⟨True.intro, row_506, True.intro⟩⟩⟩, row_507, ⟨⟨⟨⟨True.intro, row_508, True.intro⟩, row_509, True.intro⟩, row_510, ⟨True.intro, row_511, True.intro⟩⟩, row_512, ⟨⟨True.intro, row_513, True.intro⟩, row_514, ⟨True.intro, row_515, True.intro⟩⟩⟩⟩⟩⟩, row_516, ⟨⟨⟨⟨⟨⟨⟨True.intro, row_517, True.intro⟩, row_518, True.intro⟩, row_519, ⟨True.intro, row_520, True.intro⟩⟩, row_521, ⟨⟨⟨True.intro, row_522, True.intro⟩, row_523, True.intro⟩, row_524, ⟨True.intro, row_525, True.intro⟩⟩⟩, row_526, ⟨⟨⟨⟨True.intro, row_527, True.intro⟩, row_528, True.intro⟩, row_529, ⟨True.intro, row_530, True.intro⟩⟩, row_531, ⟨⟨True.intro, row_532, True.intro⟩, row_533, ⟨True.intro, row_534, True.intro⟩⟩⟩⟩, row_535, ⟨⟨⟨⟨⟨True.intro, row_536, True.intro⟩, row_537, True.intro⟩, row_538, ⟨True.intro, row_539, True.intro⟩⟩, row_540, ⟨⟨True.intro, row_541, True.intro⟩, row_542, ⟨True.intro, row_543, True.intro⟩⟩⟩, row_544, ⟨⟨⟨⟨True.intro, row_545, True.intro⟩, row_546, True.intro⟩, row_547, ⟨True.intro, row_548, True.intro⟩⟩, row_549, ⟨⟨True.intro, row_550, True.intro⟩, row_551, ⟨True.intro, row_552, True.intro⟩⟩⟩⟩⟩, row_553, ⟨⟨⟨⟨⟨⟨True.intro, row_554, True.intro⟩, row_555, True.intro⟩, row_556, ⟨True.intro, row_557, True.intro⟩⟩, row_558, ⟨⟨True.intro, row_559, True.intro⟩, row_560, ⟨True.intro, row_561, True.intro⟩⟩⟩, row_562, ⟨⟨⟨⟨True.intro, row_563, True.intro⟩, row_564, True.intro⟩, row_565, ⟨True.intro, row_566, True.intro⟩⟩, row_567, ⟨⟨True.intro, row_568, True.intro⟩, row_569, ⟨True.intro, row_570, True.intro⟩⟩⟩⟩, row_571, ⟨⟨⟨⟨⟨True.intro, row_572, True.intro⟩, row_573, True.intro⟩, row_574, ⟨True.intro, row_575, True.intro⟩⟩, row_576, ⟨⟨True.intro, row_577, True.intro⟩, row_578, ⟨True.intro, row_579, True.intro⟩⟩⟩, row_580, ⟨⟨⟨⟨True.intro, row_581, True.intro⟩, row_582, True.intro⟩, row_583, ⟨True.intro, row_584, True.intro⟩⟩, row_585, ⟨⟨True.intro, row_586, True.intro⟩, row_587, ⟨True.intro, row_588, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem checked_initials :
    region.all (fun p => (List.range 19).all
      (fun s => checkInitial certificate 18 (p ++ [s]))) = true := by
  decide

private theorem initial_checked (p : Word) (s : Nat)
    (hp : p ∈ region) (hs : s < 19) :
    checkInitial certificate 18 (p ++ [s]) = true := by
  exact (List.all_eq_true.mp
    ((List.all_eq_true.mp checked_initials) p hp)) s (List.mem_range.mpr hs)

private theorem edge_complete (p q : Word) (h : RegionEdge p q) :
    q ∈ restrictedPred p := by
  simpa [restrictedPred, RegionEdge] using h

theorem restricted_path_length_le_eighteen
    (p : Word) (s n : Nat) (z : Word)
    (hp : p ∈ region) (hs : s < 19)
    (hpath : BackPath RegionEdge n (p ++ [s]) z) : n ≤ 18 := by
  exact initial_backPath_length_le checked_rows edge_complete hpath
    (initial_checked p s hp hs)

theorem no_positive_cycle
    (p : Word) (s n : Nat) (hp : p ∈ region) (hs : s < 19)
    (hn : 0 < n) (hpath : BackPath RegionEdge n (p ++ [s]) (p ++ [s])) :
    False := by
  obtain ⟨r, hr, _⟩ := checkInitial_sound (initial_checked p s hp hs)
  obtain ⟨t, ht, hle⟩ := backPath_rank checked_rows edge_complete hpath hr
  have hrt : r = t := Option.some.inj (hr.symm.trans ht)
  omega

#print axioms checked_rows
#print axioms checked_initials
#print axioms restricted_path_length_le_eighteen
#print axioms no_positive_cycle
end P196.Direct196Nongrowth.NeighborSixSavedComponent
