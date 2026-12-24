import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

namespace Agent104.DFASafety.Native22CoreFacts.ParentData.Part01
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def parents : Array (Option Nat) := #[some 85, some 86, some 87, some 88, none, some 98, none, none, some 101, some 109, some 1182, some 113, some 1184, some 108, none, some 1186, some 121, some 129, none, some 143, some 154, none, none, some 426, some 174, none, some 1167, none, some 11, none, none, some 13, some 14, some 62, some 470, some 471, none, some 591, none, none, some 666, none, some 463, none, none, none, some 563, some 566, some 562, some 1234, none, some 584, some 586, some 585, none, none, some 593, some 574, none, none, some 1241, some 584, some 586, some 585, some 583, some 587, none, some 906, none, none, none, some 505, none, none, some 887, some 524, none, some 525, some 556, none, some 690, none, some 677, some 681, some 842, none, some 706, none, some 709, none, none, none, some 759, none, some 758, some 708, some 707, some 710, some 750, some 1285, none, some 810, none, none, some 780, none, none, none, some 826, none, none, none, some 844, some 847, none, none, none, some 848, some 183, none, none, none, some 849, none, some 217, none, none, some 904, some 905, some 1246, some 907, some 908, some 499, none, none, none, none, some 550, none, none, none, none, none, none, none, none, none, some 72, none, none, some 181, none, some 650, some 651, some 676, some 678, some 674, none, none, none, none, none, some 125, none, none, none, none, none, none, none, none, some 173, some 618, some 623, none, none, none, none, none, some 622, none, none, none, none, none, none, none, none, none, some 420, none, none, none, some 182, none, some 569, none, none, some 1234, none, none, none, none, none, some 565, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 567, some 577, some 575, none, none, none, none, none, none, none, none, none, none, none, some 10, none, none, none, none, none, none, some 201, none, some 688, none, none, none, none, none, none, none, none, none, none]

theorem parent_count : parents.size = 256 := by
  decide +kernel

#print axioms parent_count
end Agent104.DFASafety.Native22CoreFacts.ParentData.Part01
