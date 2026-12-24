import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source15_78 : List (List Nat) := N228RootPrefix1817.extendOne [[11,11,10]]

def indices15_78 : List (Nat × Nat) := [(352,353),(354,355),(356,357),(358,359),(360,361),(362,363),(364,365),(366,367),(368,369),(360,370),(371,372),(373,374),(375,376),(377,378),(379,380),(381,382),(383,384),(385,386),(387,388)]

theorem checked15_78 : stepCheck (tableFrame 15) source15_78 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_78 indices15_78 (by decide +kernel)

#print axioms checked15_78

def source15_79 : List (List Nat) := N228RootPrefix1817.extendOne [[11,11,11]]

def indices15_79 : List (Nat × Nat) := [(389,390),(391,392),(393,394),(395,396),(397,398),(399,400),(401,402),(403,404),(405,406),(397,407),(408,409),(410,411),(412,413),(414,415),(416,417),(418,419),(420,421),(422,423),(424,425)]

theorem checked15_79 : stepCheck (tableFrame 15) source15_79 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_79 indices15_79 (by decide +kernel)

#print axioms checked15_79

def source15_80 : List (List Nat) := N228RootPrefix1817.extendOne [[11,11,12]]

def indices15_80 : List (Nat × Nat) := [(426,427),(428,429),(430,431),(432,433),(434,435),(436,437),(438,439),(440,441),(442,443),(434,444),(445,446),(447,448),(449,450),(451,452),(453,454),(455,456),(457,458),(459,460),(461,462)]

theorem checked15_80 : stepCheck (tableFrame 15) source15_80 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_80 indices15_80 (by decide +kernel)

#print axioms checked15_80

def source15_81 : List (List Nat) := N228RootPrefix1817.extendOne [[11,11,13]]

def indices15_81 : List (Nat × Nat) := [(463,464),(465,466),(467,468),(469,470),(471,472),(473,474),(475,476),(477,478),(479,480),(471,481),(482,483),(484,485),(486,487),(488,489),(490,491),(492,493),(494,495),(496,497),(498,499)]

theorem checked15_81 : stepCheck (tableFrame 15) source15_81 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_81 indices15_81 (by decide +kernel)

#print axioms checked15_81

def source15_82 : List (List Nat) := N228RootPrefix1817.extendOne [[11,11,14]]

def indices15_82 : List (Nat × Nat) := [(500,501),(502,503),(504,505),(506,507),(508,509),(510,511),(512,513),(514,515),(516,517),(508,518),(519,520),(521,522),(523,524),(525,526),(527,528),(529,530),(531,532),(533,534),(535,536)]

theorem checked15_82 : stepCheck (tableFrame 15) source15_82 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_82 indices15_82 (by decide +kernel)

#print axioms checked15_82

def source15_83 : List (List Nat) := N228RootPrefix1817.extendOne [[11,11,15]]

def indices15_83 : List (Nat × Nat) := [(537,538),(539,540),(541,542),(543,544),(545,546),(547,548),(549,550),(551,552),(553,554),(545,555),(556,557),(558,559),(560,561),(562,563),(564,565),(566,567),(568,569),(570,571),(572,573)]

theorem checked15_83 : stepCheck (tableFrame 15) source15_83 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_83 indices15_83 (by decide +kernel)

#print axioms checked15_83

end N228RootPrefix818
