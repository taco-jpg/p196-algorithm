import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source15_66 : List (List Nat) := N228RootPrefix1817.extendOne [[11,9,7]]

def indices15_66 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_66 : stepCheck (tableFrame 15) source15_66 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_66 indices15_66 (by decide +kernel)

#print axioms checked15_66

def source15_67 : List (List Nat) := N228RootPrefix1817.extendOne [[11,9,8]]

def indices15_67 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_67 : stepCheck (tableFrame 15) source15_67 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_67 indices15_67 (by decide +kernel)

#print axioms checked15_67

def source15_68 : List (List Nat) := N228RootPrefix1817.extendOne [[11,9,9]]

def indices15_68 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(15,16),(17,18)]

theorem checked15_68 : stepCheck (tableFrame 15) source15_68 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_68 indices15_68 (by decide +kernel)

#print axioms checked15_68

def source15_69 : List (List Nat) := N228RootPrefix1817.extendOne [[11,9,10]]

def indices15_69 : List (Nat × Nat) := [(19,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(27,37),(38,39),(40,41),(42,43),(44,45),(46,47),(48,49),(50,51),(52,53),(54,55)]

theorem checked15_69 : stepCheck (tableFrame 15) source15_69 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_69 indices15_69 (by decide +kernel)

#print axioms checked15_69

def source15_70 : List (List Nat) := N228RootPrefix1817.extendOne [[11,9,11]]

def indices15_70 : List (Nat × Nat) := [(56,57),(58,59),(60,61),(62,63),(64,65),(66,67),(68,69),(70,71),(72,73),(64,74),(75,76),(77,78),(79,80),(81,82),(83,84),(85,86),(87,88),(89,90),(91,92)]

theorem checked15_70 : stepCheck (tableFrame 15) source15_70 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_70 indices15_70 (by decide +kernel)

#print axioms checked15_70

def source15_71 : List (List Nat) := N228RootPrefix1817.extendOne [[11,9,12]]

def indices15_71 : List (Nat × Nat) := [(93,94),(95,96),(97,98),(99,100),(101,102),(103,104),(105,106),(107,108),(109,110),(101,111),(112,113),(114,115),(116,117),(118,119),(120,121),(122,123),(124,125),(126,127),(128,129)]

theorem checked15_71 : stepCheck (tableFrame 15) source15_71 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_71 indices15_71 (by decide +kernel)

#print axioms checked15_71

end N228RootPrefix818
