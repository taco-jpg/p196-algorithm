import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source7_6 : List (List Nat) := N228RootPrefix1817.extendOne [[8,13,6]]

def indices7_6 : List (Nat × Nat) := [(222,223),(224,225),(226,227),(228,229),(230,231),(232,233),(234,235),(236,237),(238,239),(240,250),(241,242),(243,244),(245,246),(247,248),(249,250),(251,252),(253,254),(255,256),(257,258)]

theorem checked7_6 : stepCheck (tableFrame 7) source7_6 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_6 indices7_6 (by decide +kernel)

#print axioms checked7_6

def source7_7 : List (List Nat) := N228RootPrefix1817.extendOne [[8,13,7]]

def indices7_7 : List (Nat × Nat) := [(259,260),(261,262),(263,264),(265,266),(267,268),(269,270),(271,272),(273,274),(275,276),(277,287),(278,279),(280,281),(282,283),(284,285),(286,287),(288,289),(290,291),(292,293),(294,295)]

theorem checked7_7 : stepCheck (tableFrame 7) source7_7 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_7 indices7_7 (by decide +kernel)

#print axioms checked7_7

def source7_8 : List (List Nat) := N228RootPrefix1817.extendOne [[8,14,12]]

def indices7_8 : List (Nat × Nat) := [(296,297),(298,299),(300,301),(302,303),(304,305),(306,307),(308,309),(310,311),(312,313),(304,314),(315,316),(317,318),(319,320),(321,322),(323,324),(325,326),(327,328),(329,330),(331,332)]

theorem checked7_8 : stepCheck (tableFrame 7) source7_8 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_8 indices7_8 (by decide +kernel)

#print axioms checked7_8

def source7_9 : List (List Nat) := N228RootPrefix1817.extendOne [[8,14,13]]

def indices7_9 : List (Nat × Nat) := [(333,334),(335,336),(337,338),(339,340),(341,342),(343,344),(345,346),(347,348),(349,350),(341,351),(352,353),(354,355),(356,357),(358,359),(360,361),(362,363),(364,365),(366,367),(368,369)]

theorem checked7_9 : stepCheck (tableFrame 7) source7_9 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_9 indices7_9 (by decide +kernel)

#print axioms checked7_9

def source7_10 : List (List Nat) := N228RootPrefix1817.extendOne [[8,14,14]]

def indices7_10 : List (Nat × Nat) := [(370,371),(372,373),(374,375),(376,377),(378,379),(380,381),(382,383),(384,385),(386,387),(378,388),(389,390),(391,392),(393,394),(395,396),(397,398),(399,400),(401,402),(403,404),(405,406)]

theorem checked7_10 : stepCheck (tableFrame 7) source7_10 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_10 indices7_10 (by decide +kernel)

#print axioms checked7_10

def source7_11 : List (List Nat) := N228RootPrefix1817.extendOne [[8,14,15]]

def indices7_11 : List (Nat × Nat) := [(407,408),(409,410),(411,412),(413,414),(415,416),(417,418),(419,420),(421,422),(423,424),(415,425),(426,427),(428,429),(430,431),(432,433),(434,435),(436,437),(438,439),(440,441),(442,443)]

theorem checked7_11 : stepCheck (tableFrame 7) source7_11 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_11 indices7_11 (by decide +kernel)

#print axioms checked7_11

end N228RootPrefix818
