import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source11_8 : List (List Nat) := [[14,12,9],[14,12,10],[14,12,11],[14,12,12],[14,12,13],[14,12,14],[14,13,13],[14,13,14],[14,13,15],[14,14,6],[14,14,7],[14,14,8],[14,14,9],[14,14,10],[14,14,11],[14,14,12],[14,14,13],[14,14,14],[14,14,15],[14,14,16],[14,15,15],[14,15,16],[14,15,17],[14,16,8],[14,16,9],[14,16,10],[14,16,11],[14,16,12],[14,16,13],[14,16,14],[14,16,15],[14,16,16]]

def indices11_8 : List (Nat × Nat) := [(212,222),(223,224),(225,226),(227,228),(229,230),(231,232),(233,234),(235,236),(237,238),(240,241),(242,243),(244,245),(239,246),(247,248),(249,250),(251,252),(253,254),(255,256),(257,258),(259,260),(261,262),(263,264),(265,266),(268,269),(267,270),(271,272),(273,274),(275,276),(277,278),(279,280),(281,282),(283,284)]

theorem checked11_8 : stepCheck (tableFrame 11) source11_8 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12
    source11_8 indices11_8 (by decide +kernel)

#print axioms checked11_8

def source11_9 : List (List Nat) := [[14,16,17],[14,16,18],[15,18,14],[15,18,15],[15,18,16],[15,18,17],[15,18,18],[16,7,7],[16,7,8],[16,7,9],[16,7,10],[16,7,11],[16,7,12],[16,7,13],[16,7,14],[16,7,15],[16,7,16],[16,7,17],[16,8,8],[16,8,9],[16,8,10],[16,8,11],[16,8,12],[16,9,0],[16,9,1],[16,9,2],[16,9,3],[16,9,4],[16,9,5],[16,9,6],[16,9,7],[16,9,8]]

def indices11_9 : List (Nat × Nat) := [(285,286),(287,288),(289,290),(291,292),(293,294),(295,296),(297,298),(317,318),(319,320),(321,331),(322,323),(324,325),(326,327),(328,329),(330,331),(332,333),(334,335),(336,337),(338,339),(340,347),(341,342),(343,344),(345,346),(299,300),(301,302),(303,304),(305,306),(307,308),(309,310),(311,312),(313,314),(315,316)]

theorem checked11_9 : stepCheck (tableFrame 11) source11_9 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12
    source11_9 indices11_9 (by decide +kernel)

#print axioms checked11_9

def source11_10 : List (List Nat) := [[16,9,9]]

def indices11_10 : List (Nat × Nat) := [(307,348)]

theorem checked11_10 : stepCheck (tableFrame 11) source11_10 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12
    source11_10 indices11_10 (by decide +kernel)

#print axioms checked11_10

end N228RootPrefix818
