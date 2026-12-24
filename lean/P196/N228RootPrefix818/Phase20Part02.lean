import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source20_8 : List (List Nat) := [[2,4,10],[2,5,9],[2,5,11],[2,5,12],[2,5,13],[2,5,14],[2,5,15],[2,5,16],[2,5,17],[2,5,18],[2,6,0],[2,6,1],[2,6,2],[2,6,3],[2,6,4],[2,6,5],[2,6,6],[2,6,7],[2,6,8],[2,6,9],[2,6,10],[2,6,11],[2,6,12],[2,7,9],[2,7,15],[2,7,16],[2,7,17],[2,7,18],[2,8,0],[2,8,1],[2,8,2],[2,8,3]]

def indices20_8 : List (Nat × Nat) := [(188,188),(208,209),(201,201),(202,202),(203,203),(204,204),(205,205),(206,206),(207,207),(208,208),(211,211),(212,212),(213,213),(214,214),(215,215),(216,216),(217,217),(218,218),(219,219),(220,221),(212,212),(213,213),(214,214),(226,227),(223,223),(224,224),(225,225),(226,226),(228,228),(229,229),(230,230),(231,231)]

theorem checked20_8 : stepCheck (tableFrame 20) source20_8 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21
    source20_8 indices20_8 (by decide +kernel)

#print axioms checked20_8

def source20_9 : List (List Nat) := [[2,8,4],[2,8,5],[2,8,6],[2,8,7],[2,8,8],[2,8,9],[2,8,10],[2,8,11],[2,8,12],[2,8,13],[2,8,14],[2,9,9],[2,9,15],[2,9,16],[2,9,17],[2,9,18],[2,10,0],[2,10,1],[2,10,2],[2,10,3],[2,10,4],[2,10,5],[2,10,6],[2,10,7],[2,10,8],[2,10,9],[2,10,10],[2,10,11],[2,10,12],[2,10,13],[2,10,14],[2,10,15]]

def indices20_9 : List (Nat × Nat) := [(232,232),(233,233),(234,234),(235,235),(236,236),(237,238),(229,229),(230,230),(231,231),(232,232),(233,233),(239,244),(240,240),(241,241),(242,242),(243,243),(153,153),(154,154),(155,155),(156,156),(157,157),(158,158),(159,159),(160,160),(161,161),(152,153),(154,154),(155,155),(156,156),(157,157),(158,158),(159,159)]

theorem checked20_9 : stepCheck (tableFrame 20) source20_9 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21
    source20_9 indices20_9 (by decide +kernel)

#print axioms checked20_9

def source20_10 : List (List Nat) := [[2,10,16],[2,11,9],[2,12,0],[2,12,1],[2,12,2],[2,12,3],[2,12,4],[2,12,5],[2,12,6],[2,12,7],[2,12,8],[2,12,9],[2,12,10],[2,12,11],[2,12,12],[2,12,13],[2,12,14],[2,12,15],[2,12,16],[2,12,17],[2,12,18],[2,13,9],[2,14,0],[2,14,1],[2,14,2],[2,14,3],[2,14,4],[2,14,5],[2,14,6],[2,14,7],[2,14,8],[2,14,9]]

def indices20_10 : List (Nat × Nat) := [(160,160),(164,165),(175,175),(176,176),(177,177),(178,178),(179,179),(180,180),(181,181),(182,182),(183,183),(174,175),(176,176),(177,177),(178,178),(179,179),(180,180),(181,181),(182,182),(183,183),(184,184),(186,187),(199,199),(200,200),(201,201),(202,202),(203,203),(204,204),(205,205),(206,206),(207,207),(198,199)]

theorem checked20_10 : stepCheck (tableFrame 20) source20_10 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21
    source20_10 indices20_10 (by decide +kernel)

#print axioms checked20_10

def source20_11 : List (List Nat) := [[2,14,10],[2,14,11],[2,14,12],[2,14,13],[2,14,14],[2,14,15],[2,14,16],[2,14,17],[2,14,18],[2,15,9],[2,16,0]]

def indices20_11 : List (Nat × Nat) := [(200,200),(201,201),(202,202),(203,203),(204,204),(205,205),(206,206),(207,207),(208,208),(210,211),(222,222)]

theorem checked20_11 : stepCheck (tableFrame 20) source20_11 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21
    source20_11 indices20_11 (by decide +kernel)

#print axioms checked20_11

end N228RootPrefix818
