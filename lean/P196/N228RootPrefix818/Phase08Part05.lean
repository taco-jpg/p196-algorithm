import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source8_20 : List (List Nat) := [[11,3,12],[11,3,13],[11,3,14],[11,3,15],[11,3,16],[11,3,17],[11,3,18],[11,4,0],[11,4,1],[11,4,2],[11,4,3],[11,4,4],[11,4,5],[11,4,6],[11,4,7],[11,4,8],[11,4,9],[11,4,10],[11,4,11],[11,4,12],[11,4,13],[11,4,14],[11,4,15],[11,4,16],[11,4,17],[11,4,18],[11,5,1],[11,5,2],[11,5,3],[11,5,4],[11,5,5],[11,5,6]]

def indices8_20 : List (Nat × Nat) := [(211,211),(212,212),(213,213),(214,214),(215,215),(216,216),(217,217),(219,219),(220,220),(221,221),(222,222),(223,223),(224,224),(225,225),(226,226),(227,227),(228,229),(220,220),(221,221),(222,222),(223,223),(224,224),(225,225),(226,226),(227,227),(228,228),(230,230),(231,231),(232,232),(233,233),(234,234),(235,235)]

theorem checked8_20 : stepCheck (tableFrame 8) source8_20 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9
    source8_20 indices8_20 (by decide +kernel)

#print axioms checked8_20

def source8_21 : List (List Nat) := [[11,5,7],[11,5,8],[11,5,9],[11,5,10],[11,5,11],[11,5,12],[11,5,13],[11,5,14],[11,5,15],[11,5,16],[11,5,17],[11,5,18],[11,6,0],[11,6,1],[11,6,2],[11,6,3],[11,6,4],[11,6,5],[11,6,6],[11,6,7],[11,6,8],[11,6,9],[11,6,10],[11,6,11],[11,6,12],[11,6,13],[11,6,14],[11,6,15],[11,6,16],[11,6,17],[11,6,18]]

def indices8_21 : List (Nat × Nat) := [(236,236),(237,237),(238,239),(230,230),(231,231),(232,232),(233,233),(234,234),(235,235),(236,236),(237,237),(238,238),(240,240),(241,241),(242,242),(243,243),(244,244),(245,245),(246,246),(247,247),(248,248),(249,250),(241,241),(242,242),(243,243),(244,244),(245,245),(246,246),(247,247),(248,248),(249,249)]

theorem checked8_21 : stepCheck (tableFrame 8) source8_21 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9
    source8_21 indices8_21 (by decide +kernel)

#print axioms checked8_21

end N228RootPrefix818
