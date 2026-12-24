import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source9_12 : List (List Nat) := [[14,10,10],[14,10,11],[14,10,12],[14,10,13],[14,11,4],[14,11,5],[14,11,6],[14,11,7],[14,11,8],[14,11,9],[14,11,10],[14,11,11],[14,11,12],[14,11,13],[14,12,5],[14,12,6],[14,12,7],[14,12,8],[14,12,9],[14,12,10],[14,12,11],[14,12,12],[14,12,13],[14,12,14],[14,12,15],[14,13,6],[14,13,7],[14,13,8],[14,13,9],[14,13,10],[14,13,11],[14,13,12]]

def indices9_12 : List (Nat × Nat) := [(444,445),(446,447),(448,449),(450,451),(452,453),(454,455),(456,457),(458,459),(460,461),(452,462),(463,464),(465,466),(467,468),(469,470),(472,473),(474,475),(476,477),(478,479),(471,480),(481,482),(483,484),(485,486),(487,488),(489,490),(491,492),(494,495),(496,497),(498,499),(493,500),(501,502),(503,504),(505,506)]

theorem checked9_12 : stepCheck (tableFrame 9) source9_12 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10
    source9_12 indices9_12 (by decide +kernel)

#print axioms checked9_12

def source9_13 : List (List Nat) := [[14,13,13],[14,13,14],[14,13,15]]

def indices9_13 : List (Nat × Nat) := [(507,508),(509,510),(511,512)]

theorem checked9_13 : stepCheck (tableFrame 9) source9_13 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10
    source9_13 indices9_13 (by decide +kernel)

#print axioms checked9_13

end N228RootPrefix818
