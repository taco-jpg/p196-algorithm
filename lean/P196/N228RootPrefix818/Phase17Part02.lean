import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source17_8 : List (List Nat) := [[7,8,11],[7,8,12],[7,8,13],[7,8,14],[7,9,4],[7,9,5],[7,9,6],[7,9,7],[7,9,8],[7,9,9],[7,9,10],[7,9,11],[7,9,12],[7,9,13],[7,9,14],[7,9,15],[7,10,5],[7,10,6],[7,10,7],[7,10,8],[7,10,9],[7,10,10],[7,10,11],[7,10,12],[7,10,13],[7,10,14],[7,10,15],[7,10,16],[7,11,6],[7,11,7],[7,11,8],[7,11,9]]

def indices17_8 : List (Nat × Nat) := [(504,505),(506,507),(508,509),(510,511),(512,513),(514,515),(516,517),(518,519),(520,521),(522,638),(629,630),(631,632),(633,634),(635,636),(637,638),(639,640),(524,525),(526,527),(528,529),(530,531),(523,532),(533,534),(535,536),(537,538),(539,540),(541,542),(543,544),(545,546),(548,549),(550,551),(552,553),(547,554)]

theorem checked17_8 : stepCheck (tableFrame 17) source17_8 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17) prefixes18
    source17_8 indices17_8 (by decide +kernel)

#print axioms checked17_8

def source17_9 : List (List Nat) := [[7,11,10],[7,11,11],[7,11,12],[7,11,13],[7,11,14],[7,11,15],[7,11,16],[7,11,17],[7,12,8],[7,12,9],[7,12,10],[7,12,11],[7,12,12],[7,12,13],[7,12,14],[7,12,15],[7,12,16],[7,12,17],[7,12,18],[7,13,10],[7,13,11],[7,13,12],[7,13,13],[7,13,14],[7,13,15],[7,13,16],[7,13,17],[7,13,18],[7,14,0],[7,14,1],[7,14,2],[7,14,3]]

def indices17_9 : List (Nat × Nat) := [(555,556),(557,558),(559,560),(561,562),(563,564),(565,566),(567,568),(569,570),(572,573),(571,574),(575,576),(577,578),(579,580),(581,582),(583,584),(585,586),(587,588),(589,590),(591,592),(593,594),(595,596),(597,598),(599,600),(601,602),(603,604),(605,606),(607,608),(609,610),(611,612),(613,614),(615,616),(617,618)]

theorem checked17_9 : stepCheck (tableFrame 17) source17_9 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17) prefixes18
    source17_9 indices17_9 (by decide +kernel)

#print axioms checked17_9

def source17_10 : List (List Nat) := [[7,14,4],[7,14,5],[7,14,6],[7,14,7],[7,14,8],[7,14,9]]

def indices17_10 : List (Nat × Nat) := [(619,620),(621,622),(623,624),(625,626),(627,628),(619,629)]

theorem checked17_10 : stepCheck (tableFrame 17) source17_10 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17) prefixes18
    source17_10 indices17_10 (by decide +kernel)

#print axioms checked17_10

end N228RootPrefix818
