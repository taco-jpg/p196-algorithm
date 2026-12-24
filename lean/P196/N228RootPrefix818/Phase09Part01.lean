import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source9_4 : List (List Nat) := [[9,1,3],[9,1,4],[9,1,5],[9,1,6],[9,1,7],[9,1,8],[9,1,9],[9,7,5],[9,7,6],[9,7,7],[9,7,8],[9,7,9],[9,7,10],[9,7,11],[9,7,12],[9,7,13],[9,7,14],[9,7,15],[9,8,6],[9,8,7],[9,8,8],[9,8,9],[9,8,10],[9,8,11],[9,8,12],[9,8,13],[9,8,14],[9,8,15],[9,9,7],[9,9,8],[9,9,9],[9,9,10]]

def indices9_4 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2)]

theorem checked9_4 : stepCheck (tableFrame 9) source9_4 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10
    source9_4 indices9_4 (by decide +kernel)

#print axioms checked9_4

def source9_5 : List (List Nat) := [[9,9,11],[9,9,12],[9,9,13],[9,9,14],[9,9,15],[9,9,16],[9,9,17],[9,10,8],[9,10,9],[9,10,10],[9,10,11],[9,10,12],[9,10,13],[9,10,14],[9,10,15],[9,10,16],[9,10,17],[10,2,0],[10,2,1],[10,2,2],[10,2,3],[10,2,4],[10,2,5],[10,2,6],[10,2,7],[10,2,8],[10,2,9],[10,2,10],[10,3,2],[10,3,3],[10,3,4],[10,3,5]]

def indices9_5 : List (Nat × Nat) := [(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(15,16),(18,19),(17,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,40),(41,42),(43,44),(45,46),(47,48),(49,50),(51,52),(53,54),(55,58),(56,57),(59,60),(61,62),(63,64),(65,66)]

theorem checked9_5 : stepCheck (tableFrame 9) source9_5 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10
    source9_5 indices9_5 (by decide +kernel)

#print axioms checked9_5

def source9_6 : List (List Nat) := [[10,3,6],[10,3,7],[10,3,8],[10,3,9],[10,3,10],[10,3,11],[10,4,2],[10,4,3],[10,4,4],[10,4,5],[10,4,6],[10,4,7],[10,4,8],[10,4,9],[10,4,10],[10,4,11],[10,4,12],[10,5,4],[10,5,5],[10,5,6],[10,5,7],[10,5,8],[10,5,9],[10,5,10],[10,5,11],[10,5,12],[10,5,13],[10,6,4],[10,6,5],[10,6,6],[10,6,7],[10,6,8]]

def indices9_6 : List (Nat × Nat) := [(67,68),(69,70),(71,72),(73,78),(74,75),(76,77),(79,80),(81,82),(83,84),(85,86),(87,88),(89,90),(91,92),(93,100),(94,95),(96,97),(98,99),(101,102),(103,104),(105,106),(107,108),(109,110),(111,120),(112,113),(114,115),(116,117),(118,119),(121,122),(123,124),(125,126),(127,128),(129,130)]

theorem checked9_6 : stepCheck (tableFrame 9) source9_6 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10
    source9_6 indices9_6 (by decide +kernel)

#print axioms checked9_6

def source9_7 : List (List Nat) := [[10,6,9],[10,6,10],[10,6,11],[10,6,12],[10,6,13],[10,6,14],[10,7,6],[10,7,7],[10,7,8],[10,7,9],[10,7,10],[10,7,11],[10,7,12],[10,7,13],[10,7,14],[10,7,15],[10,8,6],[10,8,7],[10,8,8],[10,8,9],[10,8,10],[10,8,11],[10,8,12],[10,8,13],[10,8,14],[10,8,15],[10,8,16],[13,6,0],[13,6,1],[13,6,2],[13,6,3],[13,6,4]]

def indices9_7 : List (Nat × Nat) := [(131,141),(132,133),(134,135),(136,137),(138,139),(140,141),(142,143),(144,145),(146,147),(148,158),(149,150),(151,152),(153,154),(155,156),(157,158),(159,160),(161,162),(163,164),(165,166),(167,177),(168,169),(170,171),(172,173),(174,175),(176,177),(178,179),(180,181),(192,193),(194,195),(196,197),(198,199),(200,201)]

theorem checked9_7 : stepCheck (tableFrame 9) source9_7 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10
    source9_7 indices9_7 (by decide +kernel)

#print axioms checked9_7

end N228RootPrefix818
