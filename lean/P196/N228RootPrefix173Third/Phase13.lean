import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source13_0 : List (List Nat) := [[2,0,0],[2,0,1],[2,0,2],[2,0,3],[2,0,4],[2,0,5],[2,0,6],[2,0,7],[2,0,8],[2,0,9],[2,0,10],[2,1,5],[2,1,6],[2,1,7],[2,1,8],[2,1,9],[2,1,10],[2,1,11],[2,2,2],[2,2,3],[2,2,4],[2,2,5],[2,2,6],[2,2,7],[2,2,8],[2,2,9],[2,2,10],[2,2,11],[2,2,12],[2,3,11],[2,3,12],[2,3,13]]

def indices13_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,21),(19,20),(22,23),(24,25),(26,27),(28,29),(30,35),(31,32),(33,34),(36,37),(38,39),(40,41),(42,43),(44,45),(46,47),(48,49),(50,57),(51,52),(53,54),(55,56),(58,59),(60,61),(62,63)]

theorem indexed13_0 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_0 indices13_0 = true := by
  decide +kernel

theorem checked13_0 : stepCheck (tableFrame 13) source13_0 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 source13_0
    indices13_0 indexed13_0

def source13_1 : List (List Nat) := [[2,4,4],[2,4,10],[2,4,11],[2,4,12],[2,4,13],[3,5,7],[3,5,8],[3,5,9],[3,5,10],[3,5,11],[3,5,12],[3,5,13],[3,6,4],[3,6,5],[3,8,9],[3,8,10],[3,8,11],[3,8,12],[3,8,13],[3,8,14],[3,9,7],[3,9,8],[3,9,9],[3,9,10],[3,9,11],[3,9,12],[3,9,13],[3,9,14],[3,9,15],[3,9,16],[3,9,17],[3,10,8]]

def indices13_1 : List (Nat × Nat) := [(64,65),(66,67),(68,69),(70,71),(72,73),(74,75),(76,77),(78,87),(79,80),(81,82),(83,84),(85,86),(88,89),(90,91),(92,102),(93,94),(95,96),(97,98),(99,100),(101,102),(103,104),(105,106),(107,137),(128,129),(130,131),(132,133),(134,135),(136,137),(138,139),(140,141),(142,143),(109,110)]

theorem indexed13_1 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_1 indices13_1 = true := by
  decide +kernel

theorem checked13_1 : stepCheck (tableFrame 13) source13_1 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 source13_1
    indices13_1 indexed13_1

def source13_2 : List (List Nat) := [[3,10,9],[3,10,10],[3,10,11],[3,10,12],[3,10,13],[3,10,14],[3,10,15],[3,10,16],[3,10,17],[5,7,3],[5,7,4],[5,7,5],[5,7,6],[5,7,7],[5,7,8],[5,7,9],[5,7,10],[5,7,11],[5,7,12],[5,7,13],[5,8,4],[5,8,5],[5,9,9],[5,9,10],[5,9,11],[5,9,12],[5,9,13],[5,9,14],[5,9,15],[5,10,6],[5,10,7],[5,10,8]]

def indices13_2 : List (Nat × Nat) := [(108,111),(112,113),(114,115),(116,117),(118,119),(120,121),(122,123),(124,125),(126,127),(144,145),(146,147),(148,149),(150,151),(152,153),(154,155),(156,165),(157,158),(159,160),(161,162),(163,164),(166,167),(168,169),(170,200),(191,192),(193,194),(195,196),(197,198),(199,200),(201,202),(172,173),(174,175),(176,177)]

theorem indexed13_2 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_2 indices13_2 = true := by
  decide +kernel

theorem checked13_2 : stepCheck (tableFrame 13) source13_2 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 source13_2
    indices13_2 indexed13_2

def source13_3 : List (List Nat) := [[5,10,9],[5,10,10],[5,12,16],[5,12,17],[5,12,18],[5,13,0],[5,13,9],[6,4,1],[6,4,2],[6,4,3],[6,4,4],[6,4,5],[6,4,6],[6,4,7],[6,4,8],[6,5,1],[6,5,2],[6,5,3],[6,5,4],[6,5,5],[6,5,6],[6,5,7],[6,5,8],[6,5,9],[6,5,10],[6,5,11],[6,6,2],[6,6,3],[6,6,4],[6,6,5],[6,6,6],[6,6,7]]

def indices13_3 : List (Nat × Nat) := [(171,178),(179,180),(181,182),(183,184),(185,186),(187,188),(189,190),(203,204),(205,206),(207,208),(209,210),(211,212),(213,214),(215,216),(217,218),(219,220),(221,222),(223,224),(225,226),(227,228),(229,230),(231,232),(233,234),(235,240),(236,237),(238,239),(241,242),(243,244),(245,246),(247,248),(249,250),(251,252)]

theorem indexed13_3 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_3 indices13_3 = true := by
  decide +kernel

theorem checked13_3 : stepCheck (tableFrame 13) source13_3 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 source13_3
    indices13_3 indexed13_3

def source13_4 : List (List Nat) := [[6,6,8],[6,6,9],[6,6,10],[6,7,5],[6,7,6],[6,7,7],[6,7,8],[6,8,5],[6,8,6],[6,8,7],[6,8,13],[6,8,14],[6,9,11],[6,9,12],[6,9,13],[6,9,14],[6,9,15],[6,10,6],[6,10,7],[6,10,8],[6,10,9],[6,10,10],[6,10,11],[6,10,12],[6,10,13],[6,10,14],[6,10,15],[6,10,16],[6,11,13],[6,11,14],[6,11,15],[6,11,16]]

def indices13_4 : List (Nat × Nat) := [(253,254),(255,258),(256,257),(259,260),(261,262),(263,264),(265,266),(267,268),(269,270),(271,272),(273,274),(275,276),(335,336),(337,338),(339,340),(341,342),(343,344),(278,279),(280,281),(282,283),(277,284),(285,286),(287,288),(289,290),(291,292),(293,294),(295,296),(297,298),(299,300),(301,302),(303,304),(305,306)]

theorem indexed13_4 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_4 indices13_4 = true := by
  decide +kernel

theorem checked13_4 : stepCheck (tableFrame 13) source13_4 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 source13_4
    indices13_4 indexed13_4

def source13_5 : List (List Nat) := [[6,11,17],[6,12,8],[6,12,9],[6,12,10],[6,12,11],[6,12,12],[6,12,13],[6,12,14],[6,12,15],[6,12,16],[6,12,17],[6,12,18],[6,13,18],[6,14,9]]

def indices13_5 : List (Nat × Nat) := [(307,308),(310,311),(309,312),(313,314),(315,316),(317,318),(319,320),(321,322),(323,324),(325,326),(327,328),(329,330),(331,332),(333,334)]

theorem indexed13_5 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_5 indices13_5 = true := by
  decide +kernel

theorem checked13_5 : stepCheck (tableFrame 13) source13_5 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 source13_5
    indices13_5 indexed13_5

theorem check13 : stepCheck (tableFrame 13) prefixes13 prefixes14 = true := by
  have hs : prefixes13 = source13_0 ++ source13_1 ++ source13_2 ++ source13_3 ++ source13_4 ++ source13_5 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (checked13_0) checked13_1) checked13_2) checked13_3) checked13_4) checked13_5

theorem step13 (Q Z : List Nat) (hE : Accept (tableFrame 13) Q Z)
    (hp : HasPrefix prefixes13 Q) : HasPrefix prefixes14 Z :=
  transfer (tableFrame 13) prefixes13 prefixes14 Q Z (by decide)
    (by decide) (by decide) check13 hp hE

#print axioms step13
end N228RootPrefix173Third
