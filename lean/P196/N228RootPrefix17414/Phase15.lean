import P196.N228RootPrefix17414.Phase13

namespace N228RootPrefix17414
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def source15_0 : List (List Nat) := [[9,6,12],[9,6,13],[9,6,14],[9,7,5],[9,7,6],[9,7,7],[9,7,8],[9,7,9],[9,7,10],[9,7,11],[9,7,12],[9,7,13],[9,7,14],[9,7,15],[10,2,9],[10,3,0],[10,9,15],[10,10,8],[10,10,9],[10,10,10],[10,10,11],[10,10,12],[10,10,13],[10,10,14]]

private def candidates15_0 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

private def indices15_0 : List (Nat × Nat) :=
  proposalIndices (tableFrame 15) prefixes16 source15_0 candidates15_0

private theorem indexed15_0 :
    N228IndexedPrefixCertificate.check (tableFrame 15) prefixes16
      source15_0 indices15_0 = true := by
  decide +kernel

private theorem piece15_0 :
    stepCheck (tableFrame 15) source15_0 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15)
    prefixes16 source15_0 indices15_0 indexed15_0

private def source15_1 : List (List Nat) := [[10,10,15],[10,10,16],[10,10,17],[10,11,8],[10,11,9],[10,11,10],[10,11,11],[10,11,12],[10,11,13],[10,11,14],[10,11,15],[10,11,16],[10,11,17],[10,11,18],[11,5,2],[11,5,3],[11,5,4],[11,5,5],[11,5,6],[11,5,7],[11,5,8],[11,5,9],[11,5,10],[11,5,11]]

private def candidates15_1 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

private def indices15_1 : List (Nat × Nat) :=
  proposalIndices (tableFrame 15) prefixes16 source15_1 candidates15_1

private theorem indexed15_1 :
    N228IndexedPrefixCertificate.check (tableFrame 15) prefixes16
      source15_1 indices15_1 = true := by
  decide +kernel

private theorem piece15_1 :
    stepCheck (tableFrame 15) source15_1 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15)
    prefixes16 source15_1 indices15_1 indexed15_1

private def source15_2 : List (List Nat) := [[11,6,6],[11,6,7],[11,6,8],[11,6,9],[11,6,10],[11,6,11],[11,6,12],[11,7,3],[11,7,4],[11,7,5],[11,7,6],[11,7,7],[11,7,8],[11,7,9],[11,7,10],[11,7,11],[11,7,12],[11,7,13],[11,9,7],[11,9,8],[11,9,9],[11,9,10],[11,9,11],[11,9,12]]

private def candidates15_2 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0],[1,2],[3,4],[5,6]]

private def indices15_2 : List (Nat × Nat) :=
  proposalIndices (tableFrame 15) prefixes16 source15_2 candidates15_2

private theorem indexed15_2 :
    N228IndexedPrefixCertificate.check (tableFrame 15) prefixes16
      source15_2 indices15_2 = true := by
  decide +kernel

private theorem piece15_2 :
    stepCheck (tableFrame 15) source15_2 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15)
    prefixes16 source15_2 indices15_2 indexed15_2

private def source15_3 : List (List Nat) := [[11,10,14],[11,10,15],[11,10,16],[11,11,7],[11,11,8],[11,11,9],[11,11,10],[11,11,11],[11,11,12],[11,11,13],[11,11,14],[11,11,15],[11,11,16],[11,11,17],[12,6,1],[12,6,2],[13,8,2],[13,8,3],[13,8,4],[13,8,5],[13,8,6],[13,8,7],[13,10,5],[13,10,6]]

private def candidates15_3 : List (List Nat) := [[7,8],[9,10],[11,12],[14,15],[16,17],[13,18],[19,20],[21,22],[23,24],[25,26],[27,28],[29,30],[31,32],[33,34],[],[],[],[],[],[],[],[],[],[]]

private def indices15_3 : List (Nat × Nat) :=
  proposalIndices (tableFrame 15) prefixes16 source15_3 candidates15_3

private theorem indexed15_3 :
    N228IndexedPrefixCertificate.check (tableFrame 15) prefixes16
      source15_3 indices15_3 = true := by
  decide +kernel

private theorem piece15_3 :
    stepCheck (tableFrame 15) source15_3 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15)
    prefixes16 source15_3 indices15_3 indexed15_3

private def source15_4 : List (List Nat) := [[13,10,7],[13,10,8],[13,10,9],[13,10,10],[13,10,11],[13,10,12],[13,10,13],[13,10,14],[13,11,5],[13,11,6],[13,11,7],[13,11,8],[13,11,14],[13,11,15],[13,12,7],[13,12,8],[13,12,9],[13,12,10],[13,12,11],[13,12,12],[13,12,13],[13,12,14],[13,12,15],[13,12,16]]

private def candidates15_4 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

private def indices15_4 : List (Nat × Nat) :=
  proposalIndices (tableFrame 15) prefixes16 source15_4 candidates15_4

private theorem indexed15_4 :
    N228IndexedPrefixCertificate.check (tableFrame 15) prefixes16
      source15_4 indices15_4 = true := by
  decide +kernel

private theorem piece15_4 :
    stepCheck (tableFrame 15) source15_4 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15)
    prefixes16 source15_4 indices15_4 indexed15_4

private def source15_5 : List (List Nat) := [[13,15,9],[13,15,10],[13,15,11],[13,15,12]]

private def candidates15_5 : List (List Nat) := [[],[],[],[]]

private def indices15_5 : List (Nat × Nat) :=
  proposalIndices (tableFrame 15) prefixes16 source15_5 candidates15_5

private theorem indexed15_5 :
    N228IndexedPrefixCertificate.check (tableFrame 15) prefixes16
      source15_5 indices15_5 = true := by
  decide +kernel

private theorem piece15_5 :
    stepCheck (tableFrame 15) source15_5 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15)
    prefixes16 source15_5 indices15_5 indexed15_5

theorem checked15 : stepCheck (tableFrame 15) prefixes15 prefixes16 = true := by
  change stepCheck (tableFrame 15) (((((source15_0 ++ source15_1) ++ source15_2) ++ source15_3) ++ source15_4) ++ source15_5) prefixes16 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro (And.intro (And.intro (And.intro (And.intro piece15_0 piece15_1) piece15_2) piece15_3) piece15_4) piece15_5)

theorem step15 (Q Z : List Nat) (hE : Accept (tableFrame 15) Q Z)
    (hp : HasPrefix prefixes15 Q) : HasPrefix prefixes16 Z :=
  transfer (tableFrame 15) prefixes15 prefixes16 Q Z
    (by decide) (by decide) (by decide) checked15 hp hE

private def source16_0 : List (List Nat) := [[0,0],[0,1],[0,2],[0,3],[0,4],[0,5],[0,6],[2,9],[2,10],[2,11],[2,12],[2,13],[2,14],[3,9],[3,15],[3,16],[3,17],[3,18],[4,0],[4,1],[4,2],[4,3],[4,4],[4,5]]

private def candidates16_0 : List (List Nat) := [[0],[1],[2],[3],[4],[5],[6],[12,13],[7],[8],[9],[10],[11],[17,18],[14],[15],[16],[17],[19],[20],[21],[22],[23],[24]]

private def indices16_0 : List (Nat × Nat) :=
  proposalIndices (tableFrame 16) prefixes17 source16_0 candidates16_0

private theorem indexed16_0 :
    N228IndexedPrefixCertificate.check (tableFrame 16) prefixes17
      source16_0 indices16_0 = true := by
  decide +kernel

private theorem piece16_0 :
    stepCheck (tableFrame 16) source16_0 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16)
    prefixes17 source16_0 indices16_0 indexed16_0

private def source16_1 : List (List Nat) := [[4,6],[4,7],[4,8],[4,9],[4,10],[4,11],[4,12],[4,13],[4,14],[4,15],[4,16]]

private def candidates16_1 : List (List Nat) := [[25],[26],[27],[28,29],[20],[21],[22],[23],[24],[25],[26]]

private def indices16_1 : List (Nat × Nat) :=
  proposalIndices (tableFrame 16) prefixes17 source16_1 candidates16_1

private theorem indexed16_1 :
    N228IndexedPrefixCertificate.check (tableFrame 16) prefixes17
      source16_1 indices16_1 = true := by
  decide +kernel

private theorem piece16_1 :
    stepCheck (tableFrame 16) source16_1 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16)
    prefixes17 source16_1 indices16_1 indexed16_1

theorem checked16 : stepCheck (tableFrame 16) prefixes16 prefixes17 = true := by
  change stepCheck (tableFrame 16) (source16_0 ++ source16_1) prefixes17 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro piece16_0 piece16_1)

theorem step16 (Q Z : List Nat) (hE : Accept (tableFrame 16) Q Z)
    (hp : HasPrefix prefixes16 Q) : HasPrefix prefixes17 Z :=
  transfer (tableFrame 16) prefixes16 prefixes17 Q Z
    (by decide) (by decide) (by decide) checked16 hp hE

private def source17_0 : List (List Nat) := [[3,0],[3,1],[3,2],[3,3],[3,4],[3,5],[3,6],[5,3],[5,4],[5,5],[5,6],[5,7],[5,11],[5,12],[6,9],[6,10],[6,11],[6,12],[6,13],[7,4],[7,5],[7,6],[7,7],[7,8]]

private def candidates17_0 : List (List Nat) := [[0,1],[2,3],[4,5],[6,7],[8,9],[10,11],[12,13],[14,15],[16,17],[18,19],[20,21],[22,23],[24,25],[26,27],[28,37],[29,30],[31,32],[33,34],[35,36],[38,39],[40,41],[42,43],[44,45],[46,47]]

private def indices17_0 : List (Nat × Nat) :=
  proposalIndices (tableFrame 17) prefixes18 source17_0 candidates17_0

private theorem indexed17_0 :
    N228IndexedPrefixCertificate.check (tableFrame 17) prefixes18
      source17_0 indices17_0 = true := by
  decide +kernel

private theorem piece17_0 :
    stepCheck (tableFrame 17) source17_0 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17)
    prefixes18 source17_0 indices17_0 indexed17_0

private def source17_1 : List (List Nat) := [[7,9],[7,10],[7,11],[7,12],[7,13],[7,14]]

private def candidates17_1 : List (List Nat) := [[48,58],[49,50],[51,52],[53,54],[55,56],[57,58]]

private def indices17_1 : List (Nat × Nat) :=
  proposalIndices (tableFrame 17) prefixes18 source17_1 candidates17_1

private theorem indexed17_1 :
    N228IndexedPrefixCertificate.check (tableFrame 17) prefixes18
      source17_1 indices17_1 = true := by
  decide +kernel

private theorem piece17_1 :
    stepCheck (tableFrame 17) source17_1 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17)
    prefixes18 source17_1 indices17_1 indexed17_1

theorem checked17 : stepCheck (tableFrame 17) prefixes17 prefixes18 = true := by
  change stepCheck (tableFrame 17) (source17_0 ++ source17_1) prefixes18 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro piece17_0 piece17_1)

theorem step17 (Q Z : List Nat) (hE : Accept (tableFrame 17) Q Z)
    (hp : HasPrefix prefixes17 Q) : HasPrefix prefixes18 Z :=
  transfer (tableFrame 17) prefixes17 prefixes18 Q Z
    (by decide) (by decide) (by decide) checked17 hp hE

#print axioms checked15
#print axioms checked16
#print axioms checked17
end N228RootPrefix17414
