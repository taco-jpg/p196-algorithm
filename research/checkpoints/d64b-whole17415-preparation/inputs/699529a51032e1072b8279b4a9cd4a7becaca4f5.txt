import P196.N228RootPrefix17414.Phase08

namespace N228RootPrefix17414
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def source9_0 : List (List Nat) := [[8,1,0],[8,1,1],[8,1,2],[8,1,3],[8,1,4],[8,1,5],[8,1,6],[8,1,7],[8,1,8],[8,1,9],[8,2,1],[8,2,2],[8,2,3],[8,2,4],[8,2,5],[8,2,6],[8,2,7],[8,2,8],[8,2,9],[8,2,10],[8,2,11],[8,3,2],[8,3,3],[8,3,4]]

private def candidates9_0 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

private def indices9_0 : List (Nat × Nat) :=
  proposalIndices (tableFrame 9) prefixes10 source9_0 candidates9_0

private theorem indexed9_0 :
    N228IndexedPrefixCertificate.check (tableFrame 9) prefixes10
      source9_0 indices9_0 = true := by
  decide +kernel

private theorem piece9_0 :
    stepCheck (tableFrame 9) source9_0 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9)
    prefixes10 source9_0 indices9_0 indexed9_0

private def source9_1 : List (List Nat) := [[8,3,5],[8,3,6],[8,3,7],[8,3,8],[8,3,9],[8,3,10],[8,3,11],[8,4,3],[8,4,4],[8,4,5],[8,4,6],[8,4,7],[8,4,8],[8,4,9],[8,4,10],[8,4,11],[8,4,12],[8,4,13],[8,5,4],[8,5,5],[8,5,6],[8,5,7],[8,5,8],[8,5,9]]

private def candidates9_1 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

private def indices9_1 : List (Nat × Nat) :=
  proposalIndices (tableFrame 9) prefixes10 source9_1 candidates9_1

private theorem indexed9_1 :
    N228IndexedPrefixCertificate.check (tableFrame 9) prefixes10
      source9_1 indices9_1 = true := by
  decide +kernel

private theorem piece9_1 :
    stepCheck (tableFrame 9) source9_1 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9)
    prefixes10 source9_1 indices9_1 indexed9_1

private def source9_2 : List (List Nat) := [[8,5,10],[8,5,11],[8,5,12],[8,5,13],[8,6,5],[8,6,6],[8,6,7],[8,6,8],[8,6,9],[8,6,10],[8,6,11],[8,6,12],[8,6,13],[8,6,14],[8,6,15],[8,7,6],[8,7,7],[8,7,8],[8,7,9],[8,7,10],[8,7,11],[8,7,12],[8,7,13],[8,7,14]]

private def candidates9_2 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

private def indices9_2 : List (Nat × Nat) :=
  proposalIndices (tableFrame 9) prefixes10 source9_2 candidates9_2

private theorem indexed9_2 :
    N228IndexedPrefixCertificate.check (tableFrame 9) prefixes10
      source9_2 indices9_2 = true := by
  decide +kernel

private theorem piece9_2 :
    stepCheck (tableFrame 9) source9_2 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9)
    prefixes10 source9_2 indices9_2 indexed9_2

private def source9_3 : List (List Nat) := [[8,7,15],[8,8,7],[8,8,8],[8,8,9],[8,8,10],[8,8,11],[8,8,12],[8,8,13],[8,8,14],[8,8,15],[8,8,16],[8,8,17],[8,9,8],[8,9,9],[8,9,10],[8,9,11],[8,9,12],[8,9,13],[8,9,14],[8,9,15],[8,9,16],[8,9,17],[8,9,18],[8,10,0]]

private def candidates9_3 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

private def indices9_3 : List (Nat × Nat) :=
  proposalIndices (tableFrame 9) prefixes10 source9_3 candidates9_3

private theorem indexed9_3 :
    N228IndexedPrefixCertificate.check (tableFrame 9) prefixes10
      source9_3 indices9_3 = true := by
  decide +kernel

private theorem piece9_3 :
    stepCheck (tableFrame 9) source9_3 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9)
    prefixes10 source9_3 indices9_3 indexed9_3

private def source9_4 : List (List Nat) := [[8,10,1],[8,10,2],[8,10,3],[8,10,4],[8,10,5],[8,10,6],[8,10,7],[8,10,8],[8,10,9],[13,6,0],[13,6,1],[13,6,2],[13,6,3],[13,6,4],[13,6,5],[13,6,6],[13,6,7],[13,6,8],[13,6,9],[13,6,10],[13,14,10],[13,14,11],[13,14,12],[13,14,13]]

private def candidates9_4 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[0,1],[2,3],[4,5],[6,7],[8,9],[10,11],[12,13],[14,15],[16,17],[18,21],[19,20],[22,23],[24,25],[26,27],[28,29]]

private def indices9_4 : List (Nat × Nat) :=
  proposalIndices (tableFrame 9) prefixes10 source9_4 candidates9_4

private theorem indexed9_4 :
    N228IndexedPrefixCertificate.check (tableFrame 9) prefixes10
      source9_4 indices9_4 = true := by
  decide +kernel

private theorem piece9_4 :
    stepCheck (tableFrame 9) source9_4 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9)
    prefixes10 source9_4 indices9_4 indexed9_4

private def source9_5 : List (List Nat) := [[13,14,14],[13,14,15],[13,14,16],[13,14,17],[13,14,18],[13,15,0],[13,15,1],[13,15,2],[13,15,3],[13,15,4],[13,15,5],[13,15,6],[13,15,7],[13,15,8],[13,15,9],[14,8,1],[14,8,2],[14,8,3],[14,8,4],[14,8,5],[14,8,6],[14,8,7],[14,8,8],[14,8,9]]

private def candidates9_5 : List (List Nat) := [[30,31],[32,33],[34,35],[36,37],[38,39],[40,41],[42,43],[44,45],[46,47],[48,49],[50,51],[52,53],[54,55],[56,57],[48,58],[73,74],[75,76],[77,78],[79,80],[81,82],[83,84],[85,86],[87,88],[89,94]]

private def indices9_5 : List (Nat × Nat) :=
  proposalIndices (tableFrame 9) prefixes10 source9_5 candidates9_5

private theorem indexed9_5 :
    N228IndexedPrefixCertificate.check (tableFrame 9) prefixes10
      source9_5 indices9_5 = true := by
  decide +kernel

private theorem piece9_5 :
    stepCheck (tableFrame 9) source9_5 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9)
    prefixes10 source9_5 indices9_5 indexed9_5

private def source9_6 : List (List Nat) := [[14,8,10],[14,8,11],[14,9,2],[14,9,3],[14,9,4],[14,9,5],[14,9,6],[14,9,7],[14,9,8],[14,9,9],[14,9,10],[14,9,11],[14,10,3],[14,10,4],[14,10,5],[14,10,6],[14,10,7],[14,10,8],[14,10,9],[14,10,10],[14,10,11],[14,10,12],[14,10,13],[14,11,4]]

private def candidates9_6 : List (List Nat) := [[90,91],[92,93],[59,60],[61,62],[63,64],[65,66],[67,68],[69,70],[71,72],[63,95],[96,97],[98,99],[100,101],[102,103],[104,105],[106,107],[108,109],[110,111],[102,112],[113,114],[115,116],[117,118],[119,120],[121,122]]

private def indices9_6 : List (Nat × Nat) :=
  proposalIndices (tableFrame 9) prefixes10 source9_6 candidates9_6

private theorem indexed9_6 :
    N228IndexedPrefixCertificate.check (tableFrame 9) prefixes10
      source9_6 indices9_6 = true := by
  decide +kernel

private theorem piece9_6 :
    stepCheck (tableFrame 9) source9_6 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9)
    prefixes10 source9_6 indices9_6 indexed9_6

private def source9_7 : List (List Nat) := [[14,11,5],[14,11,6],[14,11,7],[14,11,8],[14,11,9],[14,11,10],[14,11,11],[14,11,12],[14,11,13]]

private def candidates9_7 : List (List Nat) := [[123,124],[125,126],[127,128],[129,130],[121,131],[132,133],[134,135],[136,137],[138,139]]

private def indices9_7 : List (Nat × Nat) :=
  proposalIndices (tableFrame 9) prefixes10 source9_7 candidates9_7

private theorem indexed9_7 :
    N228IndexedPrefixCertificate.check (tableFrame 9) prefixes10
      source9_7 indices9_7 = true := by
  decide +kernel

private theorem piece9_7 :
    stepCheck (tableFrame 9) source9_7 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9)
    prefixes10 source9_7 indices9_7 indexed9_7

theorem checked9 : stepCheck (tableFrame 9) prefixes9 prefixes10 = true := by
  change stepCheck (tableFrame 9) (((((((source9_0 ++ source9_1) ++ source9_2) ++ source9_3) ++ source9_4) ++ source9_5) ++ source9_6) ++ source9_7) prefixes10 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro piece9_0 piece9_1) piece9_2) piece9_3) piece9_4) piece9_5) piece9_6) piece9_7)

theorem step9 (Q Z : List Nat) (hE : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z :=
  transfer (tableFrame 9) prefixes9 prefixes10 Q Z
    (by decide) (by decide) (by decide) checked9 hp hE

private def source10_0 : List (List Nat) := [[7,13,0],[7,13,1],[7,13,2],[7,13,3],[7,13,4],[7,13,5],[7,13,6],[7,13,7],[7,13,8],[7,13,9],[7,13,10],[7,13,11],[7,13,12],[7,13,13],[7,13,14],[7,13,15],[7,13,16],[7,13,17],[7,13,18],[7,14,0],[7,14,1],[7,14,9],[8,10,1],[8,10,2]]

private def candidates10_0 : List (List Nat) := [[44],[45],[46],[47],[48],[49],[50],[51],[52],[43,44],[45],[46],[47],[48],[49],[50],[51],[52],[53],[55],[56],[54,55],[59],[60]]

private def indices10_0 : List (Nat × Nat) :=
  proposalIndices (tableFrame 10) prefixes11 source10_0 candidates10_0

private theorem indexed10_0 :
    N228IndexedPrefixCertificate.check (tableFrame 10) prefixes11
      source10_0 indices10_0 = true := by
  decide +kernel

private theorem piece10_0 :
    stepCheck (tableFrame 10) source10_0 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10)
    prefixes11 source10_0 indices10_0 indexed10_0

private def source10_1 : List (List Nat) := [[8,10,3],[8,10,4],[8,10,5],[8,10,6],[8,10,7],[8,10,8],[8,10,9],[8,10,10],[8,10,11],[8,10,12],[8,10,13],[8,10,14],[8,10,15],[8,10,16],[8,10,17],[8,10,18],[8,11,1],[8,11,2],[8,11,3],[8,11,4],[8,11,5],[8,11,6],[8,11,7],[8,11,8]]

private def candidates10_1 : List (List Nat) := [[61],[62],[63],[64],[65],[66],[57,58],[59],[60],[61],[62],[63],[64],[65],[66],[67],[70],[71],[72],[73],[74],[75],[76],[77]]

private def indices10_1 : List (Nat × Nat) :=
  proposalIndices (tableFrame 10) prefixes11 source10_1 candidates10_1

private theorem indexed10_1 :
    N228IndexedPrefixCertificate.check (tableFrame 10) prefixes11
      source10_1 indices10_1 = true := by
  decide +kernel

private theorem piece10_1 :
    stepCheck (tableFrame 10) source10_1 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10)
    prefixes11 source10_1 indices10_1 indexed10_1

private def source10_2 : List (List Nat) := [[8,11,9],[8,11,10],[8,11,11],[8,11,12],[8,11,13],[8,11,14],[8,11,15],[8,11,16],[8,11,17],[8,11,18],[8,12,0],[9,9,5],[9,9,6],[9,9,7],[9,9,8],[9,9,9],[9,9,10],[9,9,11],[9,9,12],[9,9,13],[9,9,14],[9,9,15],[9,9,16],[9,9,17]]

private def candidates10_2 : List (List Nat) := [[68,69],[70],[71],[72],[73],[74],[75],[76],[77],[78],[79],[80],[81],[82],[83],[84,110],[101],[102],[103],[104],[105],[106],[107],[108]]

private def indices10_2 : List (Nat × Nat) :=
  proposalIndices (tableFrame 10) prefixes11 source10_2 candidates10_2

private theorem indexed10_2 :
    N228IndexedPrefixCertificate.check (tableFrame 10) prefixes11
      source10_2 indices10_2 = true := by
  decide +kernel

private theorem piece10_2 :
    stepCheck (tableFrame 10) source10_2 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10)
    prefixes11 source10_2 indices10_2 indexed10_2

private def source10_3 : List (List Nat) := [[9,9,18],[9,17,2],[9,17,3],[9,17,4],[9,17,5],[9,17,6],[9,17,7],[9,17,8],[9,17,9],[9,17,10],[9,17,11],[9,17,12],[9,17,13],[9,17,14],[9,17,15],[9,17,16],[9,17,17],[9,17,18],[9,18,0],[9,18,1],[9,18,2],[9,18,3],[9,18,9],[10,0,0]]

private def candidates10_3 : List (List Nat) := [[109],[88],[89],[90],[91],[92],[93],[94],[85,86],[87],[88],[89],[90],[91],[92],[93],[94],[95],[97],[98],[99],[100],[96,97],[0]]

private def indices10_3 : List (Nat × Nat) :=
  proposalIndices (tableFrame 10) prefixes11 source10_3 candidates10_3

private theorem indexed10_3 :
    N228IndexedPrefixCertificate.check (tableFrame 10) prefixes11
      source10_3 indices10_3 = true := by
  decide +kernel

private theorem piece10_3 :
    stepCheck (tableFrame 10) source10_3 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10)
    prefixes11 source10_3 indices10_3 indexed10_3

private def source10_4 : List (List Nat) := [[10,0,1],[10,0,2],[10,0,3],[10,0,4],[10,1,7],[10,1,8],[10,1,9],[10,1,10],[10,1,11],[10,1,12],[10,1,13],[10,1,14],[10,1,15],[10,1,16],[10,1,17],[10,1,18],[10,2,0],[10,2,1],[10,2,2],[10,2,3],[10,2,4],[10,2,5],[10,2,6],[10,2,7]]

private def candidates10_4 : List (List Nat) := [[1],[2],[3],[4],[11],[12],[13,14],[5],[6],[7],[8],[9],[10],[11],[12],[13],[15],[16],[17],[18],[19],[20],[21],[22]]

private def indices10_4 : List (Nat × Nat) :=
  proposalIndices (tableFrame 10) prefixes11 source10_4 candidates10_4

private theorem indexed10_4 :
    N228IndexedPrefixCertificate.check (tableFrame 10) prefixes11
      source10_4 indices10_4 = true := by
  decide +kernel

private theorem piece10_4 :
    stepCheck (tableFrame 10) source10_4 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10)
    prefixes11 source10_4 indices10_4 indexed10_4

private def source10_5 : List (List Nat) := [[10,2,8],[10,3,9],[10,3,10],[10,3,11],[10,3,12],[10,3,13],[10,3,14],[10,3,15],[10,3,16],[10,3,17],[10,3,18],[10,4,0],[10,4,1],[10,4,2],[10,4,3],[10,4,4],[10,4,5],[10,4,6],[10,4,7],[10,4,8]]

private def candidates10_5 : List (List Nat) := [[23],[32,33],[24],[25],[26],[27],[28],[29],[30],[31],[32],[34],[35],[36],[37],[38],[39],[40],[41],[42]]

private def indices10_5 : List (Nat × Nat) :=
  proposalIndices (tableFrame 10) prefixes11 source10_5 candidates10_5

private theorem indexed10_5 :
    N228IndexedPrefixCertificate.check (tableFrame 10) prefixes11
      source10_5 indices10_5 = true := by
  decide +kernel

private theorem piece10_5 :
    stepCheck (tableFrame 10) source10_5 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10)
    prefixes11 source10_5 indices10_5 indexed10_5

theorem checked10 : stepCheck (tableFrame 10) prefixes10 prefixes11 = true := by
  change stepCheck (tableFrame 10) (((((source10_0 ++ source10_1) ++ source10_2) ++ source10_3) ++ source10_4) ++ source10_5) prefixes11 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro (And.intro (And.intro (And.intro (And.intro piece10_0 piece10_1) piece10_2) piece10_3) piece10_4) piece10_5)

theorem step10 (Q Z : List Nat) (hE : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix prefixes10 Q) : HasPrefix prefixes11 Z :=
  transfer (tableFrame 10) prefixes10 prefixes11 Q Z
    (by decide) (by decide) (by decide) checked10 hp hE

#print axioms checked9
#print axioms checked10
end N228RootPrefix17414
