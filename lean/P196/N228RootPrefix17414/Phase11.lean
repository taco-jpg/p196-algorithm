import P196.N228RootPrefix17414.Phase09

namespace N228RootPrefix17414
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def source11_0 : List (List Nat) := [[7,1,0],[7,1,1],[7,1,2],[7,1,3],[7,1,4],[7,2,2],[7,2,3],[7,2,4],[7,2,5],[7,2,6],[7,2,7],[7,2,8],[7,2,9],[7,2,10],[7,2,11],[7,3,2],[7,3,3],[7,3,4],[7,3,5],[7,3,6],[7,3,7],[7,3,8],[7,3,9],[7,3,10]]

private def candidates11_0 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

private def indices11_0 : List (Nat × Nat) :=
  proposalIndices (tableFrame 11) prefixes12 source11_0 candidates11_0

private theorem indexed11_0 :
    N228IndexedPrefixCertificate.check (tableFrame 11) prefixes12
      source11_0 indices11_0 = true := by
  decide +kernel

private theorem piece11_0 :
    stepCheck (tableFrame 11) source11_0 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11)
    prefixes12 source11_0 indices11_0 indexed11_0

private def source11_1 : List (List Nat) := [[7,4,4],[7,4,5],[7,4,6],[7,4,7],[7,4,8],[7,4,9],[7,4,10],[7,4,11],[7,4,12],[7,4,13],[7,5,4],[7,5,5],[7,5,6],[7,5,7],[7,5,8],[7,5,9],[7,5,10],[7,5,11],[7,5,12],[13,11,3],[13,11,4],[13,11,5],[13,11,6],[13,11,7]]

private def candidates11_1 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0,1],[2,3],[4,5],[6,7],[8,9]]

private def indices11_1 : List (Nat × Nat) :=
  proposalIndices (tableFrame 11) prefixes12 source11_1 candidates11_1

private theorem indexed11_1 :
    N228IndexedPrefixCertificate.check (tableFrame 11) prefixes12
      source11_1 indices11_1 = true := by
  decide +kernel

private theorem piece11_1 :
    stepCheck (tableFrame 11) source11_1 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11)
    prefixes12 source11_1 indices11_1 indexed11_1

private def source11_2 : List (List Nat) := [[13,11,8],[13,11,9],[13,11,10],[13,11,11],[13,11,12],[13,11,13],[13,12,4],[13,12,5],[13,12,6],[14,9,0],[14,9,1],[14,9,2],[14,9,3],[14,9,4],[14,9,5],[14,9,6],[14,9,7],[14,9,8],[14,9,9],[14,9,10],[14,10,1],[14,10,2],[14,10,3],[14,10,4]]

private def candidates11_2 : List (List Nat) := [[10,11],[2,12],[13,14],[15,16],[17,18],[19,20],[21,22],[23,24],[25,26],[27,28],[29,30],[31,32],[33,34],[35,36],[37,38],[39,40],[41,42],[43,44],[35,45],[46,47],[48,49],[50,51],[52,53],[54,55]]

private def indices11_2 : List (Nat × Nat) :=
  proposalIndices (tableFrame 11) prefixes12 source11_2 candidates11_2

private theorem indexed11_2 :
    N228IndexedPrefixCertificate.check (tableFrame 11) prefixes12
      source11_2 indices11_2 = true := by
  decide +kernel

private theorem piece11_2 :
    stepCheck (tableFrame 11) source11_2 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11)
    prefixes12 source11_2 indices11_2 indexed11_2

private def source11_3 : List (List Nat) := [[14,10,5],[14,10,6],[14,10,7],[14,10,8],[14,10,9],[14,10,10],[14,10,11],[14,11,3],[15,18,14],[15,18,15],[15,18,16],[15,18,17],[15,18,18],[16,7,7],[16,7,8],[16,7,9],[16,7,10],[16,7,11],[16,7,12],[16,7,13],[16,7,14],[16,7,15],[16,7,16],[16,7,17]]

private def candidates11_3 : List (List Nat) := [[56,57],[58,59],[60,61],[62,63],[54,64],[65,66],[67,68],[69,70],[71,72],[73,74],[75,76],[77,78],[79,80],[99,100],[101,102],[103,113],[104,105],[106,107],[108,109],[110,111],[112,113],[114,115],[116,117],[118,119]]

private def indices11_3 : List (Nat × Nat) :=
  proposalIndices (tableFrame 11) prefixes12 source11_3 candidates11_3

private theorem indexed11_3 :
    N228IndexedPrefixCertificate.check (tableFrame 11) prefixes12
      source11_3 indices11_3 = true := by
  decide +kernel

private theorem piece11_3 :
    stepCheck (tableFrame 11) source11_3 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11)
    prefixes12 source11_3 indices11_3 indexed11_3

private def source11_4 : List (List Nat) := [[16,8,8],[16,8,9],[16,8,10],[16,8,11],[16,8,12],[16,9,0],[16,9,1],[16,9,2],[16,9,3],[16,9,4],[16,9,5],[16,9,6],[16,9,7],[16,9,8],[16,9,9]]

private def candidates11_4 : List (List Nat) := [[120,121],[122,129],[123,124],[125,126],[127,128],[81,82],[83,84],[85,86],[87,88],[89,90],[91,92],[93,94],[95,96],[97,98],[89,130]]

private def indices11_4 : List (Nat × Nat) :=
  proposalIndices (tableFrame 11) prefixes12 source11_4 candidates11_4

private theorem indexed11_4 :
    N228IndexedPrefixCertificate.check (tableFrame 11) prefixes12
      source11_4 indices11_4 = true := by
  decide +kernel

private theorem piece11_4 :
    stepCheck (tableFrame 11) source11_4 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11)
    prefixes12 source11_4 indices11_4 indexed11_4

theorem checked11 : stepCheck (tableFrame 11) prefixes11 prefixes12 = true := by
  change stepCheck (tableFrame 11) ((((source11_0 ++ source11_1) ++ source11_2) ++ source11_3) ++ source11_4) prefixes12 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro (And.intro (And.intro (And.intro piece11_0 piece11_1) piece11_2) piece11_3) piece11_4)

theorem step11 (Q Z : List Nat) (hE : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix prefixes11 Q) : HasPrefix prefixes12 Z :=
  transfer (tableFrame 11) prefixes11 prefixes12 Q Z
    (by decide) (by decide) (by decide) checked11 hp hE

private def source12_0 : List (List Nat) := [[8,3,7],[8,3,8],[8,3,9],[8,3,10],[8,3,11],[8,3,12],[8,3,13],[8,3,14],[8,3,15],[8,3,16],[8,3,17],[8,3,18],[8,4,0],[8,4,1],[8,4,2],[8,4,3],[8,4,4],[8,4,5],[8,4,6],[8,4,7],[8,4,8],[8,5,9],[8,5,10],[8,5,11]]

private def candidates12_0 : List (List Nat) := [[82],[83],[84,85],[76],[77],[78],[79],[80],[81],[82],[83],[84],[86],[87],[88],[89],[90],[91],[92],[93],[94],[100,101],[95],[96]]

private def indices12_0 : List (Nat × Nat) :=
  proposalIndices (tableFrame 12) prefixes13 source12_0 candidates12_0

private theorem indexed12_0 :
    N228IndexedPrefixCertificate.check (tableFrame 12) prefixes13
      source12_0 indices12_0 = true := by
  decide +kernel

private theorem piece12_0 :
    stepCheck (tableFrame 12) source12_0 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12)
    prefixes13 source12_0 indices12_0 indexed12_0

private def source12_1 : List (List Nat) := [[8,5,12],[8,5,13],[8,5,14],[9,9,1],[9,9,2],[9,9,3],[9,9,4],[9,9,5],[9,9,6],[9,9,7],[9,9,8],[9,9,9],[9,9,10],[9,9,11],[9,9,12],[9,9,13],[9,9,14],[9,9,15],[9,9,16],[9,9,17],[9,9,18],[10,0,0],[10,0,1],[10,0,2]]

private def candidates12_1 : List (List Nat) := [[97],[98],[99],[102],[103],[104],[105],[106],[107],[108],[109],[110,120],[111],[112],[113],[114],[115],[116],[117],[118],[119],[0],[1],[2]]

private def indices12_1 : List (Nat × Nat) :=
  proposalIndices (tableFrame 12) prefixes13 source12_1 candidates12_1

private theorem indexed12_1 :
    N228IndexedPrefixCertificate.check (tableFrame 12) prefixes13
      source12_1 indices12_1 = true := by
  decide +kernel

private theorem piece12_1 :
    stepCheck (tableFrame 12) source12_1 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12)
    prefixes13 source12_1 indices12_1 indexed12_1

private def source12_2 : List (List Nat) := [[10,1,3],[10,1,4],[10,1,5],[10,1,6],[10,1,7],[10,1,8],[10,1,9],[10,1,10],[10,1,11],[10,1,12],[10,1,13],[10,1,14],[10,1,15],[10,1,16],[10,1,17],[10,1,18],[10,2,0],[10,2,1],[10,2,2],[10,2,3],[10,2,4],[10,3,7],[10,3,8],[12,18,9]]

private def candidates12_2 : List (List Nat) := [[5],[6],[7],[8],[9],[10],[11,12],[3],[4],[5],[6],[7],[8],[9],[10],[11],[13],[14],[15],[16],[17],[18],[19],[20,21]]

private def indices12_2 : List (Nat × Nat) :=
  proposalIndices (tableFrame 12) prefixes13 source12_2 candidates12_2

private theorem indexed12_2 :
    N228IndexedPrefixCertificate.check (tableFrame 12) prefixes13
      source12_2 indices12_2 = true := by
  decide +kernel

private theorem piece12_2 :
    stepCheck (tableFrame 12) source12_2 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12)
    prefixes13 source12_2 indices12_2 indexed12_2

private def source12_3 : List (List Nat) := [[12,18,10],[12,18,11],[12,18,12],[12,18,13],[12,18,14],[12,18,15],[12,18,16],[12,18,17],[12,18,18],[13,9,1],[13,9,2],[13,9,3],[13,9,4],[13,9,5],[13,9,6],[13,9,7],[13,9,8],[13,9,9],[13,9,10],[13,9,11],[13,9,12],[13,9,13],[13,9,14],[13,9,15]]

private def candidates12_3 : List (List Nat) := [[22],[23],[24],[25],[26],[27],[28],[29],[30],[32],[33],[34],[35],[36],[37],[38],[39],[31,40],[41],[42],[43],[44],[45],[46]]

private def indices12_3 : List (Nat × Nat) :=
  proposalIndices (tableFrame 12) prefixes13 source12_3 candidates12_3

private theorem indexed12_3 :
    N228IndexedPrefixCertificate.check (tableFrame 12) prefixes13
      source12_3 indices12_3 = true := by
  decide +kernel

private theorem piece12_3 :
    stepCheck (tableFrame 12) source12_3 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12)
    prefixes13 source12_3 indices12_3 indexed12_3

private def source12_4 : List (List Nat) := [[13,9,16],[13,9,17],[13,9,18],[13,15,14],[13,15,15],[13,15,16],[13,15,17],[13,15,18],[13,16,0],[13,16,1],[13,16,2],[13,16,3],[13,16,4],[13,16,5],[13,16,6],[13,16,7],[13,16,8],[13,16,9],[13,16,10],[13,16,11],[13,16,12],[13,16,13],[13,16,14],[13,16,15]]

private def candidates12_4 : List (List Nat) := [[47],[48],[49],[50],[51],[52],[53],[54],[56],[57],[58],[59],[60],[61],[62],[63],[64],[55,56],[57],[58],[59],[60],[61],[62]]

private def indices12_4 : List (Nat × Nat) :=
  proposalIndices (tableFrame 12) prefixes13 source12_4 candidates12_4

private theorem indexed12_4 :
    N228IndexedPrefixCertificate.check (tableFrame 12) prefixes13
      source12_4 indices12_4 = true := by
  decide +kernel

private theorem piece12_4 :
    stepCheck (tableFrame 12) source12_4 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12)
    prefixes13 source12_4 indices12_4 indexed12_4

private def source12_5 : List (List Nat) := [[13,17,16],[13,17,17],[13,17,18],[13,18,0],[13,18,1],[13,18,2],[13,18,3],[13,18,4],[13,18,5],[13,18,9],[14,0,0]]

private def candidates12_5 : List (List Nat) := [[65],[66],[67],[69],[70],[71],[72],[73],[74],[68,69],[75]]

private def indices12_5 : List (Nat × Nat) :=
  proposalIndices (tableFrame 12) prefixes13 source12_5 candidates12_5

private theorem indexed12_5 :
    N228IndexedPrefixCertificate.check (tableFrame 12) prefixes13
      source12_5 indices12_5 = true := by
  decide +kernel

private theorem piece12_5 :
    stepCheck (tableFrame 12) source12_5 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12)
    prefixes13 source12_5 indices12_5 indexed12_5

theorem checked12 : stepCheck (tableFrame 12) prefixes12 prefixes13 = true := by
  change stepCheck (tableFrame 12) (((((source12_0 ++ source12_1) ++ source12_2) ++ source12_3) ++ source12_4) ++ source12_5) prefixes13 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro (And.intro (And.intro (And.intro (And.intro piece12_0 piece12_1) piece12_2) piece12_3) piece12_4) piece12_5)

theorem step12 (Q Z : List Nat) (hE : Accept (tableFrame 12) Q Z)
    (hp : HasPrefix prefixes12 Q) : HasPrefix prefixes13 Z :=
  transfer (tableFrame 12) prefixes12 prefixes13 Q Z
    (by decide) (by decide) (by decide) checked12 hp hE

#print axioms checked11
#print axioms checked12
end N228RootPrefix17414
