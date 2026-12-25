import P196.N228RootPrefix17414.Phase11

namespace N228RootPrefix17414
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def source13_0 : List (List Nat) := [[3,1,0],[3,1,1],[3,1,2],[3,2,2],[3,2,3],[3,2,4],[3,2,5],[3,2,6],[3,2,7],[3,2,8],[3,2,9],[3,2,10],[3,2,11],[3,3,2],[3,3,3],[3,3,4],[3,3,5],[3,3,6],[3,4,10],[3,4,11],[5,12,8],[5,12,9],[5,12,10],[5,12,11]]

private def candidates13_0 : List (List Nat) := [[0,1],[2,3],[4,5],[6,7],[8,9],[10,11],[12,13],[14,15],[16,17],[18,19],[20,25],[21,22],[23,24],[26,27],[28,29],[30,31],[32,33],[34,35],[36,37],[38,39],[41,42],[40,43],[44,45],[46,47]]

private def indices13_0 : List (Nat × Nat) :=
  proposalIndices (tableFrame 13) prefixes14 source13_0 candidates13_0

private theorem indexed13_0 :
    N228IndexedPrefixCertificate.check (tableFrame 13) prefixes14
      source13_0 indices13_0 = true := by
  decide +kernel

private theorem piece13_0 :
    stepCheck (tableFrame 13) source13_0 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13)
    prefixes14 source13_0 indices13_0 indexed13_0

private def source13_1 : List (List Nat) := [[5,12,12],[5,12,13],[5,12,14],[5,12,15],[5,12,16],[5,12,17],[5,12,18],[6,3,9],[6,3,11],[6,3,12],[6,3,13],[6,3,14],[6,3,15],[6,3,16],[6,3,17],[6,3,18],[6,4,0],[6,4,1],[6,4,2],[6,4,3],[6,4,4],[6,4,5],[6,4,6],[6,4,7]]

private def candidates13_1 : List (List Nat) := [[48,49],[50,51],[52,53],[54,55],[56,57],[58,59],[60,61],[62,70],[63,64],[65,66],[67,68],[69,70],[71,72],[73,74],[75,76],[77,78],[79,80],[81,82],[83,84],[85,86],[87,88],[89,90],[91,92],[93,94]]

private def indices13_1 : List (Nat × Nat) :=
  proposalIndices (tableFrame 13) prefixes14 source13_1 candidates13_1

private theorem indexed13_1 :
    N228IndexedPrefixCertificate.check (tableFrame 13) prefixes14
      source13_1 indices13_1 = true := by
  decide +kernel

private theorem piece13_1 :
    stepCheck (tableFrame 13) source13_1 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13)
    prefixes14 source13_1 indices13_1 indexed13_1

private def source13_2 : List (List Nat) := [[6,4,8],[6,4,9],[6,10,11],[6,10,12],[6,10,13],[6,10,14],[6,10,15],[6,11,6],[6,11,7],[6,11,8],[6,11,9],[6,11,10],[6,11,11],[6,11,12],[6,11,13],[6,11,14],[6,11,15],[6,12,15],[6,12,16],[6,12,17],[6,13,8],[6,13,9],[6,13,10],[6,13,11]]

private def candidates13_2 : List (List Nat) := [[95,96],[97,98],[99,100],[101,102],[103,104],[105,106],[107,108],[110,111],[112,113],[114,115],[109,116],[117,118],[119,120],[121,122],[123,124],[125,126],[127,128],[129,130],[131,132],[133,134],[136,137],[135,138],[139,140],[141,142]]

private def indices13_2 : List (Nat × Nat) :=
  proposalIndices (tableFrame 13) prefixes14 source13_2 candidates13_2

private theorem indexed13_2 :
    N228IndexedPrefixCertificate.check (tableFrame 13) prefixes14
      source13_2 indices13_2 = true := by
  decide +kernel

private theorem piece13_2 :
    stepCheck (tableFrame 13) source13_2 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13)
    prefixes14 source13_2 indices13_2 indexed13_2

private def source13_3 : List (List Nat) := [[6,13,12],[6,13,13],[6,13,14],[7,5,0],[10,11,4],[10,11,5],[10,11,6],[10,11,7],[10,11,8],[10,11,9],[10,11,10],[10,11,11],[10,11,12],[10,11,13],[10,12,4],[10,12,5],[10,12,6],[10,12,7],[10,12,8],[10,12,9],[10,12,10],[10,12,11],[10,12,12],[10,13,6]]

private def candidates13_3 : List (List Nat) := [[143,144],[145,146],[147,148],[149,150],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

private def indices13_3 : List (Nat × Nat) :=
  proposalIndices (tableFrame 13) prefixes14 source13_3 candidates13_3

private theorem indexed13_3 :
    N228IndexedPrefixCertificate.check (tableFrame 13) prefixes14
      source13_3 indices13_3 = true := by
  decide +kernel

private theorem piece13_3 :
    stepCheck (tableFrame 13) source13_3 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13)
    prefixes14 source13_3 indices13_3 indexed13_3

private def source13_4 : List (List Nat) := [[10,13,7],[10,13,8],[10,13,9],[10,13,10],[10,13,14],[10,13,15],[11,18,10],[11,18,11],[11,18,12],[11,18,13],[11,18,14],[11,18,15],[11,18,16],[11,18,17],[11,18,18],[12,9,0],[12,9,1],[12,9,2],[12,9,3],[12,9,4],[12,9,5],[12,9,6],[12,9,7],[12,9,8]]

private def candidates13_4 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

private def indices13_4 : List (Nat × Nat) :=
  proposalIndices (tableFrame 13) prefixes14 source13_4 candidates13_4

private theorem indexed13_4 :
    N228IndexedPrefixCertificate.check (tableFrame 13) prefixes14
      source13_4 indices13_4 = true := by
  decide +kernel

private theorem piece13_4 :
    stepCheck (tableFrame 13) source13_4 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13)
    prefixes14 source13_4 indices13_4 indexed13_4

private def source13_5 : List (List Nat) := [[12,9,9]]

private def candidates13_5 : List (List Nat) := [[]]

private def indices13_5 : List (Nat × Nat) :=
  proposalIndices (tableFrame 13) prefixes14 source13_5 candidates13_5

private theorem indexed13_5 :
    N228IndexedPrefixCertificate.check (tableFrame 13) prefixes14
      source13_5 indices13_5 = true := by
  decide +kernel

private theorem piece13_5 :
    stepCheck (tableFrame 13) source13_5 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13)
    prefixes14 source13_5 indices13_5 indexed13_5

theorem checked13 : stepCheck (tableFrame 13) prefixes13 prefixes14 = true := by
  change stepCheck (tableFrame 13) (((((source13_0 ++ source13_1) ++ source13_2) ++ source13_3) ++ source13_4) ++ source13_5) prefixes14 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro (And.intro (And.intro (And.intro (And.intro piece13_0 piece13_1) piece13_2) piece13_3) piece13_4) piece13_5)

theorem step13 (Q Z : List Nat) (hE : Accept (tableFrame 13) Q Z)
    (hp : HasPrefix prefixes13 Q) : HasPrefix prefixes14 Z :=
  transfer (tableFrame 13) prefixes13 prefixes14 Q Z
    (by decide) (by decide) (by decide) checked13 hp hE

private def source14_0 : List (List Nat) := [[6,2,0],[6,2,1],[6,2,2],[6,2,3],[6,2,4],[6,2,5],[6,4,4],[6,4,5],[6,4,6],[6,4,7],[6,4,8],[6,4,9],[6,4,10],[6,4,11],[6,4,12],[6,4,13],[6,4,14],[6,4,15],[6,4,16],[6,4,17],[6,4,18],[6,5,0],[6,5,1],[6,5,2]]

private def candidates14_0 : List (List Nat) := [[88],[89],[90],[91],[92],[93],[97],[98],[99],[100],[101],[102,103],[94],[95],[96],[97],[98],[99],[100],[101],[102],[104],[105],[106]]

private def indices14_0 : List (Nat × Nat) :=
  proposalIndices (tableFrame 14) prefixes15 source14_0 candidates14_0

private theorem indexed14_0 :
    N228IndexedPrefixCertificate.check (tableFrame 14) prefixes15
      source14_0 indices14_0 = true := by
  decide +kernel

private theorem piece14_0 :
    stepCheck (tableFrame 14) source14_0 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14)
    prefixes15 source14_0 indices14_0 indexed14_0

private def source14_1 : List (List Nat) := [[6,5,3],[6,5,9],[6,6,4],[6,6,5],[6,6,6],[6,6,7],[6,6,8],[6,6,9],[6,6,10],[6,6,11],[6,6,12],[6,6,13],[6,9,0],[6,9,1],[6,9,2],[6,9,3],[11,4,9],[11,4,17],[11,4,18],[11,5,0],[11,5,1],[11,5,2],[11,5,3],[11,5,4]]

private def candidates14_1 : List (List Nat) := [[107],[108,109],[113],[114],[115],[116],[117],[118,119],[110],[111],[112],[113],[120],[121],[122],[123],[1,2],[0],[1],[3],[4],[5],[6],[7]]

private def indices14_1 : List (Nat × Nat) :=
  proposalIndices (tableFrame 14) prefixes15 source14_1 candidates14_1

private theorem indexed14_1 :
    N228IndexedPrefixCertificate.check (tableFrame 14) prefixes15
      source14_1 indices14_1 = true := by
  decide +kernel

private theorem piece14_1 :
    stepCheck (tableFrame 14) source14_1 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14)
    prefixes15 source14_1 indices14_1 indexed14_1

private def source14_2 : List (List Nat) := [[11,5,5],[11,5,6],[11,5,7],[11,5,8],[11,5,9],[11,5,10],[11,5,11],[11,5,12],[11,5,13],[11,5,14],[11,5,15],[11,5,16],[11,5,17],[11,5,18],[12,6,18],[12,7,2],[12,7,3],[12,7,4],[12,7,5],[12,7,6],[12,7,7],[12,7,8],[12,7,9],[12,7,10]]

private def candidates14_2 : List (List Nat) := [[8],[9],[10],[11],[12,13],[4],[5],[6],[7],[8],[9],[10],[11],[12],[16],[18],[19],[20],[21],[22],[23],[24],[25,26],[17]]

private def indices14_2 : List (Nat × Nat) :=
  proposalIndices (tableFrame 14) prefixes15 source14_2 candidates14_2

private theorem indexed14_2 :
    N228IndexedPrefixCertificate.check (tableFrame 14) prefixes15
      source14_2 indices14_2 = true := by
  decide +kernel

private theorem piece14_2 :
    stepCheck (tableFrame 14) source14_2 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14)
    prefixes15 source14_2 indices14_2 indexed14_2

private def source14_3 : List (List Nat) := [[12,7,11],[12,7,12],[12,7,13],[12,7,14],[12,7,15],[12,7,16],[12,7,17],[12,8,0],[12,8,1],[12,8,2],[12,8,3],[12,8,4],[12,8,5],[12,8,6],[12,8,7],[12,8,8],[12,8,9],[12,8,10],[12,8,11],[12,8,12],[12,8,13],[12,8,14],[12,8,15],[12,8,16]]

private def candidates14_3 : List (List Nat) := [[18],[19],[20],[21],[22],[23],[24],[27],[28],[29],[30],[31],[32],[33],[34],[35],[36,37],[28],[29],[30],[31],[32],[33],[34]]

private def indices14_3 : List (Nat × Nat) :=
  proposalIndices (tableFrame 14) prefixes15 source14_3 candidates14_3

private theorem indexed14_3 :
    N228IndexedPrefixCertificate.check (tableFrame 14) prefixes15
      source14_3 indices14_3 = true := by
  decide +kernel

private theorem piece14_3 :
    stepCheck (tableFrame 14) source14_3 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14)
    prefixes15 source14_3 indices14_3 indexed14_3

private def source14_4 : List (List Nat) := [[12,8,17],[12,8,18],[12,9,9],[13,1,3],[13,1,4],[13,1,5],[13,1,6],[13,1,7],[13,1,8],[13,1,9],[13,1,10],[13,1,11],[13,1,12],[13,2,9],[13,2,13],[13,2,14],[13,2,15],[13,2,16],[13,2,17],[13,2,18],[13,3,0],[13,3,1],[13,3,2],[13,3,3]]

private def candidates14_4 : List (List Nat) := [[35],[36],[14,15],[40],[41],[42],[43],[44],[45],[46,47],[38],[39],[40],[53,54],[48],[49],[50],[51],[52],[53],[55],[56],[57],[58]]

private def indices14_4 : List (Nat × Nat) :=
  proposalIndices (tableFrame 14) prefixes15 source14_4 candidates14_4

private theorem indexed14_4 :
    N228IndexedPrefixCertificate.check (tableFrame 14) prefixes15
      source14_4 indices14_4 = true := by
  decide +kernel

private theorem piece14_4 :
    stepCheck (tableFrame 14) source14_4 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14)
    prefixes15 source14_4 indices14_4 indexed14_4

private def source14_5 : List (List Nat) := [[13,3,4],[13,3,5],[13,3,6],[13,3,7],[13,3,8],[13,3,9],[13,3,10],[13,3,11],[13,3,12],[13,5,11],[13,5,12],[13,5,13],[13,5,14],[13,5,15],[13,5,16],[13,6,9],[13,6,17],[13,6,18],[13,7,0],[13,7,1],[13,7,2],[13,7,3],[13,7,4],[13,7,5]]

private def candidates14_5 : List (List Nat) := [[59],[60],[61],[62],[63],[64,65],[56],[57],[58],[66],[67],[68],[69],[70],[71],[73,74],[72],[73],[75],[76],[77],[78],[79],[80]]

private def indices14_5 : List (Nat × Nat) :=
  proposalIndices (tableFrame 14) prefixes15 source14_5 candidates14_5

private theorem indexed14_5 :
    N228IndexedPrefixCertificate.check (tableFrame 14) prefixes15
      source14_5 indices14_5 = true := by
  decide +kernel

private theorem piece14_5 :
    stepCheck (tableFrame 14) source14_5 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14)
    prefixes15 source14_5 indices14_5 indexed14_5

private def source14_6 : List (List Nat) := [[13,7,6],[13,7,7],[13,7,8],[13,7,9],[13,7,10],[14,10,0],[14,10,1]]

private def candidates14_6 : List (List Nat) := [[81],[82],[83],[84,85],[76],[86],[87]]

private def indices14_6 : List (Nat × Nat) :=
  proposalIndices (tableFrame 14) prefixes15 source14_6 candidates14_6

private theorem indexed14_6 :
    N228IndexedPrefixCertificate.check (tableFrame 14) prefixes15
      source14_6 indices14_6 = true := by
  decide +kernel

private theorem piece14_6 :
    stepCheck (tableFrame 14) source14_6 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14)
    prefixes15 source14_6 indices14_6 indexed14_6

theorem checked14 : stepCheck (tableFrame 14) prefixes14 prefixes15 = true := by
  change stepCheck (tableFrame 14) ((((((source14_0 ++ source14_1) ++ source14_2) ++ source14_3) ++ source14_4) ++ source14_5) ++ source14_6) prefixes15 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro piece14_0 piece14_1) piece14_2) piece14_3) piece14_4) piece14_5) piece14_6)

theorem step14 (Q Z : List Nat) (hE : Accept (tableFrame 14) Q Z)
    (hp : HasPrefix prefixes14 Q) : HasPrefix prefixes15 Z :=
  transfer (tableFrame 14) prefixes14 prefixes15 Q Z
    (by decide) (by decide) (by decide) checked14 hp hE

#print axioms checked13
#print axioms checked14
end N228RootPrefix17414
