import P196.N228RootPrefix17414.Phase07

namespace N228RootPrefix17414
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def source8_0 : List (List Nat) := [[0,9,0],[0,9,1],[0,9,2],[0,9,3],[0,9,4],[0,9,5],[0,9,6],[0,9,7],[0,9,8],[0,9,9],[0,9,10],[0,9,11],[0,9,12],[0,9,13],[0,9,14],[0,9,15],[0,9,16],[0,9,17],[0,9,18],[0,10,0],[0,10,1],[0,10,2],[0,10,3],[0,10,4]]

private def candidates8_0 : List (List Nat) := [[85],[86],[87],[88],[89],[90],[91],[92],[93],[94,104],[95],[96],[97],[98],[99],[100],[101],[102],[103],[1],[2],[3],[4],[5]]

private def indices8_0 : List (Nat × Nat) :=
  proposalIndices (tableFrame 8) prefixes9 source8_0 candidates8_0

private theorem indexed8_0 :
    N228IndexedPrefixCertificate.check (tableFrame 8) prefixes9
      source8_0 indices8_0 = true := by
  decide +kernel

private theorem piece8_0 :
    stepCheck (tableFrame 8) source8_0 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8)
    prefixes9 source8_0 indices8_0 indexed8_0

private def source8_1 : List (List Nat) := [[0,10,5],[0,10,6],[0,10,7],[0,10,8],[0,10,9],[0,10,10],[0,10,11],[0,10,12],[0,10,13],[0,10,14],[0,10,15],[0,10,16],[0,10,17],[0,11,0],[0,11,1],[0,11,2],[0,11,3],[0,11,4],[0,11,5],[0,11,6],[0,11,7],[0,11,8],[0,11,9],[0,11,10]]

private def candidates8_1 : List (List Nat) := [[6],[7],[8],[9],[0,1],[2],[3],[4],[5],[6],[7],[8],[9],[11],[12],[13],[14],[15],[16],[17],[18],[19],[10,11],[12]]

private def indices8_1 : List (Nat × Nat) :=
  proposalIndices (tableFrame 8) prefixes9 source8_1 candidates8_1

private theorem indexed8_1 :
    N228IndexedPrefixCertificate.check (tableFrame 8) prefixes9
      source8_1 indices8_1 = true := by
  decide +kernel

private theorem piece8_1 :
    stepCheck (tableFrame 8) source8_1 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8)
    prefixes9 source8_1 indices8_1 indexed8_1

private def source8_2 : List (List Nat) := [[0,11,11],[0,11,12],[0,11,13],[0,11,14],[0,11,15],[0,11,16],[0,11,17],[0,11,18],[0,12,0],[0,12,1],[0,12,2],[0,12,3],[0,12,4],[0,12,5],[0,12,6],[0,12,7],[0,12,8],[0,12,9],[0,12,10],[0,12,11],[0,12,12],[0,12,13],[0,12,14],[0,12,15]]

private def candidates8_2 : List (List Nat) := [[13],[14],[15],[16],[17],[18],[19],[20],[22],[23],[24],[25],[26],[27],[28],[29],[30],[21,22],[23],[24],[25],[26],[27],[28]]

private def indices8_2 : List (Nat × Nat) :=
  proposalIndices (tableFrame 8) prefixes9 source8_2 candidates8_2

private theorem indexed8_2 :
    N228IndexedPrefixCertificate.check (tableFrame 8) prefixes9
      source8_2 indices8_2 = true := by
  decide +kernel

private theorem piece8_2 :
    stepCheck (tableFrame 8) source8_2 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8)
    prefixes9 source8_2 indices8_2 indexed8_2

private def source8_3 : List (List Nat) := [[0,12,16],[0,12,17],[0,13,0],[0,13,1],[0,13,2],[0,13,3],[0,13,4],[0,13,5],[0,13,6],[0,13,7],[0,13,8],[0,13,9],[0,13,10],[0,13,11],[0,13,12],[0,13,13],[0,13,14],[0,13,15],[0,13,16],[0,13,17],[0,13,18],[0,14,0],[0,14,1],[0,14,2]]

private def candidates8_3 : List (List Nat) := [[29],[30],[32],[33],[34],[35],[36],[37],[38],[39],[40],[31,32],[33],[34],[35],[36],[37],[38],[39],[40],[41],[43],[44],[45]]

private def indices8_3 : List (Nat × Nat) :=
  proposalIndices (tableFrame 8) prefixes9 source8_3 candidates8_3

private theorem indexed8_3 :
    N228IndexedPrefixCertificate.check (tableFrame 8) prefixes9
      source8_3 indices8_3 = true := by
  decide +kernel

private theorem piece8_3 :
    stepCheck (tableFrame 8) source8_3 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8)
    prefixes9 source8_3 indices8_3 indexed8_3

private def source8_4 : List (List Nat) := [[0,14,3],[0,14,4],[0,14,5],[0,14,6],[0,14,7],[0,14,8],[0,14,9],[0,14,10],[0,14,11],[0,14,12],[0,14,13],[0,14,14],[0,14,15],[0,14,16],[0,14,17],[0,15,0],[0,15,1],[0,15,2],[0,15,3],[0,15,4],[0,15,5],[0,15,6],[0,15,7],[0,15,8]]

private def candidates8_4 : List (List Nat) := [[46],[47],[48],[49],[50],[51],[42,43],[44],[45],[46],[47],[48],[49],[50],[51],[53],[54],[55],[56],[57],[58],[59],[60],[61]]

private def indices8_4 : List (Nat × Nat) :=
  proposalIndices (tableFrame 8) prefixes9 source8_4 candidates8_4

private theorem indexed8_4 :
    N228IndexedPrefixCertificate.check (tableFrame 8) prefixes9
      source8_4 indices8_4 = true := by
  decide +kernel

private theorem piece8_4 :
    stepCheck (tableFrame 8) source8_4 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8)
    prefixes9 source8_4 indices8_4 indexed8_4

private def source8_5 : List (List Nat) := [[0,15,9],[0,15,10],[0,15,11],[0,15,12],[0,15,13],[0,15,14],[0,15,15],[0,15,16],[0,15,17],[0,15,18],[0,16,0],[0,16,1],[0,16,2],[0,16,3],[0,16,4],[0,16,5],[0,16,6],[0,16,7],[0,16,8],[0,16,9],[0,16,10],[0,16,11],[0,16,12],[0,16,13]]

private def candidates8_5 : List (List Nat) := [[52,53],[54],[55],[56],[57],[58],[59],[60],[61],[62],[64],[65],[66],[67],[68],[69],[70],[71],[72],[63,64],[65],[66],[67],[68]]

private def indices8_5 : List (Nat × Nat) :=
  proposalIndices (tableFrame 8) prefixes9 source8_5 candidates8_5

private theorem indexed8_5 :
    N228IndexedPrefixCertificate.check (tableFrame 8) prefixes9
      source8_5 indices8_5 = true := by
  decide +kernel

private theorem piece8_5 :
    stepCheck (tableFrame 8) source8_5 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8)
    prefixes9 source8_5 indices8_5 indexed8_5

private def source8_6 : List (List Nat) := [[0,16,14],[0,16,15],[0,16,16],[0,16,17],[0,17,0],[0,17,1],[0,17,2],[0,17,3],[0,17,4],[0,17,5],[0,17,6],[0,17,7],[0,17,8],[0,17,9],[0,17,10],[0,17,11],[0,17,12],[0,17,13],[0,17,14],[0,17,15],[0,17,16],[0,17,17],[0,17,18],[0,18,0]]

private def candidates8_6 : List (List Nat) := [[69],[70],[71],[72],[74],[75],[76],[77],[78],[79],[80],[81],[82],[73,74],[75],[76],[77],[78],[79],[80],[81],[82],[83],[85]]

private def indices8_6 : List (Nat × Nat) :=
  proposalIndices (tableFrame 8) prefixes9 source8_6 candidates8_6

private theorem indexed8_6 :
    N228IndexedPrefixCertificate.check (tableFrame 8) prefixes9
      source8_6 indices8_6 = true := by
  decide +kernel

private theorem piece8_6 :
    stepCheck (tableFrame 8) source8_6 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8)
    prefixes9 source8_6 indices8_6 indexed8_6

private def source8_7 : List (List Nat) := [[0,18,1],[0,18,2],[0,18,3],[0,18,4],[0,18,5],[0,18,6],[0,18,7],[0,18,8],[0,18,9],[0,18,10],[0,18,11],[0,18,12],[0,18,13],[0,18,14],[0,18,15],[0,18,16],[0,18,17],[5,9,1],[5,9,2],[5,9,3],[5,9,4],[5,9,5],[5,9,6],[5,9,7]]

private def candidates8_7 : List (List Nat) := [[86],[87],[88],[89],[90],[91],[92],[93],[84,85],[86],[87],[88],[89],[90],[91],[92],[93],[116],[117],[118],[119],[120],[121],[122]]

private def indices8_7 : List (Nat × Nat) :=
  proposalIndices (tableFrame 8) prefixes9 source8_7 candidates8_7

private theorem indexed8_7 :
    N228IndexedPrefixCertificate.check (tableFrame 8) prefixes9
      source8_7 indices8_7 = true := by
  decide +kernel

private theorem piece8_7 :
    stepCheck (tableFrame 8) source8_7 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8)
    prefixes9 source8_7 indices8_7 indexed8_7

private def source8_8 : List (List Nat) := [[5,9,8],[5,9,9],[5,9,10],[5,9,11],[5,9,12],[5,9,13],[5,9,14],[5,9,15],[5,9,16],[5,9,17],[5,9,18],[5,10,0],[5,10,1],[5,10,2],[5,10,3],[5,10,4],[5,10,5],[5,10,6],[5,10,7],[5,10,8],[5,10,9],[5,10,10],[5,10,11],[5,10,12]]

private def candidates8_8 : List (List Nat) := [[123],[124,134],[125],[126],[127],[128],[129],[130],[131],[132],[133],[106],[107],[108],[109],[110],[111],[112],[113],[114],[105,106],[107],[108],[109]]

private def indices8_8 : List (Nat × Nat) :=
  proposalIndices (tableFrame 8) prefixes9 source8_8 candidates8_8

private theorem indexed8_8 :
    N228IndexedPrefixCertificate.check (tableFrame 8) prefixes9
      source8_8 indices8_8 = true := by
  decide +kernel

private theorem piece8_8 :
    stepCheck (tableFrame 8) source8_8 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8)
    prefixes9 source8_8 indices8_8 indexed8_8

private def source8_9 : List (List Nat) := [[5,10,13],[5,10,14],[5,10,15],[5,10,16],[5,10,17],[5,10,18],[6,11,0],[6,11,1],[6,11,2],[6,11,3],[6,11,4],[6,11,5],[6,11,6],[6,11,7],[6,11,8],[6,11,9],[6,11,10],[6,11,11],[6,11,12],[6,11,13],[6,11,14],[6,11,15],[6,11,16],[6,11,17]]

private def candidates8_9 : List (List Nat) := [[110],[111],[112],[113],[114],[115],[136],[137],[138],[139],[140],[141],[142],[143],[144],[135,136],[137],[138],[139],[140],[141],[142],[143],[144]]

private def indices8_9 : List (Nat × Nat) :=
  proposalIndices (tableFrame 8) prefixes9 source8_9 candidates8_9

private theorem indexed8_9 :
    N228IndexedPrefixCertificate.check (tableFrame 8) prefixes9
      source8_9 indices8_9 = true := by
  decide +kernel

private theorem piece8_9 :
    stepCheck (tableFrame 8) source8_9 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8)
    prefixes9 source8_9 indices8_9 indexed8_9

private def source8_10 : List (List Nat) := [[6,11,18],[6,12,0],[6,12,1],[6,12,2],[6,12,3],[6,12,4],[6,12,5],[6,12,6],[6,12,7],[6,12,8],[6,12,9],[6,12,10],[6,12,11],[6,12,12],[6,12,13],[6,12,14],[6,12,15],[6,12,16],[6,12,17],[6,13,0],[6,13,1],[6,13,2],[6,13,3],[6,13,4]]

private def candidates8_10 : List (List Nat) := [[145],[147],[148],[149],[150],[151],[152],[153],[154],[155],[146,147],[148],[149],[150],[151],[152],[153],[154],[155],[157],[158],[159],[160],[161]]

private def indices8_10 : List (Nat × Nat) :=
  proposalIndices (tableFrame 8) prefixes9 source8_10 candidates8_10

private theorem indexed8_10 :
    N228IndexedPrefixCertificate.check (tableFrame 8) prefixes9
      source8_10 indices8_10 = true := by
  decide +kernel

private theorem piece8_10 :
    stepCheck (tableFrame 8) source8_10 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8)
    prefixes9 source8_10 indices8_10 indexed8_10

private def source8_11 : List (List Nat) := [[6,13,5],[6,13,6],[6,13,7],[6,13,8],[6,13,9],[6,13,10],[6,13,11],[6,13,12],[6,13,13],[6,13,14],[6,13,15],[6,13,16],[6,13,17],[6,13,18],[6,14,0],[6,14,1],[6,14,2],[6,14,3],[6,14,4],[6,14,5],[6,14,6],[6,14,7],[6,14,8],[6,14,9]]

private def candidates8_11 : List (List Nat) := [[162],[163],[164],[165],[156,157],[158],[159],[160],[161],[162],[163],[164],[165],[166],[168],[169],[170],[171],[172],[173],[174],[175],[176],[167,168]]

private def indices8_11 : List (Nat × Nat) :=
  proposalIndices (tableFrame 8) prefixes9 source8_11 candidates8_11

private theorem indexed8_11 :
    N228IndexedPrefixCertificate.check (tableFrame 8) prefixes9
      source8_11 indices8_11 = true := by
  decide +kernel

private theorem piece8_11 :
    stepCheck (tableFrame 8) source8_11 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8)
    prefixes9 source8_11 indices8_11 indexed8_11

private def source8_12 : List (List Nat) := [[6,14,10],[6,14,11],[6,14,12],[6,14,13],[6,14,14],[6,14,15],[6,14,16],[6,14,17]]

private def candidates8_12 : List (List Nat) := [[169],[170],[171],[172],[173],[174],[175],[176]]

private def indices8_12 : List (Nat × Nat) :=
  proposalIndices (tableFrame 8) prefixes9 source8_12 candidates8_12

private theorem indexed8_12 :
    N228IndexedPrefixCertificate.check (tableFrame 8) prefixes9
      source8_12 indices8_12 = true := by
  decide +kernel

private theorem piece8_12 :
    stepCheck (tableFrame 8) source8_12 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8)
    prefixes9 source8_12 indices8_12 indexed8_12

theorem checked8 : stepCheck (tableFrame 8) prefixes8 prefixes9 = true := by
  change stepCheck (tableFrame 8) ((((((((((((source8_0 ++ source8_1) ++ source8_2) ++ source8_3) ++ source8_4) ++ source8_5) ++ source8_6) ++ source8_7) ++ source8_8) ++ source8_9) ++ source8_10) ++ source8_11) ++ source8_12) prefixes9 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro piece8_0 piece8_1) piece8_2) piece8_3) piece8_4) piece8_5) piece8_6) piece8_7) piece8_8) piece8_9) piece8_10) piece8_11) piece8_12)

theorem step8 (Q Z : List Nat) (hE : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix prefixes8 Q) : HasPrefix prefixes9 Z :=
  transfer (tableFrame 8) prefixes8 prefixes9 Q Z
    (by decide) (by decide) (by decide) checked8 hp hE

#print axioms checked8
end N228RootPrefix17414
