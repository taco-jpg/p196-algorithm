import P196.N228RootPrefix17414.Phase15

namespace N228RootPrefix17414
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def source18_0 : List (List Nat) := [[7,0],[7,1],[7,2],[7,3],[7,4],[7,5],[7,6],[7,7],[7,8],[7,9],[7,10],[7,11],[7,12],[7,13],[11,6],[11,7],[11,8],[11,9],[11,10],[11,11],[11,12],[11,13],[11,14],[11,15]]

private def candidates18_0 : List (List Nat) := [[36],[37],[38],[39],[40],[41],[42],[43],[44],[45,46],[37],[38],[39],[40],[7],[8],[9],[0,1],[2],[3],[4],[5],[6],[7]]

private def indices18_0 : List (Nat × Nat) :=
  proposalIndices (tableFrame 18) prefixes19 source18_0 candidates18_0

private theorem indexed18_0 :
    N228IndexedPrefixCertificate.check (tableFrame 18) prefixes19
      source18_0 indices18_0 = true := by
  decide +kernel

private theorem piece18_0 :
    stepCheck (tableFrame 18) source18_0 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18)
    prefixes19 source18_0 indices18_0 indexed18_0

private def source18_1 : List (List Nat) := [[12,2],[12,3],[12,4],[12,5],[13,18],[14,0],[14,1],[14,2],[14,3],[14,4],[14,5],[14,6],[14,7],[14,9],[15,8],[15,9],[15,10],[15,11],[15,12],[15,13],[15,14],[15,15],[15,16],[15,17]]

private def candidates18_1 : List (List Nat) := [[10],[11],[12],[13],[14],[16],[17],[18],[19],[20],[21],[22],[23],[15,16],[33],[24,25],[26],[27],[28],[29],[30],[31],[32],[33]]

private def indices18_1 : List (Nat × Nat) :=
  proposalIndices (tableFrame 18) prefixes19 source18_1 candidates18_1

private theorem indexed18_1 :
    N228IndexedPrefixCertificate.check (tableFrame 18) prefixes19
      source18_1 indices18_1 = true := by
  decide +kernel

private theorem piece18_1 :
    stepCheck (tableFrame 18) source18_1 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18)
    prefixes19 source18_1 indices18_1 indexed18_1

private def source18_2 : List (List Nat) := [[15,18],[16,0],[16,1],[16,2],[16,3],[16,4],[16,5],[16,6],[16,7],[16,8],[16,9]]

private def candidates18_2 : List (List Nat) := [[34],[36],[37],[38],[39],[40],[41],[42],[43],[44],[35,36]]

private def indices18_2 : List (Nat × Nat) :=
  proposalIndices (tableFrame 18) prefixes19 source18_2 candidates18_2

private theorem indexed18_2 :
    N228IndexedPrefixCertificate.check (tableFrame 18) prefixes19
      source18_2 indices18_2 = true := by
  decide +kernel

private theorem piece18_2 :
    stepCheck (tableFrame 18) source18_2 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18)
    prefixes19 source18_2 indices18_2 indexed18_2

theorem checked18 : stepCheck (tableFrame 18) prefixes18 prefixes19 = true := by
  change stepCheck (tableFrame 18) ((source18_0 ++ source18_1) ++ source18_2) prefixes19 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro (And.intro piece18_0 piece18_1) piece18_2)

theorem step18 (Q Z : List Nat) (hE : Accept (tableFrame 18) Q Z)
    (hp : HasPrefix prefixes18 Q) : HasPrefix prefixes19 Z :=
  transfer (tableFrame 18) prefixes18 prefixes19 Q Z
    (by decide) (by decide) (by decide) checked18 hp hE

private def source19_0 : List (List Nat) := [[5,1],[5,2],[5,3],[5,4],[5,5],[5,6],[5,7],[5,8],[5,9],[5,10],[6,5],[6,6],[6,7],[6,8],[7,13],[8,4],[8,5],[8,6],[8,7],[8,8],[8,9],[8,10],[8,11],[8,12]]

private def candidates19_0 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

private def indices19_0 : List (Nat × Nat) :=
  proposalIndices (tableFrame 19) prefixes20 source19_0 candidates19_0

private theorem indexed19_0 :
    N228IndexedPrefixCertificate.check (tableFrame 19) prefixes20
      source19_0 indices19_0 = true := by
  decide +kernel

private theorem piece19_0 :
    stepCheck (tableFrame 19) source19_0 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19)
    prefixes20 source19_0 indices19_0 indexed19_0

private def source19_1 : List (List Nat) := [[9,5],[9,6],[9,7],[9,8],[9,9],[9,10],[9,11],[9,12],[9,13],[9,14],[9,15],[10,6],[10,7],[10,8],[10,9],[10,10],[10,11],[10,12],[10,13],[10,14],[10,15],[10,16],[10,17]]

private def candidates19_1 : List (List Nat) := [[],[],[],[],[0],[1,2],[3,4],[5,6],[7,8],[9,10],[11,12],[14,15],[16,17],[18,19],[13,20],[21,22],[23,24],[25,26],[27,28],[29,30],[31,32],[33,34],[35,36]]

private def indices19_1 : List (Nat × Nat) :=
  proposalIndices (tableFrame 19) prefixes20 source19_1 candidates19_1

private theorem indexed19_1 :
    N228IndexedPrefixCertificate.check (tableFrame 19) prefixes20
      source19_1 indices19_1 = true := by
  decide +kernel

private theorem piece19_1 :
    stepCheck (tableFrame 19) source19_1 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19)
    prefixes20 source19_1 indices19_1 indexed19_1

theorem checked19 : stepCheck (tableFrame 19) prefixes19 prefixes20 = true := by
  change stepCheck (tableFrame 19) (source19_0 ++ source19_1) prefixes20 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro piece19_0 piece19_1)

theorem step19 (Q Z : List Nat) (hE : Accept (tableFrame 19) Q Z)
    (hp : HasPrefix prefixes19 Q) : HasPrefix prefixes20 Z :=
  transfer (tableFrame 19) prefixes19 prefixes20 Q Z
    (by decide) (by decide) (by decide) checked19 hp hE

private def source20_0 : List (List Nat) := [[0,0],[0,1],[0,2],[0,3],[0,4],[0,5],[0,6],[0,7],[0,8],[0,9],[0,10],[0,11],[0,12],[1,9],[1,13],[1,14],[1,15],[1,16],[1,17],[1,18],[2,0],[2,1],[2,2],[2,3]]

private def candidates20_0 : List (List Nat) := [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9,10],[1],[2],[3],[16,17],[11],[12],[13],[14],[15],[16],[18],[19],[20],[21]]

private def indices20_0 : List (Nat × Nat) :=
  proposalIndices (tableFrame 20) prefixes21 source20_0 candidates20_0

private theorem indexed20_0 :
    N228IndexedPrefixCertificate.check (tableFrame 20) prefixes21
      source20_0 indices20_0 = true := by
  decide +kernel

private theorem piece20_0 :
    stepCheck (tableFrame 20) source20_0 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20)
    prefixes21 source20_0 indices20_0 indexed20_0

private def source20_1 : List (List Nat) := [[2,4],[2,5],[2,6],[2,7],[2,8],[2,9],[2,10],[2,11],[2,12],[2,13],[2,14],[2,15],[2,16]]

private def candidates20_1 : List (List Nat) := [[22],[23],[24],[25],[26],[27,28],[19],[20],[21],[22],[23],[24],[25]]

private def indices20_1 : List (Nat × Nat) :=
  proposalIndices (tableFrame 20) prefixes21 source20_1 candidates20_1

private theorem indexed20_1 :
    N228IndexedPrefixCertificate.check (tableFrame 20) prefixes21
      source20_1 indices20_1 = true := by
  decide +kernel

private theorem piece20_1 :
    stepCheck (tableFrame 20) source20_1 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20)
    prefixes21 source20_1 indices20_1 indexed20_1

theorem checked20 : stepCheck (tableFrame 20) prefixes20 prefixes21 = true := by
  change stepCheck (tableFrame 20) (source20_0 ++ source20_1) prefixes21 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro piece20_0 piece20_1)

theorem step20 (Q Z : List Nat) (hE : Accept (tableFrame 20) Q Z)
    (hp : HasPrefix prefixes20 Q) : HasPrefix prefixes21 Z :=
  transfer (tableFrame 20) prefixes20 prefixes21 Q Z
    (by decide) (by decide) (by decide) checked20 hp hE

#print axioms checked18
#print axioms checked19
#print axioms checked20
end N228RootPrefix17414
