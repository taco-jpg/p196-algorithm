import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_15.Phase08

namespace N228RootPrefix1741315
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def source12_0 : List (List Nat) := [[0,0,0],[0,0,1],[0,0,2],[0,0,3],[0,0,4],[0,0,5],[0,0,6],[0,0,7],[0,0,8],[0,0,9],[0,0,10],[0,0,11],[0,0,12],[0,1,13],[0,1,14],[0,1,15],[0,1,16],[1,9,2],[1,9,3],[1,9,4],[1,9,5],[1,9,6],[1,9,7],[1,9,10]]

private theorem checked12_0 : stepCheck (tableFrame 12) source12_0 prefixes13 = true := by
  decide +kernel

private def source12_1 : List (List Nat) := [[1,9,11],[1,9,12],[1,9,13],[1,9,14],[1,9,15],[1,9,16],[1,9,17],[1,9,18],[1,10,0],[1,10,1],[1,10,9]]

private theorem checked12_1 : stepCheck (tableFrame 12) source12_1 prefixes13 = true := by
  decide +kernel

theorem checked12 : stepCheck (tableFrame 12) prefixes12 prefixes13 = true := by
  change stepCheck (tableFrame 12) (source12_0 ++ source12_1) prefixes13 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro checked12_0 checked12_1)

theorem step12 (Q Z : List Nat) (hE : Accept (tableFrame 12) Q Z)
    (hp : HasPrefix prefixes12 Q) : HasPrefix prefixes13 Z :=
  transfer (tableFrame 12) prefixes12 prefixes13 Q Z
    (by decide) (by decide) (by decide) checked12 hp hE

private def source13_0 : List (List Nat) := [[2,0,0],[2,0,1],[2,0,2],[2,0,3],[2,0,4],[2,0,5],[2,0,6],[2,0,7],[2,0,8],[2,0,9],[2,0,10],[2,1,5],[2,1,6],[2,1,7],[2,1,8],[3,2,0],[3,2,1],[3,2,2],[3,10,11],[3,10,12],[3,10,13],[3,10,14],[3,10,15],[3,10,16]]

private theorem checked13_0 : stepCheck (tableFrame 13) source13_0 prefixes14 = true := by
  decide +kernel

private def source13_1 : List (List Nat) := [[3,11,0],[3,11,1],[3,11,2],[3,11,3],[3,11,4],[3,11,5],[3,11,6],[3,11,7],[3,11,8]]

private theorem checked13_1 : stepCheck (tableFrame 13) source13_1 prefixes14 = true := by
  decide +kernel

theorem checked13 : stepCheck (tableFrame 13) prefixes13 prefixes14 = true := by
  change stepCheck (tableFrame 13) (source13_0 ++ source13_1) prefixes14 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro checked13_0 checked13_1)

theorem step13 (Q Z : List Nat) (hE : Accept (tableFrame 13) Q Z)
    (hp : HasPrefix prefixes13 Q) : HasPrefix prefixes14 Z :=
  transfer (tableFrame 13) prefixes13 prefixes14 Q Z
    (by decide) (by decide) (by decide) checked13 hp hE

private def source14_0 : List (List Nat) := [[4,0,0],[4,0,1],[4,0,2],[4,0,3],[4,0,4],[4,0,5],[4,0,6],[4,0,7],[4,0,8],[4,0,9],[4,0,10],[4,0,11],[4,0,12],[4,0,13],[4,0,14],[4,0,15],[4,0,16],[4,0,17],[4,0,18],[4,1,0],[4,1,1],[4,1,9],[4,2,10],[4,2,11]]

private theorem checked14_0 : stepCheck (tableFrame 14) source14_0 prefixes15 = true := by
  decide +kernel

private def source14_1 : List (List Nat) := [[4,2,12],[4,2,13],[4,2,14],[4,2,15],[4,2,16],[4,2,17],[6,4,0],[6,4,1],[6,4,2],[6,4,3],[6,4,4],[6,4,5],[7,1,3],[7,1,4],[7,1,5],[7,1,6],[7,1,7],[7,1,8],[7,1,9],[7,1,10],[7,1,11],[7,1,12],[7,1,13],[7,1,14]]

private theorem checked14_1 : stepCheck (tableFrame 14) source14_1 prefixes15 = true := by
  decide +kernel

private def source14_2 : List (List Nat) := [[7,2,1],[7,2,2],[7,2,3],[7,2,4],[7,2,5],[7,2,6],[7,2,7],[7,2,8],[7,2,9],[7,2,10],[7,2,11],[7,2,12],[7,2,13],[7,2,14],[7,2,15],[7,2,16],[7,2,17],[7,2,18]]

private theorem checked14_2 : stepCheck (tableFrame 14) source14_2 prefixes15 = true := by
  decide +kernel

theorem checked14 : stepCheck (tableFrame 14) prefixes14 prefixes15 = true := by
  change stepCheck (tableFrame 14) ((source14_0 ++ source14_1) ++ source14_2) prefixes15 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro (And.intro checked14_0 checked14_1) checked14_2)

theorem step14 (Q Z : List Nat) (hE : Accept (tableFrame 14) Q Z)
    (hp : HasPrefix prefixes14 Q) : HasPrefix prefixes15 Z :=
  transfer (tableFrame 14) prefixes14 prefixes15 Q Z
    (by decide) (by decide) (by decide) checked14 hp hE

private def source15_0 : List (List Nat) := [[11,4,0],[11,4,1],[11,4,2],[11,4,3],[11,4,4],[11,4,5],[11,4,6],[11,4,7],[11,4,8],[11,4,9],[11,4,10],[11,5,1],[11,5,2],[11,5,10],[11,5,11],[11,6,3],[11,6,4],[11,6,5],[11,6,6],[11,6,7],[11,6,8],[11,6,9],[11,6,10],[13,10,4]]

private theorem checked15_0 : stepCheck (tableFrame 15) source15_0 prefixes16 = true := by
  decide +kernel

private def source15_1 : List (List Nat) := [[13,10,5],[13,10,6],[13,10,7],[13,10,8],[13,10,9],[14,8,2],[14,8,3],[14,8,4],[14,8,5],[14,8,6],[14,8,7],[14,8,8],[14,8,9],[14,8,10],[14,8,11],[14,9,3],[14,9,4],[14,9,5],[14,9,6],[14,9,7],[14,9,8],[14,9,9],[14,9,10],[14,9,11]]

private theorem checked15_1 : stepCheck (tableFrame 15) source15_1 prefixes16 = true := by
  decide +kernel

private def source15_2 : List (List Nat) := [[14,9,12]]

private theorem checked15_2 : stepCheck (tableFrame 15) source15_2 prefixes16 = true := by
  decide +kernel

theorem checked15 : stepCheck (tableFrame 15) prefixes15 prefixes16 = true := by
  change stepCheck (tableFrame 15) ((source15_0 ++ source15_1) ++ source15_2) prefixes16 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro (And.intro checked15_0 checked15_1) checked15_2)

theorem step15 (Q Z : List Nat) (hE : Accept (tableFrame 15) Q Z)
    (hp : HasPrefix prefixes15 Q) : HasPrefix prefixes16 Z :=
  transfer (tableFrame 15) prefixes15 prefixes16 Q Z
    (by decide) (by decide) (by decide) checked15 hp hE

#print axioms checked12
#print axioms checked13
#print axioms checked14
#print axioms checked15
end N228RootPrefix1741315
