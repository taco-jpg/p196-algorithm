import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase073D0
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase073D1
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase073D2

namespace N228RootPrefix1817
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source7_3d : List (List Nat) := [[8,10,9],[8,10,10],[8,10,11]]

theorem check7_3d : stepCheck (tableFrame 7) (extendOne source7_3d) prefixes8 = true := by
  have hs : source7_3d = source7_3d0 ++ source7_3d1 ++ source7_3d2 := rfl
  have he : extendOne source7_3d = extendOne source7_3d0 ++ extendOne source7_3d1 ++
      extendOne source7_3d2 := by
    rw [hs]
    simp only [extendOne, List.flatMap_append]
  rw [he]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro check7_3d0 check7_3d1) check7_3d2

#print axioms check7_3d
end N228RootPrefix1817
