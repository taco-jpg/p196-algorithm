import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase073A
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase073B
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase073C
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase073D

namespace N228RootPrefix1817
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check7_3 : stepCheck (tableFrame 7) (extendOne source7_3) prefixes8 = true := by
  have hs : source7_3 = source7_3a ++ source7_3b ++ source7_3c ++ source7_3d := rfl
  have he : extendOne source7_3 = extendOne source7_3a ++ extendOne source7_3b ++
      extendOne source7_3c ++ extendOne source7_3d := by
    rw [hs]
    simp only [extendOne, List.flatMap_append]
  rw [he]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro check7_3a check7_3b) check7_3c) check7_3d

/-- Refresh with the actual fourth source coefficient before the moving border. -/
theorem step7_3 (Q Z : List Nat) (hE : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix source7_3 Q) (hw : 4 ≤ Q.length) : HasPrefix prefixes8 Z :=
  transfer (tableFrame 7) (extendOne source7_3) prefixes8 Q Z (by decide)
    (by decide) (by decide) check7_3
    (refresh source7_3 Q 4 hp (by decide) hw hE.1) hE

#print axioms step7_3
end N228RootPrefix1817
