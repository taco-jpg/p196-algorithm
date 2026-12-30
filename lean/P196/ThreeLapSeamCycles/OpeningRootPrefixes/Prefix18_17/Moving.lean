import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase07_0
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase07_1
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase07_2
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase07_3

namespace N228RootPrefix1817
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem step7 (Q Z : List Nat) (hE : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix prefixes7 Q) (hw : 4 ≤ Q.length) : HasPrefix prefixes8 Z := by
  obtain ⟨P,hP,T,hQ⟩ := hp
  simp only [prefixes7,List.mem_append] at hP
  rcases hP with ((hP | hP) | hP) | hP
  · exact step7_0 Q Z hE ⟨P,hP,T,hQ⟩ hw
  · exact step7_1 Q Z hE ⟨P,hP,T,hQ⟩ hw
  · exact step7_2 Q Z hE ⟨P,hP,T,hQ⟩ hw
  · exact step7_3 Q Z hE ⟨P,hP,T,hQ⟩ hw

#print axioms step7
end N228RootPrefix1817
