import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Pair18_14.Core
import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

namespace N228ClosingPair1814
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228ClosingPrefix N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Each independently indexed root avoids18,14. At k=0 this uses the
actual224,225,226,227-to-0 edges, without identifying the three lap words. -/
theorem first228_no_pair1814 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val)≠18::14::T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+224)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm : s%76=72 := by dsimp [s]; omega
  have hm1 : (s+1)%76=73 := by dsimp [s]; omega
  have hm2 : (s+2)%76=74 := by dsimp [s]; omega
  have hm3 : (s+3)%76=75 := by dsimp [s]; omega
  have hz : (s+4)%228=76*k.val := by dsimp [s]; omega
  have h72 : Accept closing72 (Q s) (Q (s+1)) := by
    simpa only [hm,table72,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have h73 : Accept f1 (Q (s+1)) (Q (s+2)) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table73,Nat.mod_eq_of_lt hs1,ha,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have h74 : Accept closingEven (Q (s+2)) (Q (s+3)) := by
    have ha : s+2+1=s+3 := by omega
    simpa only [hm2,table74,Nat.mod_eq_of_lt hs2,ha,Nat.mod_eq_of_lt hs3] using hl (s+2) hs2
  have h75 : Accept closingOdd (Q (s+3)) (18::14::T) := by
    have ha : s+3+1=s+4 := by omega
    simpa only [hm3,table75,Nat.mod_eq_of_lt hs3,ha,hz,hroot] using hl (s+3) hs3
  exact literal_no_pair1814 (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T h72 h73 h74 h75

#print axioms first228_no_pair1814
end N228ClosingPair1814
