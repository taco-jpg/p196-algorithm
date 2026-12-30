import P196.ThreeLapSeamCycles.ClosingRootPrefixes.ClosingPair.Core
import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

namespace N228ClosingPrefix
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000

/-- The two original phase checks retain their shared intermediate word. -/
theorem original_closing_head8_second (P Z T : List Nat) (y : Nat)
    (h74 : mwedgeOK 10 (localEdge 74 P Z) = true)
    (h75 : mwedgeOK 10 (localEdge 75 Z (8::y::T)) = true) : 4≤y := by
  apply literal_closing_head8_second P Z T y
  · simpa only [table74] using
      (table_accept_iff_original 74 (by decide) P Z).mpr h74
  · simpa only [table75] using
      (table_accept_iff_original 75 (by decide) Z (8::y::T)).mpr h75

/-- Each independently indexed lap root has second coefficient at least
four when its first coefficient is eight. The first lap uses the actual
226,227-to-0 closing pair; no temporal identity of lap words is assumed. -/
theorem first228_head8_second_ge_four (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) (y : Nat)
    (hroot : Q (76*k.val) = 8::y::T) : 4≤y := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept closingOdd (Q (s+1)) (8::y::T) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz,hroot] using he1
  exact literal_closing_head8_second (Q s) (Q (s+1)) T y h74 h75

/-- The entire prefix-8,3 family is incompatible with the original return,
with arbitrary source width and arbitrary remaining coefficients. -/
theorem first228_no_prefix_eight_three (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [8,3]++T := by
  intro hroot
  have hn := first228_head8_second_ge_four Q h k T 3 hroot
  omega

#print axioms original_closing_head8_second
#print axioms first228_head8_second_ge_four
#print axioms first228_no_prefix_eight_three
end N228ClosingPrefix
