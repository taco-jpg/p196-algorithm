import P196.ThreeLapSeamCycles.ReturningRootPairs.OpeningHeads
import P196.ThreeLapSeamCycles.ReturningRootPairs.SharpClosing
import P196.ThreeLapSeamCycles.ReturningRootPairs.SharpOpening
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.ClosingPair.First228

namespace N228ReturningRootPairs
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228ClosingPrefix N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem actual_closing_pair (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    ∃ P Z, Accept closingEven P Z ∧ Accept closingOdd Z (Q (76*k.val)) := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  refine ⟨Q s,Q (s+1),?_,?_⟩
  · simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  · have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz] using he1

/-- The actual preceding two edges bound the second coefficient of a
head17 root. The third cell is explicit, and the remaining tail arbitrary. -/
theorem first228_head17_second_le_fifteen (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (y z : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=17::y::z::T) : y≤15 := by
  obtain ⟨P,Z,h74,h75⟩ := actual_closing_pair Q h k
  rw [hroot] at h75
  exact literal_closing_head17_second P Z T y z h74 h75

/-- The actual preceding two edges bound the second coefficient of a
head18 root. The three lap roots remain independently indexed. -/
theorem first228_head18_second_ge_fourteen (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (y z : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=18::y::z::T) : 14≤y := by
  obtain ⟨P,Z,h74,h75⟩ := actual_closing_pair Q h k
  rw [hroot] at h75
  exact literal_closing_head18_second P Z T y z h74 h75

def rootPairs : List (List Nat) :=
  [[8,4],[8,5],[8,6],[8,7],[8,8],[8,9],[8,12],[8,13],[8,14],[8,15],[8,16],[8,17],[8,18],
   [17,3],[17,4],[17,5],[17,6],[17,7],[17,8],[17,12],[17,13],[17,14],[17,15],
   [18,14],[18,16],[18,17],[18,18]]

/-- A root of width at least3 has one of these27 leading pairs. This is
only a necessary condition for the original complete228-edge return. -/
theorem first228_root_pairs (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (a b c : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=a::b::c::T) : [a,b]∈rootPairs := by
  have ha := OpeningHeads.first228_root_head Q h k a (b::c::T) hroot
  have hbad := SharpOpening.first228_not_bad Q h k a b (c::T) hroot
  have hl := (literal_first228_iff_original Q).mpr h
  have ht : 76*k.val<228 := by omega
  have hb : b≤18 := (hl (76*k.val) ht).1 b (by
    rw [Nat.mod_eq_of_lt ht,hroot]
    simp)
  rcases ha with ha|ha|ha
  · subst a
    have h4 := first228_head8_second_ge_four Q h k (c::T) b hroot
    simp [SharpOpening.bad0] at hbad
    simp [rootPairs]
    omega
  · subst a
    have h15 := first228_head17_second_le_fifteen Q h k b c T hroot
    simp [SharpOpening.bad0] at hbad
    simp [rootPairs]
    omega
  · subst a
    have h14 := first228_head18_second_ge_fourteen Q h k b c T hroot
    simp [SharpOpening.bad0] at hbad
    simp [rootPairs]
    omega

theorem rootPairs_length : rootPairs.length=27 := by decide +kernel

#print axioms first228_head17_second_le_fifteen
#print axioms first228_head18_second_ge_fourteen
#print axioms first228_root_pairs
end N228ReturningRootPairs
