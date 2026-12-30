import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.TenEdges.Core

namespace N228ClosingPrefix856TenEdges
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228ClosingPrefix N76LiteralBridge MovingWall N76CycleLift
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
open N228ClosingPrefix856EightEdges
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Actual incoming phases66..75, separately at roots0,76,152.
The shared moving source and its physical length are retained. -/
theorem first228_prefix856_phase68_source (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::5::6::T) :
    ∃ A, Q ((76*k.val+220)%228)=7::13::18::A := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+218)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hs5 : s+5<228 := by dsimp [s]; omega
  have hs6 : s+6<228 := by dsimp [s]; omega
  have hs7 : s+7<228 := by dsimp [s]; omega
  have hs8 : s+8<228 := by dsimp [s]; omega
  have hs9 : s+9<228 := by dsimp [s]; omega
  have hm0 : s%76=66 := by dsimp [s]; omega
  have hm1 : (s+1)%76=67 := by dsimp [s]; omega
  have hm2 : (s+2)%76=68 := by dsimp [s]; omega
  have hm3 : (s+3)%76=69 := by dsimp [s]; omega
  have hm4 : (s+4)%76=70 := by dsimp [s]; omega
  have hm5 : (s+5)%76=71 := by dsimp [s]; omega
  have hm6 : (s+6)%76=72 := by dsimp [s]; omega
  have hm7 : (s+7)%76=73 := by dsimp [s]; omega
  have hm8 : (s+8)%76=74 := by dsimp [s]; omega
  have hm9 : (s+9)%76=75 := by dsimp [s]; omega
  have ha1 : s+1+1=s+2 := by omega
  have ha2 : s+2+1=s+3 := by omega
  have ha3 : s+3+1=s+4 := by omega
  have ha4 : s+4+1=s+5 := by omega
  have ha5 : s+5+1=s+6 := by omega
  have ha6 : s+6+1=s+7 := by omega
  have ha7 : s+7+1=s+8 := by omega
  have ha8 : s+8+1=s+9 := by omega
  have ha9 : s+9+1=s+10 := by omega
  have hz : (s+10)%228=76*k.val := by dsimp [s]; omega
  have hr2 : (76*k.val+220)%228=s+2 := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have he2 := hl (s+2) hs2
  have he3 := hl (s+3) hs3
  have he4 := hl (s+4) hs4
  have he5 := hl (s+5) hs5
  have he6 := hl (s+6) hs6
  have he7 := hl (s+7) hs7
  have he8 := hl (s+8) hs8
  have he9 := hl (s+9) hs9
  have h66 : Accept f8 (Q s) (Q (s+1)) := by
    simpa only [hm0,table66,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h67 : Accept f1 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table67,Nat.mod_eq_of_lt hs1,ha1,Nat.mod_eq_of_lt hs2] using he1
  have h68 : Accept closing68 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table68,Nat.mod_eq_of_lt hs2,ha2,Nat.mod_eq_of_lt hs3] using he2
  have h69 : Accept f3 (Q (s+3)) (Q (s+4)) := by
    simpa only [hm3,table69,Nat.mod_eq_of_lt hs3,ha3,Nat.mod_eq_of_lt hs4] using he3
  have h70 : Accept closing70 (Q (s+4)) (Q (s+5)) := by
    simpa only [hm4,table70,Nat.mod_eq_of_lt hs4,ha4,Nat.mod_eq_of_lt hs5] using he4
  have h71 : Accept closing71 (Q (s+5)) (Q (s+6)) := by
    simpa only [hm5,table71,Nat.mod_eq_of_lt hs5,ha5,Nat.mod_eq_of_lt hs6] using he5
  have h72 : Accept closing72 (Q (s+6)) (Q (s+7)) := by
    simpa only [hm6,table72,Nat.mod_eq_of_lt hs6,ha6,Nat.mod_eq_of_lt hs7] using he6
  have h73 : Accept f1 (Q (s+7)) (Q (s+8)) := by
    simpa only [hm7,table73,Nat.mod_eq_of_lt hs7,ha7,Nat.mod_eq_of_lt hs8] using he7
  have h74 : Accept closingEven (Q (s+8)) (Q (s+9)) := by
    simpa only [hm8,table74,Nat.mod_eq_of_lt hs8,ha8,Nat.mod_eq_of_lt hs9] using he8
  have h75 : Accept closingOdd (Q (s+9)) (8::5::6::T) := by
    simpa only [hm9,table75,Nat.mod_eq_of_lt hs9,ha9,hz,hroot] using he9
  obtain ⟨A,hA⟩ := literal_ten_closing856_source
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) (Q (s+4)) (Q (s+5))
    (Q (s+6)) (Q (s+7)) (Q (s+8)) (Q (s+9)) T
    h66 h67 h68 h69 h70 h71 h72 h73 h74 h75
  refine ⟨A,?_⟩
  rw [hr2]
  exact hA

#print axioms first228_prefix856_phase68_source
end N228ClosingPrefix856TenEdges
