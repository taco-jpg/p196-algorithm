import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_6.Phase73Preimages
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_6.Phase72HighTail

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The same actual two incoming words exclude the high-tail phase74 case. -/
theorem phases72_73_no_prefix10120 (U V T : List Nat)
    (h72 : Accept N228ClosingPrefix856FourEdges.closing72 U V)
    (h73 : Accept f1 V (10::12::0::T)) : False := by
  obtain ⟨A,hV,hcarry⟩ := phase73_prefix10120_preimage V T h73
  apply phase72_no_prefix14159_high U A hcarry
  simpa only [hV] using h72

/-- The actual phase74 source begins with1. All surviving alternatives retain
the same finite suffix and the actual high carry when its third cell is9. -/
theorem literal_closing_prefix86_phase74_head_one (U V W Z T : List Nat)
    (h72 : Accept N228ClosingPrefix856FourEdges.closing72 U V)
    (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (8::6::T)) :
    ∃ b d A, W=1::b::d::A ∧ (b=3 ∨ b=12) ∧
      (d=0 ∨ (b=12 ∧ d=9 ∧ exitCarry A.reverse 1=1)) := by
  obtain ⟨a,b,d,A,hW,ha,hb,hten,hd⟩ :=
    literal_closing_prefix86_earlier_source U V W Z T h72 h73 h74 h75
  have ha1 : a=1 := by
    rcases ha with ha1 | ha10
    · exact ha1
    · rcases hd with hd0 | h9
      · have hb12 : b=12 := hten ha10
        have h73' : Accept f1 V (10::12::0::A) := by
          simpa only [hW,ha10,hb12,hd0] using h73
        exact False.elim (phases72_73_no_prefix10120 U V A h72 h73')
      · exact h9.1
  refine ⟨b,d,A,?_,hb,?_⟩
  · simpa only [ha1] using hW
  · rcases hd with hd0 | ⟨_,hb12,hd9,hcarry⟩
    · exact Or.inl hd0
    · exact Or.inr ⟨hb12,hd9,hcarry⟩

/-- The necessary head restriction applies to every independently indexed
actual lap root without replacing any of the four shared incoming words. -/
theorem first228_prefix86_phase74_head_one (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::6::T) :
    ∃ b d A, Q ((76*k.val+226)%228)=1::b::d::A ∧
      (b=3 ∨ b=12) ∧
      (d=0 ∨ (b=12 ∧ d=9 ∧ exitCarry A.reverse 1=1)) := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+224)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=72 := by dsimp [s]; omega
  have hm1 : (s+1)%76=73 := by dsimp [s]; omega
  have hm2 : (s+2)%76=74 := by dsimp [s]; omega
  have hm3 : (s+3)%76=75 := by dsimp [s]; omega
  have ha1 : s+1+1=s+2 := by omega
  have ha2 : s+2+1=s+3 := by omega
  have ha3 : s+3+1=s+4 := by omega
  have hz : (s+4)%228=76*k.val := by dsimp [s]; omega
  have hr2 : (76*k.val+226)%228=s+2 := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have he2 := hl (s+2) hs2
  have he3 := hl (s+3) hs3
  have h72 : Accept N228ClosingPrefix856FourEdges.closing72 (Q s) (Q (s+1)) := by
    simpa only [hm0,N228ClosingPrefix856FourEdges.table72,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h73 : Accept f1 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,N228ClosingPrefix856FourEdges.table73,Nat.mod_eq_of_lt hs1,ha1,Nat.mod_eq_of_lt hs2] using he1
  have h74 : Accept closingEven (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table74,Nat.mod_eq_of_lt hs2,ha2,Nat.mod_eq_of_lt hs3] using he2
  have h75 : Accept closingOdd (Q (s+3)) (8::6::T) := by
    simpa only [hm3,table75,Nat.mod_eq_of_lt hs3,ha3,hz,hroot] using he3
  obtain ⟨b,d,A,hA,hb,hd⟩ := literal_closing_prefix86_phase74_head_one
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T h72 h73 h74 h75
  refine ⟨b,d,A,?_,hb,hd⟩
  rw [hr2]
  exact hA

#print axioms phases72_73_no_prefix10120
#print axioms literal_closing_prefix86_phase74_head_one
#print axioms first228_prefix86_phase74_head_one
end N228ClosingPrefix86
