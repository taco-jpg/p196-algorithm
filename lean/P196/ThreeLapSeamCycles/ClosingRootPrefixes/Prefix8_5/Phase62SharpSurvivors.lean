import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase62Survivors
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase61FiveExclusions

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Earlier actual edges remove five phase62 triples while preserving the
same phase62 and phase63 words, every remaining nested carry, and the
phase63 carry correlation. The cases are necessary, not existence claims. -/
theorem first228_prefix85_phase62_63_sharp_survivors (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::5::T) :
    ∃ a b c F62 F63, bounded F62 ∧ bounded F63 ∧
      Q ((76*k.val+214)%228)=a::b::c::F62 ∧ exitCarry F62.reverse 1≤1 ∧
      (a=6 ∨ a=15) ∧
      ((Q ((76*k.val+215)%228)=8::10::10::F63 ∧ exitCarry F63.reverse 0=1 ∧
        ((a=15 ∧ b=4 ∧ c=6 ∧ exitCarry (b::c::F62).reverse 1=0 ∧
            exitCarry (c::F62).reverse 1=0) ∨
         (a=6 ∧ b=13 ∧ exitCarry (b::c::F62).reverse 1=1 ∧
            ((c=6 ∧ exitCarry (c::F62).reverse 1=0) ∨
             (c=15 ∧ exitCarry (c::F62).reverse 1=1))))) ∨
       (Q ((76*k.val+215)%228)=8::10::13::F63 ∧ exitCarry F63.reverse 0=0 ∧
        ((a=15 ∧ b=4 ∧ c=9 ∧ exitCarry F62.reverse 1=0 ∧
            exitCarry (b::c::F62).reverse 1=0 ∧ exitCarry (c::F62).reverse 1=0) ∨
         (b=13 ∧ c=18 ∧ exitCarry (b::c::F62).reverse 1=1 ∧
            exitCarry (c::F62).reverse 1=1))) ∨
       (Q ((76*k.val+215)%228)=8::12::13::F63 ∧ exitCarry F63.reverse 0=1 ∧
        ((a=15 ∧ b=6 ∧ c=7 ∧ exitCarry (b::c::F62).reverse 1=0 ∧
            exitCarry (c::F62).reverse 1=0) ∨
         (b=15 ∧ exitCarry (b::c::F62).reverse 1=1 ∧
            ((c=7 ∧ exitCarry (c::F62).reverse 1=0) ∨
             (c=16 ∧ exitCarry (c::F62).reverse 1=1)))))) := by
  obtain ⟨a,b,c,F62,F63,b62,b63,hQ,hcarry62,ha,hcases⟩ :=
    first228_prefix85_phase62_63_survivors Q h k T hroot
  have hnot : ¬(a=15 ∧ ((b=4 ∧ c=15) ∨ (b=4 ∧ c=18) ∨
      (b=13 ∧ c=6) ∨ (b=13 ∧ c=15) ∨ (b=6 ∧ c=16))) := by
    rintro ⟨rfl,hbad⟩
    exact first228_no_phase62_five_triples Q h k F62 b c hbad hQ
  rcases hcases with ⟨h63,hc63,hp,hthird⟩ | ⟨h63,hc63,hp,hthird⟩ |
    ⟨h63,hc63,hp,hthird⟩
  · exact ⟨a,b,c,F62,F63,b62,b63,hQ,hcarry62,ha,
      Or.inl ⟨h63,hc63,by omega⟩⟩
  · exact ⟨a,b,c,F62,F63,b62,b63,hQ,hcarry62,ha,
      Or.inr (Or.inl ⟨h63,hc63,by omega⟩)⟩
  · exact ⟨a,b,c,F62,F63,b62,b63,hQ,hcarry62,ha,
      Or.inr (Or.inr ⟨h63,hc63,by omega⟩)⟩

#print axioms first228_prefix85_phase62_63_sharp_survivors
end N228ClosingPrefix85
