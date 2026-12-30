import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase65Sources
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase64Exclusion

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- The actual phase64 exclusion removes the fourth correlated phase65/66
alternative while retaining every shared word and physical suffix carry. -/
theorem first228_prefix85_phase65_66_three_cases (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::5::T) :
    ∃ F65 F66 F67, bounded F65 ∧ bounded F66 ∧ bounded F67 ∧
      Q ((76*k.val+219)%228)=13::6::9::F67 ∧ exitCarry F67.reverse 0=0 ∧
      ((Q ((76*k.val+218)%228)=5::1::8::F66 ∧
        Q ((76*k.val+217)%228)=12::10::3::F65 ∧ exitCarry F65.reverse 0=1) ∨
       (Q ((76*k.val+218)%228)=5::1::17::F66 ∧
        Q ((76*k.val+217)%228)=12::10::8::F65 ∧ exitCarry F65.reverse 0=0) ∨
       (Q ((76*k.val+218)%228)=5::10::8::F66 ∧
        Q ((76*k.val+217)%228)=12::14::13::F65 ∧ exitCarry F65.reverse 0=1)) := by
  obtain ⟨F65,F66,F67,b65,b66,b67,h67,hcarry67,hcases⟩ :=
    first228_prefix85_phase65_66_triples Q h k T hroot
  refine ⟨F65,F66,F67,b65,b66,b67,h67,hcarry67,?_⟩
  rcases hcases with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)
  · exact False.elim (first228_no_phase65_prefix121418 Q h k F65 h4.2.1)

/-- A leading8,5 root cannot have actual phase66 prefix5,10,17,
with no restriction on the remaining finite word. -/
theorem first228_prefix85_no_phase66_prefix51017 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T U : List Nat)
    (hroot : Q (76*k.val)=8::5::T)
    (h66 : Q ((76*k.val+218)%228)=5::10::17::U) : False := by
  obtain ⟨F65,F66,F67,b65,b66,b67,h67,hcarry67,hcases⟩ :=
    first228_prefix85_phase65_66_three_cases Q h k T hroot
  rcases hcases with h1 | h2 | h3
  · have hc := h1.1
    simp [h66] at hc
  · have hc := h2.1
    simp [h66] at hc
  · have hc := h3.1
    simp [h66] at hc

#print axioms first228_prefix85_phase65_66_three_cases
#print axioms first228_prefix85_no_phase66_prefix51017
end N228ClosingPrefix85
