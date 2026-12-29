import P196.N228ClosingPrefix85.Phase56Pair6
import P196.N228ClosingPrefix85.Phase55NoHeadOne
import P196.N228ClosingPrefix85.Phase55EvenHeadDominance

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Four earlier complete edges remove head1 and the two high-second
alternatives from the phase56 inverse. The exact finite suffix and its
terminal5 window remain attached to the same original phase56 word. -/
theorem first228_phase57_prefix6_pair_sources_refined
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (G : List Nat) (c : Nat) (hc : c=4 ∨ c=8)
    (h57 : Q ((76*k.val+209)%228)=6::c::G) :
    ∃ d H, Q ((76*k.val+208)%228)=10::d::H ∧ bounded H ∧
      ((c=4 ∧ d=3) ∨ (c=8 ∧ d=7)) ∧
      G.length=H.length ∧ G≠[] ∧
      G++[5]=window H 0 0 [4+exitCarry H 0]
        [(d+exitCarry H.reverse 0)%10] [] := by
  obtain ⟨a,d,H,h56,bH,ha,hcd,hlen,hne,htail⟩ :=
    first228_phase57_prefix6_pair_sources Q h k G c hc h57
  have ha10 : a=10 := by
    rcases ha with ha1|ha10
    · exfalso
      apply first228_phase56_no_head_one Q h k (d::H)
      simpa only [ha1] using h56
    · exact ha10
  have h56' : Q ((76*k.val+208)%228)=10::d::H := by
    simpa only [ha10] using h56
  have hdle : d≤10 :=
    first228_phase56_even_head_second_le_head Q h k H 10 d (by decide) h56'
  have hcases : (c=4 ∧ d=3) ∨ (c=8 ∧ d=7) := by omega
  have hd0 : d/10=0 := by omega
  have htail' : G++[5]=window H 0 0 [4+exitCarry H 0]
      [(d+exitCarry H.reverse 0)%10] [] := by
    simpa only [hd0] using htail
  exact ⟨d,H,h56',bH,hcases,hlen,hne,htail'⟩

/-- A phase59 prefix9,11 has only these two correlated three-source
families. The original words, both phase57 tail carries, and the complete
phase56 finite-suffix window are retained; the three laps stay independent. -/
theorem first228_phase59_prefix911_two_cases
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    ∃ b c d F G H, bounded F ∧ bounded G ∧ bounded H ∧
      Q ((76*k.val+210)%228)=12::b::F ∧
      Q ((76*k.val+209)%228)=6::c::G ∧
      Q ((76*k.val+208)%228)=10::d::H ∧
      exitCarry G 0=0 ∧ F=aligned G 0 0 ∧
      ((b=8 ∧ c=4 ∧ d=3 ∧ exitCarry G.reverse 0=0) ∨
       (b=17 ∧ c=8 ∧ d=7 ∧ exitCarry G.reverse 0=1)) ∧
      G.length=H.length ∧ G≠[] ∧
      G++[5]=window H 0 0 [4+exitCarry H 0]
        [(d+exitCarry H.reverse 0)%10] [] := by
  obtain ⟨b,c,F,G,a,d,H,bF,bG,bH,h58,h57,h56,hlo,hF,hbc,
      ha,hcd,hlen,hne,htail⟩ :=
    first228_phase59_prefix911_three_sources Q h k T h59
  have ha10 : a=10 := by
    rcases ha with ha1|ha10
    · exfalso
      apply first228_phase56_no_head_one Q h k (d::H)
      simpa only [ha1] using h56
    · exact ha10
  have h56' : Q ((76*k.val+208)%228)=10::d::H := by
    simpa only [ha10] using h56
  have hdle : d≤10 :=
    first228_phase56_even_head_second_le_head Q h k H 10 d (by decide) h56'
  have hcases :
      (b=8 ∧ c=4 ∧ d=3 ∧ exitCarry G.reverse 0=0) ∨
      (b=17 ∧ c=8 ∧ d=7 ∧ exitCarry G.reverse 0=1) := by
    rcases hbc with ⟨hb8,hc4,hr0⟩|⟨hb17,hc8,hr1⟩
    · exact Or.inl ⟨hb8,hc4,by omega,hr0⟩
    · exact Or.inr ⟨hb17,hc8,by omega,hr1⟩
  have hd0 : d/10=0 := by omega
  have htail' : G++[5]=window H 0 0 [4+exitCarry H 0]
      [(d+exitCarry H.reverse 0)%10] [] := by
    simpa only [hd0] using htail
  exact ⟨b,c,d,F,G,H,bF,bG,bH,h58,h57,h56',hlo,hF,hcases,hlen,hne,htail'⟩

#print axioms first228_phase57_prefix6_pair_sources_refined
#print axioms first228_phase59_prefix911_two_cases
end N228ClosingPrefix85
