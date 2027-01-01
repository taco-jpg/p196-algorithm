import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveForced
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveFortyFiveHeads
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortySixInnerWord

/-! An unconditional assembly of the surviving head12 branch. The complete
upstream preimage, both terminal equations, all downstream words and their
actual port correlations remain present. No new exclusion is assumed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveSources PhaseThirtyThreeTwelvePreimage
open PhaseThirtyThreeTwelveTerminalSources PhaseThirtyThreeTwelveFortyFiveHeads
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseFortySixFiftyComplete PhaseFortySixInnerWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThreeTwelveCoupledTrace

abbrev SourceLateCoupling (Q : Nat → List Nat) : Prop :=
  ((Q 33).tail.headD 0=9 ∧ (Q 35).tail.headD 0=5 ∧
    ((Q 37).tail.headD 0=6 ∨ (Q 37).tail.headD 0=7) ∧
    exitCarry (Q 39).tail.reverse 1=0 ∧ exitCarry (Q 40).reverse 1=0) ∨
  (((Q 33).tail.headD 0=10 ∨ (Q 33).tail.headD 0=14) ∧
    (Q 35).tail.headD 0=6 ∧
    ((Q 37).tail.headD 0=8 ∨ (Q 37).tail.headD 0=9) ∧
    exitCarry (Q 39).tail.reverse 1=1 ∧ exitCarry (Q 40).reverse 1=1)

private theorem coupled_scalar
    (b c u s q w a k d qd x f y qy : Nat)
    (hsource : SourceRows b c u s q)
    (hlate : TwelveLateRows w a k d qd x f y qy)
    (hk : k=s-5) (hqd : qd=s-5) :
    (b=9 ∧ s=5 ∧ (w=6 ∨ w=7) ∧ k=0 ∧ qd=0) ∨
    ((b=10 ∨ b=14) ∧ s=6 ∧ (w=8 ∨ w=9) ∧ k=1 ∧ qd=1) := by
  rcases hsource with ⟨hb,_,_,hs,_⟩|⟨hb,_,_,hs,_⟩|⟨hb,_,_,hs,_⟩
  all_goals
    rcases hlate with
      ⟨hw,_,hkrow,_⟩|⟨hw,_,hkrow,_⟩|⟨hw,_,hkrow,_⟩|⟨hw,_,hkrow,_⟩
    all_goals omega

/-- The second cell and the later ports come from the same actual Q words.
The existing terminal witness is unpacked once; no new tail is selected. -/
theorem terminal_and_late_source_coupling
    (Q : Nat → List Nat)
    (hterminal : Phase33TwelveTerminalTrace Q) (hlate : TwelveLateTrace Q) :
    SourceLateCoupling Q := by
  obtain ⟨T,h33,hT,hTr,hTf,hterms⟩ := hterminal
  obtain ⟨b,K,u,L,s,J,V,hTb,hK,hKne,hLword,hL,h34,h35,hJ,hJne,
    hrows,hrest⟩ := hterms
  have hb : (Q 33).tail.headD 0=b := by
    simp only [h33,hTb,List.tail_cons,List.headD_cons]
  have hs : (Q 35).tail.headD 0=s := by
    simp only [h35,List.tail_cons,List.headD_cons]
  obtain ⟨hVout,hfour,h43,h43carry,h44,h44carry,h43word,h44word,
    hk,hqd,hf,hqy⟩ := hlate
  have hk' : exitCarry (Q 39).tail.reverse 1=s-5 := by
    simpa only [hs] using hk
  have hqd' : exitCarry (Q 40).reverse 1=s-5 := by
    simpa only [hs] using hqd
  have hp := coupled_scalar b (exitCarry K.reverse 1) u s
    (exitCarry (u::L).reverse 1) ((Q 37).tail.headD 0) ((Q 39).headD 0)
    (exitCarry (Q 39).tail.reverse 1) ((Q 40).headD 0)
    (exitCarry (Q 40).reverse 1) ((Q 41).headD 0)
    (exitCarry (Q 41).tail.reverse 1) ((Q 42).headD 0)
    (exitCarry (Q 42).reverse 0) hrows hfour hk' hqd'
  simpa only [SourceLateCoupling,hb,hs] using hp

abbrev Head12CompleteTrace (Q : Nat → List Nat) : Prop :=
  (Q 33).headD 0=12 ∧
    PhaseThirtyOneThirtyEightTrace Q ∧
    PhaseThirtySevenFortyTerminalTrace Q ∧ FortyHeadTrace Q ∧
    FortyOneFortyFiveTrace Q ∧ FortySixFiftyTrace Q ∧ FortySixInnerTrace Q ∧
    Phase33TwelvePreimageTrace Q ∧ Phase33TwelveTerminalTrace Q ∧
    TwelveLateTrace Q ∧ SourceLateCoupling Q

/-- Head12 is obtained from the two accepted exclusions. Every complete
trace is retained, including all original terminal and carry constraints. -/
theorem returning_phase33_head12_complete_coupling
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q := by
  have hforce := returning_phase33_twelve_state Q h
  have h12 : (Q 33).headD 0=12 := hforce.2.1
  have hterminal := returning_phase33_twelve_terminal_sources Q h h12
  have hlate := returning_phase33_twelve_heads_through_fortyfive Q h h12
  have hfull := returning_phase46_inner_word Q h
  have hcoupled := terminal_and_late_source_coupling Q
    hterminal.2.2 hlate.2.2.2.2.2
  exact ⟨h12,hfull.1,hfull.2.1,hfull.2.2.1,hfull.2.2.2.1,
    hfull.2.2.2.2.1,hfull.2.2.2.2.2,hlate.2.2.2.2.1,
    hterminal.2.2,hlate.2.2.2.2.2,hcoupled⟩

/-- This actual second-cell implication prevents a local terminal control
from silently discarding the stronger downstream port requirements. -/
theorem returning_phase33_second_nine_late_reverse_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h9 : (Q 33).tail.headD 0=9) :
    exitCarry (Q 39).tail.reverse 1=0 ∧ exitCarry (Q 40).reverse 1=0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hc⟩ :=
    returning_phase33_head12_complete_coupling Q h
  rcases hc with ⟨_,_,_,hk,hqd⟩|⟨hb,_,_,_,_⟩
  · exact ⟨hk,hqd⟩
  · rcases hb with hb10|hb14 <;> omega

#print axioms terminal_and_late_source_coupling
#print axioms returning_phase33_head12_complete_coupling
#print axioms returning_phase33_second_nine_late_reverse_zero
end PhaseThirtyThreeTwelveCoupledTrace
end UniformCapLeftTailDynamics
