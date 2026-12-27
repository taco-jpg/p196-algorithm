import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourFifthEighteenPreimages
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelvePreimage

/-! Join the selected actual Q33 prefix to the complete accepted phase32
preimage. The original producer, terminal16 cut and both true inlet rows
are retained. No phase12 premise or replacement suffix is introduced. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelveSources PhaseThirtyThreeTwelveCoupledTrace
open PhaseThirtyThreeTwelvePreimage
open PhaseThirtyFourThirtySixCommonSources PhaseThirtyFourThirtySixFifthEighteen
open PhaseThirtyFourFifthEighteenPreimages
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFourFifthEighteenEarlierSources

abbrev FifthEighteenPhase32Trace (Q : Nat → List Nat) : Prop :=
  ∃ (a c x u : Nat) (S L B : List Nat),
    Q 31=a::x::S ∧ Q 32=(8+9*c)::u::L ∧ Q 33=12::9::10::B ∧
    bounded S ∧ S≠[] ∧ bounded L ∧ L≠[] ∧ bounded B ∧
    ((a=4 ∧ c=0) ∨ (a=8 ∧ c=1)) ∧
    x/10=c ∧ L=aligned S c 0 ∧ exitCarry S c=0 ∧
    ((x=10*c ∧ exitCarry S.reverse 0=1 ∧ u=1 ∧
        exitCarry (u::L).reverse 0=0) ∨
     (x=5+10*c ∧ exitCarry S.reverse 0=0 ∧ u=10 ∧
        exitCarry (u::L).reverse 0=1)) ∧
    (u+c)/10=exitCarry (u::L).reverse 0 ∧
    phase32AfterSecond L u (exitCarry (u::L).reverse 0)=(10::B)++[16] ∧
    S.length=(10::B).length ∧ L.length=(10::B).length ∧
    TwelvePreimageTail a c (x::S) (Q 32) 9 (10::B)

theorem phase33_ten_tail_preimage_sources
    (Q : Nat → List Nat) (B : List Nat) (hB : bounded B)
    (h33word : Q 33=12::9::10::B)
    (hTrace : Phase33TwelvePreimageTrace Q) :
    Phase33TwelvePreimageTrace Q ∧ FifthEighteenPhase32Trace Q := by
  have hKeep := hTrace
  obtain ⟨T,h33,hT,hTr,hTf,hSuffix,b,K,hTb,hK,hKne,
    a,c,R,h31,hc,hac,hPre⟩ := hTrace
  have hOutput : b::K=9::10::B := by
    simpa only [hTb,List.tail_cons] using
      congrArg List.tail (h33.symm.trans h33word)
  have hb9 : b=9 := (List.cons.inj hOutput).1
  have hKword : K=10::B := (List.cons.inj hOutput).2
  have hPreKeep : TwelvePreimageTail a c R (Q 32) 9 (10::B) := by
    simpa only [hb9,hKword] using hPre
  obtain ⟨x,S,u,L,hRword,hS,hSne,hxc,hLword,hL,hLne,h32,
    hSf,hRows,hUquot,h32cut,hSK,hLK⟩ := hPre
  have hRows9 : PreimageRows c x (exitCarry S.reverse 0) u
      (exitCarry (u::L).reverse 0) 9 := by
    simpa only [hb9] using hRows
  have hSelected :
      (x=10*c ∧ exitCarry S.reverse 0=1 ∧ u=1 ∧
        exitCarry (u::L).reverse 0=0) ∨
      (x=5+10*c ∧ exitCarry S.reverse 0=0 ∧ u=10 ∧
        exitCarry (u::L).reverse 0=1) := by
    rcases hRows9 with h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inl ⟨h1.1,h1.2.1,h1.2.2.1,h1.2.2.2.1⟩
    · exact False.elim ((by decide : ¬(9:Nat)=10) h2.2.2.2.2)
    · exact False.elim ((by decide : ¬(9:Nat)=14) h3.2.2.2.2)
    · exact Or.inr ⟨h4.1,h4.2.1,h4.2.2.1,h4.2.2.2.1⟩
    · exact False.elim ((by decide : ¬(9:Nat)=10) h5.2.2.2.2)
    · exact False.elim ((by decide : ¬(9:Nat)=14) h6.2.2.2.2)
  refine ⟨hKeep,a,c,x,u,S,L,B,?_,h32,h33word,hS,hSne,hL,hLne,hB,
    hac,hxc,hLword,hSf,hSelected,hUquot,?_,?_,?_,?_⟩
  · simpa only [hRword] using h31
  · simpa only [hKword] using h32cut
  · simpa only [hKword] using hSK
  · simpa only [hKword] using hLK
  · simpa only [hRword] using hPreKeep

theorem returning_phase37_selected_fifth_eighteen_earlier_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (D : List Nat) (t : Nat) (ht : t=12 ∨ t=14 ∨ t=16)
    (h37prefix : Q 37=8::6::6::8::12::t::D) :
    (
((Head12CompleteTrace Q ∧ Phase37CommonOpeningTrace Q (t::D)) ∧
      Phase37FifthEighteenTrace Q D t ∧ Phase35FifthEighteenWord Q) ∧
      FifthEighteenPreimageTrace Q D t
    ) ∧ FifthEighteenPhase32Trace Q := by
  have hPrior := returning_phase37_selected_fifth_eighteen_preimages
    Q h D t ht h37prefix
  have hHead : Head12CompleteTrace Q := hPrior.1.1.1
  have hPre : Phase33TwelvePreimageTrace Q := hHead.2.2.2.2.2.2.2.1
  have hFields := hPrior.2
  obtain ⟨B,M,E,h33,h34,h35,h36,hB,hM,hE,hEne,
    hBf,hBr,hMword,hMr,hEf,hEr,hCut34,hCut36⟩ := hFields
  exact ⟨hPrior,(phase33_ten_tail_preimage_sources Q B hB h33 hPre).2⟩

#print axioms phase33_ten_tail_preimage_sources
#print axioms returning_phase37_selected_fifth_eighteen_earlier_sources

end PhaseThirtyFourFifthEighteenEarlierSources
end UniformCapLeftTailDynamics
