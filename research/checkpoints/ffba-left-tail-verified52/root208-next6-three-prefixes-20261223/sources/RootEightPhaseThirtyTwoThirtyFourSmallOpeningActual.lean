import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoThirtyFourThreeSevenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFourCellSources

/-! The phase32/34 selection on the actual Head12/FourCell words.
Both whole parents are retained, with the identical Q33 suffix. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseThirtyThreeTwelveCoupledTrace
open PhaseThirtyFiveOnePullback PhaseThirtyFourThirtySixFourCellSources
open PhaseThirtyTwoThirtyFourThreeSevenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyTwoThirtyFourSmallOpeningActual

theorem phase33_nine_complete_preimage
    (Q : Nat → List Nat) (K : List Nat)
    (hPre : Phase33TwelvePreimageTrace Q) (h33 : Q 33=12::9::K) :
    Phase33TwelvePreimageTrace Q ∧
      ∃ u i L, bounded L ∧ L≠[] ∧
        ((u=1 ∧ i=0) ∨ (u=10 ∧ i=1)) ∧
        phase32AfterSecond L u i=K++[16] := by
  refine ⟨hPre,?_⟩
  obtain ⟨T,hQ33,hT,hTr,hTf,hSuffix,b,K0,hTword,hK0,hK0ne,
    a,c,R,hQ31,hc,hac,hTail⟩ := hPre
  have hJoin : (12::b::K0 : List Nat)=12::9::K := by
    calc
      12::b::K0=Q 33 := by rw [←hTword,←hQ33]
      _=12::9::K := h33
  have hSame := List.cons.inj (List.cons.inj hJoin).2
  have hb9 : b=9 := hSame.1
  have hKsame : K0=K := hSame.2
  obtain ⟨x,S,u,L,hRword,hS,hSne,hxc,hLword,hL,hLne,hUword,
    hSf,hRows,hquot,h32,hLenS,hLenL⟩ := hTail
  have hRows9 : PreimageRows c x (exitCarry S.reverse 0) u
      (exitCarry (u::L).reverse 0) 9 := by
    simpa only [hb9] using hRows
  have hui : (u=1 ∧ exitCarry (u::L).reverse 0=0) ∨
      (u=10 ∧ exitCarry (u::L).reverse 0=1) := by
    rcases hRows9 with ⟨_,_,hu,hi,_⟩ | ⟨_,_,_,_,hbad⟩ |
      ⟨_,_,_,_,hbad⟩ | ⟨_,_,hu,hi,_⟩ |
      ⟨_,_,_,_,hbad⟩ | ⟨_,_,_,_,hbad⟩
    · exact Or.inl ⟨hu,hi⟩
    · omega
    · omega
    · exact Or.inr ⟨hu,hi⟩
    · omega
    · omega
  exact ⟨u,exitCarry (u::L).reverse 0,L,hL,hLne,hui,
    by simpa only [hKsame] using h32⟩

abbrev SmallPhase34Actual (Q : Nat → List Nat) (a : Nat) (B : List Nat) : Prop :=
  ∃ u i L S G,
    bounded L ∧ L≠[] ∧ ((u=1 ∧ i=0) ∨ (u=10 ∧ i=1)) ∧
    Q 33=12::9::10::18::S ∧ Q 34=5::0::2::18::G ∧
    Q 35=7::5::2::11::a::B ∧
    bounded S ∧ S≠[] ∧ bounded G ∧ G≠[] ∧
    exitCarry S 1=1 ∧ exitCarry S.reverse 1=1 ∧
    G=N152CarrySeparation.NeutralRunInverse.aligned S 1 1 ∧
    phase32AfterSecond L u i=(10::18::S)++[16] ∧
    phase34AfterCell 2 (18::G)=(11::a::B)++[10] ∧
    phase34AfterCell 18 G=(a::B)++[10]

theorem phase37_four_cell_small_preimages
    (Q : Nat → List Nat) (T : List Nat) (a : Nat) (B : List Nat)
    (hCoupled : Head12CompleteTrace Q)
    (hFour : Phase37FourCellOpeningTrace Q T)
    (h35 : Q 35=7::5::2::11::a::B) (ha : a≤16) :
    Head12CompleteTrace Q ∧ Phase37FourCellOpeningTrace Q T ∧
      SmallPhase34Actual Q a B := by
  refine ⟨hCoupled,hFour,?_⟩
  have hSaved := hCoupled
  obtain ⟨_,_,_,_,_,_,_,hPre,_,_,_⟩ := hSaved
  obtain ⟨K,L4,J,h33,h34,h35old,h37,hRaw⟩ := hFour
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,b,m,C,M,A,G4,
    hKword,hLword,hJword,hC,hM,hA,hAne,hMword,hCf,hArms,
    hAf,hAr,h34cut,hUword,hG4word,hG4,hG4ne,h36cut⟩ := hRaw
  have hAword : A=a::B := by
    have hh := congrArg (fun Z : List Nat => Z.tail.tail.tail.tail)
      (h35old.symm.trans h35)
    simpa only [hJword,List.tail_cons] using hh
  obtain ⟨hSavedPre,u,i,L,hL,hLne,hui,h32⟩ :=
    phase33_nine_complete_preimage Q K hPre h33
  have h32actual : phase32AfterSecond L u i=(b::C)++[16] := by
    simpa only [hKword] using h32
  have h34actual : phase34AfterCell m M=(11::a::B)++[10] := by
    simpa only [hAword] using h34cut
  have hRows : (b=10 ∧ m=2 ∧ exitCarry C.reverse 1=1) ∨
      (b=15 ∧ m=11 ∧ exitCarry C.reverse 1=0) := by
    rcases hArms with hh | hh
    · exact Or.inl ⟨hh.1,hh.2.1,hh.2.2.1⟩
    · exact Or.inr ⟨hh.1,hh.2.1,hh.2.2.1⟩
  obtain ⟨hKeep32,hKeep34,hb10,hm2,hCr,S,G,hCshape,hMshape,
    hS,hG,hSne,hGne,hSr,hGword,hLast34⟩ :=
    phase32_phase34_small_opening_sources C M B L b m a u i
      hC hM hL hLne hMword hRows hui h32actual h34actual ha
  have h33actual : Q 33=12::9::10::18::S := by
    rw [h33,hKword,hb10,hCshape]
  have h34word : Q 34=5::0::2::18::G := by
    rw [h34,hLword,hm2,hMshape]
  have hSf : exitCarry S 1=1 := by
    simpa only [hCshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hCf
  have h32final : phase32AfterSecond L u i=(10::18::S)++[16] := by
    simpa only [hb10,hCshape] using hKeep32
  have h34final : phase34AfterCell 2 (18::G)=(11::a::B)++[10] := by
    simpa only [hm2,hMshape] using hKeep34
  exact ⟨u,i,L,S,G,hL,hLne,hui,h33actual,h34word,h35,
    hS,hSne,hG,hGne,hSf,hSr,hGword,h32final,h34final,hLast34⟩

#print axioms phase33_nine_complete_preimage
#print axioms phase37_four_cell_small_preimages

end PhaseThirtyTwoThirtyFourSmallOpeningActual
end UniformCapLeftTailDynamics
