import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenElevenEarlierResiduals
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLastFifteenTwelveSixBothEnds

/-! Join the C53 head11 full50/52 alternatives to the SAME reflected
44/46/48 history. The phase49 middle word and its tail are canonical.
Their nonempty conclusions follow from actual retained outlets.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseFiftyThreeSeventeenHeadSeventeenCollar
open PhaseFiftyThreeSeventeenEarlierPrefix PhaseFiftyThreeSeventeenPhase49Eight
open PhaseFiftyThreeSeventeenElevenEarlierResiduals
open PhaseFiftyThreeSeventeenLastFifteenFortyFivePredecessor
open PhaseFiftyThreeSeventeenLastFifteenTwelveSixBothEnds
open ReflectedFortyThreeTwelveSixTwelve
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenLastFifteenTwelveSixElevenBothEnds

structure SeventeenElevenOppositeEndsCut
    (Q : Nat → List Nat) (C D E F K R A B X M R45 X47 Y47 Z47 P43 V43 N49 : List Nat) : Prop where
  full44 : ReflectedTwelveSixTwelveData Q M R45 X47 Y47 Z47 P43 V43
  full50_52 : SeventeenElevenEarlierData Q C D E F K R A B X (N49++[2,4])
  wordM : M=N49.reverse++[12,8,7]
  canonical49 : N49=M.reverse.drop 3
  nonempty49 : N49≠[]
  forward49 : exitCarry N49 1=0
  head49 : N49.headD 0=10 ∨ N49.headD 0=14
  tail_cut49 : (N49++[2,4]).tail=N49.tail++[2,4]
  following_forward49 : exitCarry N49.tail 1=0
  following_nonempty49 : N49.tail≠[]

structure SeventeenLastFifteenTwelveSixElevenBothEndsData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (u v r s : Nat) (M A45 X47 Y47 : List Nat) : Prop where
  earlier : SeventeenLastFifteenTwelveSixBothEndsData Q C D E F K R A B
    a f J H last57 last63 P T X d c x U V W z Z
    u v r s M A45 X47 Y47
  complete_cut : ∀ R45 : List Nat, A45=12::6::R45 →
    ∃ Z47 P43 V43 N49 : List Nat,
      SeventeenElevenOppositeEndsCut Q C D E F K R A B X M R45 X47 Y47 Z47 P43 V43 N49

theorem phase53_last_fifteen_twelve_six_eleven_complete_cut
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (u v r s : Nat) (M A45 X47 Y47 : List Nat)
    (h : SeventeenLastFifteenFortyFivePredecessorData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z
      u v r s M A45 X47 Y47)
    (hEleven : C.headD 0=11) :
    SeventeenLastFifteenTwelveSixElevenBothEndsData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z
      u v r s M A45 X47 Y47 := by
  have hBefore := h.earlier.earlier.earlier.earlier
  have hBack := hBefore.earlier.earlier
  have h17 : SeventeenHeadSeventeenData Q C D E F K R A B :=
    hBack.earlier.earlier.earlier
  obtain ⟨X0,S,hLocal⟩ :=
    phase53_head17_eleven_complete_earlier_residuals Q C D E F K R A B h17 hEleven
  have hSameX : X0=X :=
    hLocal.phase49.earlier.canonical51.trans hBack.phase51.canonical51.symm
  have hLocalX : SeventeenElevenEarlierData Q C D E F K R A B X S := by
    simpa only [hSameX] using hLocal
  have hEarlier := phase53_last_fifteen_twelve_six_both_ends
    Q C D E F K R A B a f J H last57 last63 P T X d c x U V W z Z
    u v r s M A45 X47 Y47 h
  have hJoint : ∀ R45 : List Nat, A45=12::6::R45 →
      ∃ Z47 P43 V43 N49 : List Nat,
        SeventeenElevenOppositeEndsCut Q C D E F K R A B X M R45 X47 Y47 Z47 P43 V43 N49 := by
    intro R45 hWord45
    obtain ⟨Z47,P43,V43,N49,h44,hM,hCanonical,h49⟩ := hEarlier.both_ends R45 hWord45
    have hSameS : S=N49++[2,4] := by
      have hh := hLocalX.canonical49
      simpa only [h49,List.drop_succ_cons,List.drop_zero] using hh
    have hCut : SeventeenElevenEarlierData Q C D E F K R A B X (N49++[2,4]) := by
      simpa only [hSameS] using hLocalX
    have hNne : N49≠[] := by
      intro hz
      have hh := hCut.reverse49
      rw [hz] at hh
      change (0:Nat)=1 at hh
      omega
    obtain ⟨n,L,hNWord⟩ := List.exists_cons_of_ne_nil hNne
    have hTailCut : (N49++[2,4]).tail=N49.tail++[2,4] := by
      rw [hNWord]
      rfl
    have hHead : N49.headD 0=10 ∨ N49.headD 0=14 := by
      rcases hCut.rows50 with hTen|hFourteen
      · have hh := congrArg (fun A : List Nat => A.headD 0) hTen.1
        rw [hNWord] at hh
        change n=10 at hh
        exact Or.inl (by simpa only [hNWord,List.headD_cons] using hh)
      · have hh := congrArg (fun A : List Nat => A.headD 0) hFourteen.1
        rw [hNWord] at hh
        change n=14 at hh
        exact Or.inr (by simpa only [hNWord,List.headD_cons] using hh)
    have hPorts := hEarlier.earlier.earlier.twelve_six_first_row R45 hWord45
    have hMReverse : exitCarry M.reverse 1=0 := by
      have hh := hBefore.backward.tail_reverse
      rw [hPorts.2.2] at hh
      exact hh
    have hNForward : exitCarry N49 1=0 := by
      have hh := hMReverse
      rw [hM,List.reverse_append,List.reverse_reverse,exit_append] at hh
      exact hh
    have hDiv : (n+1)/10=1 := by
      have hh : n=10 ∨ n=14 := by
        simpa only [hNWord,List.headD_cons] using hHead
      rcases hh with hn|hn <;> omega
    have hTailForward : exitCarry N49.tail 1=0 := by
      have hh := hNForward
      rw [hNWord] at hh
      change exitCarry L ((n+1)/10)=0 at hh
      rw [hDiv] at hh
      simpa only [hNWord,List.tail_cons] using hh
    have hTailNonempty : N49.tail≠[] := by
      intro hz
      have hh := hTailForward
      rw [hz] at hh
      change (1:Nat)=0 at hh
      omega
    exact ⟨Z47,P43,V43,N49,
      { full44 := h44
        full50_52 := hCut
        wordM := hM
        canonical49 := hCanonical
        nonempty49 := hNne
        forward49 := hNForward
        head49 := hHead
        tail_cut49 := hTailCut
        following_forward49 := hTailForward
        following_nonempty49 := hTailNonempty }⟩
  exact {earlier:=hEarlier,complete_cut:=hJoint}

#print axioms phase53_last_fifteen_twelve_six_eleven_complete_cut
end PhaseFiftyThreeSeventeenLastFifteenTwelveSixElevenBothEnds
end UniformCapLeftTailDynamics
