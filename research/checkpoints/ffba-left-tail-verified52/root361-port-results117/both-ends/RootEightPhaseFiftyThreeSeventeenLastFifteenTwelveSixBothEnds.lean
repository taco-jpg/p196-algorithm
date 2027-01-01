import P196.UniformCapLeftTailDynamics.RootEightReflectedFortyThreeTwelveSixTwelve
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLastFifteenTwelveSixEarlier
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Twelve

/-! SAME-Q attachment of the public phase49 left prefix to the retained
last15 reflected44/46/48 history. The complete earlier records remain.
The new opposite-end cut is canonical; its tail may be empty.
No original caller guard is added. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open ReflectedFortyNineFourPredecessor ReflectedFortyThreeTwelveSixTwelve
open PhaseFiftyThreeSeventeenEarlierPrefix PhaseFiftyThreeSeventeenPhase49Eight
open PhaseFiftyThreeSeventeenPhase49Twelve
open PhaseFiftyThreeSeventeenLastFifteenFortyFivePredecessor
open PhaseFiftyThreeSeventeenLastFifteenTwelveSixEarlier
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenLastFifteenTwelveSixBothEnds

private theorem two_ended_word (M S : List Nat)
    (h : M.reverse++[2,4]=7::8::12::S) :
    ∃ N, M=N.reverse++[12,8,7] ∧ N=M.reverse.drop 3 ∧
      S=N++[2,4] := by
  cases hW : M.reverse with
  | nil =>
    have hNil : ([] : List Nat)++[2,4]=7::8::12::S := by
      simpa only [hW] using h
    have hh := congrArg (fun L : List Nat => L.headD 0) hNil
    change (2:Nat)=7 at hh
    omega
  | cons m L =>
    have hFull : (m::L)++[2,4]=7::8::12::S := by
      simpa only [hW] using h
    have hm : m=7 := (List.cons.inj hFull).1
    have hL : L++[2,4]=8::12::S := (List.cons.inj hFull).2
    cases L with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.headD 0) hL
      change (2:Nat)=8 at hh
      omega
    | cons n U =>
      have hn : n=8 := (List.cons.inj hL).1
      have hU : U++[2,4]=12::S := (List.cons.inj hL).2
      cases U with
      | nil =>
        have hh := congrArg (fun W : List Nat => W.headD 0) hU
        change (2:Nat)=12 at hh
        omega
      | cons k N =>
        have hk : k=12 := (List.cons.inj hU).1
        have hS : S=N++[2,4] := (List.cons.inj hU).2.symm
        have hReverse : M.reverse=7::8::12::N := by
          simpa only [hm,hn,hk] using hW
        have hM : M=N.reverse++[12,8,7] := by
          have hh := congrArg List.reverse hReverse
          simpa only [List.reverse_reverse,List.reverse_cons,
            List.append_assoc,List.cons_append,List.nil_append] using hh
        have hCut : N=M.reverse.drop 3 := by
          simp only [hReverse,List.drop_succ_cons,List.drop_zero]
        exact ⟨N,hM,hCut,hS⟩

structure SeventeenLastFifteenTwelveSixBothEndsData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (u v r s : Nat) (M A45 X47 Y47 : List Nat) : Prop where
  earlier : SeventeenLastFifteenTwelveSixEarlierData Q C D E F K R A B
    a f J H last57 last63 P T X d c x U V W z Z
    u v r s M A45 X47 Y47
  phase49_left : SeventeenPhase49EightData Q C X
  word49_twelve : ∃ S : List Nat, Q 49=7::8::12::S
  both_ends : ∀ R45 : List Nat, A45=12::6::R45 →
    ∃ Z47 P43 V43 N49 : List Nat,
      ReflectedTwelveSixTwelveData Q M R45 X47 Y47 Z47 P43 V43 ∧
      M=N49.reverse++[12,8,7] ∧ N49=M.reverse.drop 3 ∧
      Q 49=7::8::12::(N49++[2,4])

theorem phase53_last_fifteen_twelve_six_both_ends
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (u v r s : Nat) (M A45 X47 Y47 : List Nat)
    (h : SeventeenLastFifteenFortyFivePredecessorData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z
      u v r s M A45 X47 Y47) :
    SeventeenLastFifteenTwelveSixBothEndsData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z
      u v r s M A45 X47 Y47 := by
  have hBefore := h.earlier.earlier.earlier.earlier
  have hPrefix : SeventeenPhase51PrefixData Q C X :=
    hBefore.earlier.earlier.phase51
  have hLeft := phase51_prefix_forces_phase49_eight Q C X hPrefix
  obtain ⟨S,h49⟩ := phase49_twelve_from_complete_prefix Q C X hLeft
  have hEarlier := phase53_last_fifteen_twelve_six_reflected43_four
    Q C D E F K R A B a f J H last57 last63 P T X d c x U V W z Z
    u v r s M A45 X47 Y47 h
  have hJoint : ∀ R45 : List Nat, A45=12::6::R45 →
      ∃ Z47 P43 V43 N49 : List Nat,
        ReflectedTwelveSixTwelveData Q M R45 X47 Y47 Z47 P43 V43 ∧
        M=N49.reverse++[12,8,7] ∧ N49=M.reverse.drop 3 ∧
        Q 49=7::8::12::(N49++[2,4]) := by
    intro R45 hWord
    have hv : v=2 := (hEarlier.earlier.twelve_six_first_row R45 hWord).1
    have hRaw : ReflectedFourPredecessorData Q 2 M (12::6::R45) X47 Y47 := by
      simpa only [hv,hWord] using h.predecessor
    obtain ⟨Z47,P43,V43,hFull⟩ :=
      reflected_four_twelve_six_complete_earlier_rows Q M R45 X47 Y47 hRaw
    have hRev : (Q 49).reverse=4::2::M := by
      simpa only [hv] using h.earlier.reflected_word49
    have hLeftRight : M.reverse++[2,4]=7::8::12::S := by
      have hh := congrArg List.reverse hRev
      have hJoin : M.reverse++[2,4]=Q 49 := by
        simpa only [List.reverse_reverse,List.reverse_cons,
          List.append_assoc,List.cons_append,List.nil_append] using hh.symm
      exact hJoin.trans h49
    obtain ⟨N49,hM,hCut,hS⟩ := two_ended_word M S hLeftRight
    have hWord49 : Q 49=7::8::12::(N49++[2,4]) := by
      simpa only [hS] using h49
    exact ⟨Z47,P43,V43,N49,hFull,hM,hCut,hWord49⟩
  exact {earlier:=hEarlier,phase49_left:=hLeft,
    word49_twelve:=⟨S,h49⟩,both_ends:=hJoint}

#print axioms phase53_last_fifteen_twelve_six_both_ends
end PhaseFiftyThreeSeventeenLastFifteenTwelveSixBothEnds
end UniformCapLeftTailDynamics
