import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneFourEighteenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoTenEighteenNineUpper
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelvePreimage
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical
import Lean.PrivateName

/-! A same-word preimage of the actual phase33 prefix12,9,10,18.
The complete phase30 word and the complete earlier preimage record remain
present. Existing eighteen/nine alignment inverses are reused; all residual
words may be empty unless an explicit retained coefficient excludes that
border. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyEightPrefix
open PhaseThirtyThreeTwelvePreimage PhaseThirtyTwoTenFourteenFollowing
open PhaseThirtyOneFourEighteenSources PhaseThirtyTwoTenEighteenNineUpper
open PhaseThirtySixPrefixBounds
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "four_five31_head_lower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_head_lower))
macro "four_five31_state_lower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_state_head_lower))
macro "four_five31_eighteen_low" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneFourEighteenSources
    `UniformCapLeftTailDynamics.PhaseThirtyOneFourEighteenSources.aligned_eighteen_low_zero))
macro "four_five31_eighteen_high_pair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneFourEighteenSources
    `UniformCapLeftTailDynamics.PhaseThirtyOneFourEighteenSources.aligned_eighteen_one_pair))
macro "four_five31_nine_matching" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneFourEighteenSources
    `UniformCapLeftTailDynamics.PhaseThirtyOneFourEighteenSources.aligned_nine_matching_port))

namespace PhaseThirtyOneFourFiveNineNineSources

private theorem phase30_six_four_zero_impossible
    (D S : List Nat) (hD : bounded D)
    (hmap : phase30Prefix D=6::4::0::S) : False := by
  have hscan : phase36Scan D 1 (5+exitCarry D.reverse 0)=6::4::0::S := by
    simpa only [phase30Prefix,phase36Scan] using hmap
  obtain ⟨a,A,hDword,hA,hi,hcut,hstate⟩ :=
    prefix36_normal_step D (4::0::S) 1 (5+exitCarry D.reverse 0)
      6 6 hD (by decide) (List.cons_ne_nil 4 (0::S))
      (by simpa only [Nat.reduceAdd] using
        Nat.add_right_comm 5 (exitCarry D.reverse 0) 1)
      (by decide) (by decide) hscan
  obtain ⟨b,B,hAword,hB,hj,hcut2,hstate2⟩ :=
    prefix36_normal_step A (0::S) ((a+1)/10)
      ((a+exitCarry A.reverse 0)%10) 0 4 hA hi
      (List.cons_ne_nil 0 S) hstate (by decide) (by decide) hcut.symm
  have hp := four_five31_head_lower B ((b+(a+1)/10)/10)
    ((b+exitCarry B.reverse 0)%10)
  have hp0 : (b+exitCarry B.reverse 0)%10≤0 := by
    simpa only [←hcut2,List.headD_cons] using hp
  have hbad : (4:Nat)≤1 :=
    four_five31_state_lower ((b+(a+1)/10)/10)
      ((b+exitCarry B.reverse 0)%10) 4 (exitCarry B.reverse 0) 0
      hj hstate2 hp0
  exact (by decide : ¬(4:Nat)≤1) hbad

private theorem phase32_high_ten_nine_impossible
    (C K : List Nat) (hC : bounded C)
    (hmap : phase32AfterSecond (9::9::C) 10 1=(10::18::K)++[16]) :
    False := by
  have hBound : bounded (9::C) := by
    intro x hx
    rcases List.mem_cons.mp hx with hx9 | hxC
    · subst x; decide
    · exact hC x hxC
  have hr : exitCarry (9::C).reverse 0≤1 :=
    exit_bound (9::C).reverse 0 (by decide)
      (fun x hx => hBound x (List.mem_reverse.mp hx))
  have hh : (9+1)%10+
      (10+(9+exitCarry (9::C).reverse 0)/10)%10=10 := by
    simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
      using congrArg (fun W : List Nat => W.headD 0) hmap
  have hFirst := nine_following32_ten_source 10 1 9
    (exitCarry (9::C).reverse 0) (Or.inr ⟨rfl,rfl⟩)
    (by decide) hr hh
  have hbad : (1:Nat)=0 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hFirst.2
  exact (by decide : (1:Nat)≠0) hbad

private theorem preimage_rows_nine
    (c x d u q : Nat) (hRows : PreimageRows c x d u q 9) :
    (x=10*c ∧ d=1 ∧ u=1 ∧ q=0) ∨
    (x=5+10*c ∧ d=0 ∧ u=10 ∧ q=1) := by
  rcases hRows with h1 | h2 | h3 | h4 | h5 | h6
  · exact Or.inl ⟨h1.1,h1.2.1,h1.2.2.1,h1.2.2.2.1⟩
  · exact False.elim ((by decide : (9:Nat)≠10) h2.2.2.2.2)
  · exact False.elim ((by decide : (9:Nat)≠14) h3.2.2.2.2)
  · exact Or.inr ⟨h4.1,h4.2.1,h4.2.2.1,h4.2.2.2.1⟩
  · exact False.elim ((by decide : (9:Nat)≠10) h5.2.2.2.2)
  · exact False.elim ((by decide : (9:Nat)≠14) h6.2.2.2.2)

abbrev FourFiveNineNinePreimage (Q : Nat → List Nat) (K : List Nat) : Prop :=
  ∃ R A, bounded R ∧ bounded A ∧
    Q 31=4::5::9::9::R ∧ Q 32=8::10::18::18::A ∧
    exitCarry R.reverse 0=0 ∧ exitCarry R 0=0 ∧
    A=N152CarrySeparation.NeutralRunInverse.aligned R 0 0 ∧
    phase32AfterSecond A 18 1=K++[16]

theorem phase31_four_five_nine_nine_sources
    (Q : Nat → List Nat) (D K : List Nat)
    (hPre : Phase33TwelvePreimageTrace Q) (hD : bounded D)
    (h30 : phase30Prefix D=6::Q 31)
    (h33 : Q 33=12::9::10::18::K) :
    Phase33TwelvePreimageTrace Q ∧ phase30Prefix D=6::Q 31 ∧
      FourFiveNineNinePreimage Q K := by
  have hPreSaved := hPre
  obtain ⟨T,hQ33,hT,hTr,hTf,hSuffix,b,K0,hTword,hK0,hK0ne,
    a,c,R0,hQ31,hc,hac,hTail⟩ := hPre
  have hJoin : (12::b::K0 : List Nat)=12::9::10::18::K := by
    calc
      12::b::K0=Q 33 := by rw [←hTword,←hQ33]
      _=12::9::10::18::K := h33
  have hSame := List.cons.inj (List.cons.inj hJoin).2
  have hb9 : b=9 := hSame.1
  have hKsame : K0=10::18::K := hSame.2
  obtain ⟨x,S,u,L,hRword,hS,hSne,hxc,hLword,hL,hLne,hQ32,
    hSf,hRows,hquot,h32,hLenS,hLenL⟩ := hTail
  let q := exitCarry (u::L).reverse 0
  have hRows9 : PreimageRows c x (exitCarry S.reverse 0) u q 9 := by
    simpa only [hb9] using hRows
  have hSmall := preimage_rows_nine c x (exitCarry S.reverse 0) u q hRows9
  have hui : (u=1 ∧ q=0) ∨ (u=10 ∧ q=1) := by
    rcases hSmall with h1 | h10
    · exact Or.inl ⟨h1.2.2.1,h1.2.2.2⟩
    · exact Or.inr ⟨h10.2.2.1,h10.2.2.2⟩
  have hStart : phase32AfterSecond L u q=(10::18::K)++[16] := by
    simpa only [hKsame] using h32
  obtain ⟨p,C,hp,hLshape,hC,hCut1,hCut2⟩ :=
    phase32_ten_eighteen_complete_cut L K u q hL hui hStart
  have hSelected : a=4 ∧ c=0 ∧ x=5 ∧ u=10 ∧ q=1 ∧
      exitCarry S.reverse 0=0 := by
    rcases hSmall with h1 | h10
    · rcases hac with hlow | hhigh
      · have h31zero : Q 31=4::0::S := by
          simpa only [hRword,hlow.1,h1.1,hlow.2,
            Nat.mul_zero] using hQ31
        have h30zero : phase30Prefix D=6::4::0::S := by
          simpa only [h31zero] using h30
        exact False.elim (phase30_six_four_zero_impossible D S hD h30zero)
      · rcases hp with hp9 | hp18
        · have hAlign : aligned S 1 0=9::9::C := by
            simpa only [hhigh.2,hp9] using hLword.symm.trans hLshape
          have hNine := four_five31_nine_matching S (9::C) 1 hS
            (by decide) h1.2.1 hAlign
          rcases hNine with ⟨hbad,hrest⟩ | ⟨hone,P,hSword,hP,hPr,hAword⟩
          · exact False.elim ((by decide : (1:Nat)≠0) hbad)
          · have h31high : Q 31=8::10::14::P := by
              simpa only [hRword,hhigh.1,h1.1,hhigh.2,hSword,
                Nat.reduceMul] using hQ31
            have h30high : phase30Prefix D=6::8::10::14::P := by
              simpa only [h31high] using h30
            have hu := phase30_six_eight_ten_following_upper D P 14 hD h30high
            exact False.elim ((by decide : ¬(14:Nat)≤12) hu)
        · have hAlign : aligned S 1 0=18::18::C := by
            simpa only [hhigh.2,hp18] using hLword.symm.trans hLshape
          obtain ⟨P,hSword,hP,hPr,hSr,hAword⟩ :=
            four_five31_eighteen_high_pair S C hS hAlign
          have h31high : Q 31=8::10::18::P := by
            simpa only [hRword,hhigh.1,h1.1,hhigh.2,hSword,
              Nat.reduceMul] using hQ31
          have h30high : phase30Prefix D=6::8::10::18::P := by
            simpa only [h31high] using h30
          have hu := phase30_six_eight_ten_following_upper D P 18 hD h30high
          exact False.elim ((by decide : ¬(18:Nat)≤12) hu)
    · rcases hac with hlow | hhigh
      · refine ⟨hlow.1,hlow.2,?_,h10.2.2.1,h10.2.2.2,h10.2.1⟩
        simpa only [hlow.2,Nat.mul_zero,Nat.add_zero] using h10.1
      · rcases hp with hp9 | hp18
        · have hMap : phase32AfterSecond (9::9::C) 10 1=
              (10::18::K)++[16] := by
            simpa only [hLshape,hp9,h10.2.2.1,h10.2.2.2] using hStart
          exact False.elim (phase32_high_ten_nine_impossible C K hC hMap)
        · have hAlign : aligned S 1 0=18::18::C := by
            simpa only [hhigh.2,hp18] using hLword.symm.trans hLshape
          obtain ⟨P,hSword,hP,hPr,hSr,hAword⟩ :=
            four_five31_eighteen_high_pair S C hS hAlign
          exact False.elim ((by decide : (0:Nat)≠1)
            (h10.2.1.symm.trans hSr))
  have hp18 : p=18 := by
    rcases hp with hp9 | hp18
    · have hMap : phase32AfterSecond (9::9::C) 10 1=
          (10::18::K)++[16] := by
        simpa only [hLshape,hp9,hSelected.2.2.2.1,hSelected.2.2.2.2.1]
          using hStart
      exact False.elim (phase32_high_ten_nine_impossible C K hC hMap)
    · exact hp18
  have hAlign : aligned S 0 0=18::18::C := by
    simpa only [hSelected.2.1,hp18] using hLword.symm.trans hLshape
  obtain ⟨S1,hS1,hB1,hR1,hSr,hCutA⟩ :=
    four_five31_eighteen_low S (18::C) hS hAlign
  obtain ⟨R,hS2,hR,hRr,hR1again,hAword⟩ :=
    four_five31_eighteen_low S1 C hB1 hCutA.symm
  have hSword : S=9::9::R := by
    simpa only [hS2] using hS1
  have h31 : Q 31=4::5::9::9::R := by
    simpa only [hRword,hSelected.1,hSelected.2.2.1,hSword] using hQ31
  have h32word : Q 32=8::10::18::18::C := by
    simpa only [hSelected.2.1,hSelected.2.2.2.1,hLshape,hp18,
      Nat.mul_zero,Nat.add_zero] using hQ32
  have hRf : exitCarry R 0=0 := by
    simpa only [hSelected.2.1,hSword,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using hSf
  have hFinal : phase32AfterSecond C 18 1=K++[16] := by
    simpa only [hp18,Nat.reduceDiv] using hCut2
  exact ⟨hPreSaved,h30,R,C,hR,hC,h31,h32word,hRr,hRf,hAword,hFinal⟩

theorem returning_phase31_four_five_nine_nine_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (K : List Nat)
    (hPre : Phase33TwelvePreimageTrace Q)
    (h33 : Q 33=12::9::10::18::K) :
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      Phase33TwelvePreimageTrace Q ∧
      phase30Prefix (Q 30)=6::Q 31 ∧ FourFiveNineNinePreimage Q K := by
  have hWhole := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  have hSaved := hWhole
  obtain ⟨hP,h27,hPf,hPr,h28,hB28,hCut28,hB29,h30,h29f,h29r,
    hB30,hCut30,h29ne,hHeads⟩ := hWhole
  exact ⟨hSaved,phase31_four_five_nine_nine_sources Q (Q 30) K
    hPre hB30 hCut30 h33⟩

#print axioms phase30_six_four_zero_impossible
#print axioms phase32_high_ten_nine_impossible
#print axioms preimage_rows_nine
#print axioms phase31_four_five_nine_nine_sources
#print axioms returning_phase31_four_five_nine_nine_sources

end PhaseThirtyOneFourFiveNineNineSources
end UniformCapLeftTailDynamics
