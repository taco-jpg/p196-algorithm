import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFourteenSevenTenSourceNine
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Eight
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourteenThirteenPreimage
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySevenTenNinePreimage

/-! The SAME complete C14 history determines the original phase49
prefix7,8,12,15,8,5. Original phase49 acceptance, phase48 state2,
the full phase50 remainder and all prior records are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseFortySixFiftyComplete
open PhaseFiftyThreeSeventeenEarlierPrefix PhaseFiftyThreeSeventeenPhase49Eight
open PhaseFiftyFourteenThirteenPreimage PhaseFiftySevenTenNinePreimage
open PhaseSixtyOneThirteenFourteenSevenTenSourceNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenFourteenPhase49Preimage

private theorem padding_fifteen (q : Nat) (hq : q≤1) :
    (15+q)%10=5+q := by omega

structure ThirteenFourteenPhase49PreimageData
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V : List Nat) : Prop where
  earlier : ThirteenFourteenSevenTenSourceNineData
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1
  phase49 : SeventeenPhase49EightData Q C X
  edge49 : Accept (leftFrame (tableFrame 49) 0 4 8)
    (Q 49++[4,4]) (Q 50++[8,8])
  edge50 : Accept (leftFrame (tableFrame 50) 0 8 16)
    (Q 50++[8,8]) (Q 51++[16,16])
  aligned49 : Q 50=aligned (Q 49) 1 0
  forward49 : exitCarry (Q 49) 1=0
  preimage : SevenTenNinePreimageData ((Q 49).drop 3) Y.tail V
  word49 : Q 49=7::8::12::15::8::5::V
  canonical_remainder : V=(Q 49).drop 6

theorem fourteen_source_nine_phase49_preimage
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 : List Nat)
    (h : ThirteenFourteenSevenTenSourceNineData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1) :
    ∃ V, ThirteenFourteenPhase49PreimageData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V := by
  have hFollowing := h.earlier.earlier
  have hFourteen := hFollowing.earlier.earlier
  have hPositive := hFourteen.earlier.earlier.earlier
  have hPrefix : SeventeenPhase51PrefixData Q C X :=
    hPositive.earlier.earlier.phase51
  have hEight := phase51_prefix_forces_phase49_eight Q C X hPrefix
  have he49 := hPrefix.returning 49 (by decide)
  change Accept (leftFrame (tableFrame 49) 0 4 8)
    (Q 49++[4,4]) (Q 50++[8,8]) at he49
  have he50 := hPrefix.returning 50 (by decide)
  change Accept (leftFrame (tableFrame 50) 0 8 16)
    (Q 50++[8,8]) (Q 51++[16,16]) at he50
  have h49 := phase49_four_aligned (Q 49) (Q 50) he49
  have h50Bound : bounded (Q 50) :=
    fun x hx => he50.1 x (List.mem_append_left _ hx)
  let R49 : List Nat := (Q 49).drop 2
  have hWord49 : Q 49=7::8::R49 := hEight.word49
  have hR49 : bounded R49 := hEight.bounded49_tail
  have hR49r : exitCarry R49.reverse 0=1 := hEight.reverse49_tail
  have h8Reverse : exitCarry (8::R49).reverse 0=0 := by
    rw [List.reverse_cons,exit_append] <;>
      simp only [exitCarry,hR49r,Nat.reduceAdd,Nat.reduceDiv]
  have hWord50 : Q 50=15::aligned (8::R49) 0 0 := by
    calc
      Q 50=aligned (Q 49) 1 0 := h49.2.2
      _=aligned (7::8::R49) 1 0 :=
        congrArg (fun W : List Nat => aligned W 1 0) hWord49
      _=15::aligned (8::R49) 0 0 := by
        rw [aligned_cons] <;>
          simp only [h8Reverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hImage : bounded (aligned (8::R49) 0 0) := by
    intro x hx
    exact h50Bound x (by rw [hWord50]; exact List.mem_cons_of_mem 15 hx)
  have hq := exit_bound (aligned (8::R49) 0 0).reverse 0 (by decide)
    (fun x hx => hImage x (List.mem_reverse.mp hx))
  have hMap50 := hPrefix.residual50
  rw [hWord50,List.tail_cons] at hMap50
  change paddedScan (aligned (8::R49) 0 0) 1 0
    ((15+exitCarry (aligned (8::R49) 0 0).reverse 0)%10) 8=
    (14::13::X)++[16] at hMap50
  rw [padding_fifteen _ hq] at hMap50
  have hState49 : Terminal16State ((7::8::R49)++[4,10]) 2 :=
    Eq.mp (congrArg (fun W : List Nat => Terminal16State (W++[4,10]) 2) hWord49)
      hEight.phase48.state49
  have hState8 : Terminal16State ((8::R49)++[4,10]) 5 :=
    terminal16_normal_step ((8::R49)++[4,10]) 2 7
      (by simpa only [List.cons_append] using hState49) (by decide) (by decide)
  have hStateR : Terminal16State (R49++[4,10]) 3 :=
    terminal16_normal_step (R49++[4,10]) 5 8
      (by simpa only [List.cons_append] using hState8) (by decide) (by decide)
  obtain ⟨S,hS,hSI,hRows⟩ :=
    phase50_head_eight_fourteen_thirteen_preimage R49 X hR49 hImage hR49r hMap50
  rcases hRows with hTwelve|hSeventeen
  · obtain ⟨hRWord,hSr,hSMap⟩ := hTwelve
    have hWord49S : Q 49=7::8::12::S :=
      hWord49.trans (congrArg (fun W : List Nat => 7::8::W) hRWord)
    have hState12 : Terminal16State ((12::S)++[4,10]) 3 :=
      Eq.mp (congrArg (fun W : List Nat => Terminal16State (W++[4,10]) 3) hRWord)
        hStateR
    have hSS : Terminal16State (S++[4,10]) 9 :=
      terminal16_normal_step (S++[4,10]) 3 12
        (by simpa only [List.cons_append] using hState12) (by decide) (by decide)
    have hSf : exitCarry S 1=0 := by
      have hh : exitCarry (7::8::12::S) 1=0 :=
        Eq.mp (congrArg (fun W : List Nat => exitCarry W 1=0) hWord49S) h49.1
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hh
    have hMapS : paddedScan (aligned S 1 0) 0 0
        (5+exitCarry (aligned S 1 0).reverse 0) 8=(7::10::9::Y.tail)++[16] :=
      hSMap.trans (congrArg (fun W : List Nat => W++[16]) h.word51)
    obtain ⟨V,hRaw⟩ :=
      phase50_seven_ten_nine_preimage S Y.tail hS hSI hSr hSf hSS hMapS
    have hDropS : (Q 49).drop 3=S := by
      have hh := congrArg (fun W : List Nat => W.drop 3) hWord49S
      simpa only [List.drop_succ_cons,List.drop_zero] using hh
    have hCanonicalRaw : SevenTenNinePreimageData ((Q 49).drop 3) Y.tail V :=
      Eq.mp (congrArg (fun W : List Nat => SevenTenNinePreimageData W Y.tail V) hDropS.symm)
        hRaw
    have hWord : Q 49=7::8::12::15::8::5::V :=
      hWord49S.trans (congrArg (fun W : List Nat => 7::8::12::W) hRaw.source_word)
    have hCanonical : V=(Q 49).drop 6 := by
      have hh := congrArg (fun W : List Nat => W.drop 6) hWord
      have hd : (Q 49).drop 6=V := by
        simpa only [List.drop_succ_cons,List.drop_zero] using hh
      exact hd.symm
    exact ⟨V,⟨h,hEight,he49,he50,h49.2.2,h49.1,hCanonicalRaw,hWord,hCanonical⟩⟩
  · obtain ⟨hRWord,_,_⟩ := hSeventeen
    have hState17 : Terminal16State ((17::S)++[4,10]) 3 :=
      Eq.mp (congrArg (fun W : List Nat => Terminal16State (W++[4,10]) 3) hRWord)
        hStateR
    have hBad : (17:Nat)≤13 := by
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using
        (terminal16_head_bounds ((17::S)++[4,10]) 3 hState17).2
    exact False.elim ((by decide : ¬((17:Nat)≤13)) hBad)

#print axioms fourteen_source_nine_phase49_preimage
end PhaseSixtyOneThirteenFourteenPhase49Preimage
end UniformCapLeftTailDynamics
