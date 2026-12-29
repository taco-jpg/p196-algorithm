import P196.NeutralNineCap.EightBulkLateTwentyEightCorrelatedProfile

/-! Actual phase29..32 terminal profile, retaining the even30 crop.
All finite terminal arithmetic is reused from existing suppliers.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkLateThirtyTwoTerminalProfile

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkWidthTwoScalarObstruction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkLateTwentyEightCorrelatedProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingThirtyTwoNonempty" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTerminalBoundary
    `NeutralNineCap.EightBulkLateTerminalBoundary.length_six_nonempty))
macro "existingThirtyTwoDropHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTerminalBoundary
    `NeutralNineCap.EightBulkLateTerminalBoundary.drop_head_get))
macro "existingThirtyTwoSmallOdd" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.isolated_late_small17))
macro "existingThirtyTwoNextOdd" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.isolated_late_next18))
macro "existingThirtyTwoLastOdd" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.isolated_late_last17))
macro "existingThirtyTwoCropPredecessor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.isolated_late_penult16))
macro "existingThirtyTwoOddPreimages" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTwentyEightCorrelatedProfile
    `NeutralNineCap.EightBulkLateTwentyEightCorrelatedProfile.two_cell_preimages))

/-- All laws use the original rows, including the cropped30 end. -/
private theorem actual_thirty_two_laws
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) :
    tailLow k R 29 6=0 ∧ tailLow k R 31 6=0 ∧
    tailCell k R 31 5=tailLow k R 30 6+(tailCell k R 30 5+1)%10 ∧
    1=(tailCell k R 32 5+tailLow k R 32 5)/10+tailCell k R 32 5%10 := by
  have tr := actual_tail_trace k R hk h hw
  let Q := fun u => fullRow k R u
  let j := 2+(R 0).length
  have edge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+6 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr]
    dsimp only [j]
    omega
  have lowEnd (u : Nat) :
      tailLow k R u 6=exitCarry (Q u) (rightFrameAt u).lowIn := by
    change exitCarry ((Q u).take (j+6)) (rightFrameAt u).lowIn=_
    rw [←hlen u,List.take_length]
  have lastCell (u : Nat) : (Q u).reverse.headD 0=tailCell k R u 5 :=
    existingPhaseNineRefinementReverseHead (Q u) (j+5) (by rw [hlen])
  have exit29 : tailLow k R 29 6=0 := by
    rw [lowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 29) (Q 29) (Q 30) 5
      (low_in_le 29) (edge 29) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have exit31 : tailLow k R 31 6=0 := by
    rw [lowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 31) (Q 31) (Q 32) 2
      (low_in_le 31) (edge 31) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have crop30 : tailCell k R 31 5=tailLow k R 30 6+(tailCell k R 30 5+1)%10 := by
    have he : exitCarry (Q 30) (rightFrameAt 30).lowIn≤1 :=
      exit_bound (Q 30) (rightFrameAt 30).lowIn (low_in_le 30) (edge 30).1
    have hQ : Q 30≠[] := existingThirtyTwoNonempty (Q 30) j (hlen 30)
    have fhi : (rightFrameAt 30).highIn=1 := rfl
    have fl0 : (rightFrameAt 30).lowHead0=[0] := rfl
    have fl1 : (rightFrameAt 30).lowHead1=[1] := rfl
    have fh0 : (rightFrameAt 30).highLeft0=[highA 30] := rfl
    have fh1 : (rightFrameAt 30).highLeft1=[highA 30] := rfl
    have fr0 : (rightFrameAt 30).highRight0=[] := rfl
    have fr1 : (rightFrameAt 30).highRight1=[] := rfl
    have hpad : (if exitCarry (Q 30) (rightFrameAt 30).lowIn=0
        then (rightFrameAt 30).lowHead0 else (rightFrameAt 30).lowHead1)=
        [exitCarry (Q 30) (rightFrameAt 30).lowIn] := by
      rcases existingCarry06BitCases _ he with hb | hb
      · simpa only [hb,ite_true] using fl0
      · simpa only [hb,Nat.one_ne_zero,ite_false] using fl1
    have hwin : frameWindow (rightFrameAt 30) (Q 30)=
        window (Q 30) (rightFrameAt 30).lowIn 1
          [exitCarry (Q 30) (rightFrameAt 30).lowIn] [highA 30] [] := by
      simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,fhi,ite_self]
    have hraw : (frameWindow (rightFrameAt 30) (Q 30)).getD (Q 30).length 0=
        exitCarry (Q 30) (rightFrameAt 30).lowIn+(tailCell k R 30 5+1)%10 := by
      rw [hwin]
      have hh := q18LateEvenRaw (Q 30)
        [exitCarry (Q 30) (rightFrameAt 30).lowIn] []
        (rightFrameAt 30).lowIn 1 (highA 30) hQ
        (by intro hn; cases hn)
      simpa only [existingThirtyTwoDropHead,lastCell 30] using hh
    have hout := (edge 30).2.2.1
    change frameWindow (rightFrameAt 30) (Q 30)=
      (rightFrameAt 30).targetLeft++Q 31++[] at hout
    have hc : (rightFrameAt 30).targetLeft.length=1 := rfl
    have hj : (rightFrameAt 30).targetLeft.length+(j+5)=(Q 30).length := by
      rw [hc,hlen]
      exact existingCarry06CropLength j 5
    have hm := existingPhaseElevenMiddleGet (rightFrameAt 30).targetLeft (Q 31) []
      (j+5) (by rw [hlen]; exact existingCarry06TailLt j 5 5 (by decide))
    rw [hj] at hm
    have hh := congrArg (fun W : List Nat => W.getD (Q 30).length 0) hout
    have ht : (frameWindow (rightFrameAt 30) (Q 30)).getD (Q 30).length 0=tailCell k R 31 5 :=
      hh.trans hm
    rw [lowEnd]
    exact ht.symm.trans hraw

  have terminal32 :
      1=(tailCell k R 32 5+tailLow k R 32 5)/10+tailCell k R 32 5%10 := by
    have ht := NeutralNineCap.EightBulkEvenTerminalBoundary.even_edge_last_output
      32 (periodicRow (304*k) R 32) (Q 33)
      (by rw [existingPhaseElevenWidth k R hk h 32]
          exact Nat.lt_of_lt_of_le (by decide : 0<6) hw)
      (edge 32) (by rfl) (by rfl)
      (by change (Q 32).length=(Q 33).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 32) (rightFrameAt 32).lowIn+
      ((Q 32).reverse.headD 0+0)%10 at ht
    have low := tr.low 32 5 (by decide)
    simp only [Nat.reduceAdd] at low
    have reduced :
        5=4+(tailCell k R 32 5+tailLow k R 32 5)/10+tailCell k R 32 5%10 := by
      simpa only [Nat.add_zero,←lowEnd 32,lastCell 32,low] using ht
    omega
  exact ⟨exit29,exit31,crop30,terminal32⟩

/-- The accepted scalar interface is instantiated at original rows30..32.
Its abstract row16 column2 is actual30 column5, while abstract rows17/18
column3 are actual31/32 column5. Only the stated scalar equations are
used; no artificial full trace is asserted across the crop. -/
private theorem actual_cropped_terminal_fiber
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) :
    ((tailCell k R 31 5=0 ∧ tailLow k R 31 5=1) ∨
     (tailCell k R 31 5=5 ∧ tailLow k R 31 5=0)) ∧
    (tailCell k R 30 5=4 ∨ tailCell k R 30 5=9 ∨ tailCell k R 30 5=13) := by
  have tr := actual_tail_trace k R hk h hw
  have laws := actual_thirty_two_laws k R hk h hw
  let A := fun u i => tailCell k R (u+14) (if u=16 then i+3 else i+2)
  let L := fun u i => tailLow k R (u+14) (if u=16 then i+3 else i+2)
  let H := fun u i => tailHigh k R (u+14) (if u=16 then i+3 else i+2)
  have boundA (u i : Nat) : A u i≤18 :=
    existingPhaseElevenCellBound (fullRow k R (u+14))
      (existingPhaseElevenEdge k R hk h (u+14)).1
      (2+(R 0).length+(if u=16 then i+3 else i+2))
  have boundL (u i : Nat) : L u i≤1 :=
    tr.low_bound (u+14) (if u=16 then i+3 else i+2)
  have scan31 : L 17 4=(A 17 3+L 17 3)/10 := by
    simpa only [A,L,Nat.reduceAdd,show (17:Nat)≠16 by decide,ite_false] using
      tr.low 31 5 (by decide)
  have exit31 : L 17 4=0 := by
    simpa only [L,Nat.reduceAdd,show (17:Nat)≠16 by decide,ite_false] using laws.2.1
  have small31 := existingThirtyTwoSmallOdd A L H scan31 exit31
  have h31 : H 17 4=0 := by
    simpa only [H,Nat.reduceAdd,show (17:Nat)≠16 by decide,ite_false] using tr.high_end 31
  have odd31 : A 18 3=(A 17 3+L 17 3)%10+(A 17 3+H 17 4)%10 := by
    have eqn := existingCorrelatedActualStep k R hk h 31 5
      (by decide) (by decide) (by rfl)
    simpa only [A,L,H,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod,
      show (17:Nat)≠16 by decide,show (18:Nat)≠16 by decide,
      Nat.one_ne_zero,ite_false] using eqn
  have doubled31 := existingThirtyTwoNextOdd A L H small31 odd31 h31
  have terminal32 : 1=(A 18 3+L 18 3)/10+(A 18 3+0)%10 := by
    simpa only [A,L,Nat.reduceAdd,Nat.add_zero,
      show (18:Nat)≠16 by decide,ite_false] using laws.2.2.2
  have f32 := terminal_fiber 1 0 (A 18 3) (L 18 3)
    (by decide) (boundA 18 3) (boundL 18 3) terminal32
  have last32 : A 18 3=1 ∨ A 18 3=10 := by
    simpa only [terminalBase,Nat.sub_zero,show (1:Nat)≤9 by decide,
      ite_true,Nat.reduceAdd] using f32.2
  have last31 := existingThirtyTwoLastOdd A L H last32 doubled31 (boundL 17 3)
  have scan30 := tr.low 30 5 (by decide)
  simp only [Nat.reduceAdd] at scan30
  have crop30 : A 17 3=(A 16 2+L 16 2)/10+(A 16 2+1)%10 := by
    simpa only [A,L,Nat.reduceAdd,show (17:Nat)≠16 by decide,
      ite_false,ite_true,scan30] using laws.2.2.1
  have last30 := existingThirtyTwoCropPredecessor A L H
    (boundA 16 2) (boundL 16 2) crop30 last31
  constructor
  · simpa only [A,L,Nat.reduceAdd,show (17:Nat)≠16 by decide,ite_false] using last31
  · simpa only [A,Nat.reduceAdd,ite_true] using last30

/-- A complete actual phase29..32 correlation with no suffix premise. -/
theorem returning_phase_twenty_nine_correlated_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) :
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 29 1=2 ∧
      tailLow k R 29 5=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 30 1=4 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 31 1=5 ∧
      tailLow k R 31 5=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 32 1=10) ∨
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 29 1=4 ∧
      tailLow k R 29 5=1 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 30 1=9 ∧
      tailLow k R 30 5=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 31 1=0 ∧
      tailLow k R 31 5=1 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 32 1=1) ∨
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 29 1=6 ∧
      tailLow k R 29 5=1 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 30 1=13 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 31 1=5 ∧
      tailLow k R 31 5=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 32 1=10) := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have laws := actual_thirty_two_laws k R hk h hw
  have fiber := actual_cropped_terminal_fiber k R hk h hw
  let A := fun u i => tailCell k R (u+12) (i+2)
  let L := fun u i => tailLow k R (u+12) (i+2)
  let H := fun u i => tailHigh k R (u+12) (i+2)
  have scan29 : L 17 4=(A 17 3+L 17 3)/10 := by
    simpa only [A,L,Nat.reduceAdd] using tr.low 29 5 (by decide)
  have exit29 : L 17 4=0 := by
    simpa only [L,Nat.reduceAdd] using laws.1
  have small29 := existingThirtyTwoSmallOdd A L H scan29 exit29
  have h29 : H 17 4=0 := by
    simpa only [H,Nat.reduceAdd] using tr.high_end 29
  have odd29 : A 18 3=(A 17 3+L 17 3)%10+(A 17 3+H 17 4)%10 := by
    have eqn := existingCorrelatedActualStep k R hk h 29 5
      (by decide) (by decide) (by rfl)
    simpa only [A,L,H,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod,
      Nat.one_ne_zero,ite_false] using eqn
  have doubled29 : tailCell k R 30 5=2*tailCell k R 29 5+tailLow k R 29 5 := by
    simpa only [A,L,Nat.reduceAdd] using
      existingThirtyTwoNextOdd A L H small29 odd29 h29
  have scan30 : tailLow k R 30 6=(tailCell k R 30 5+tailLow k R 30 5)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 30 5 (by decide)
  have crop30 : tailCell k R 31 5=
      (tailCell k R 30 5+tailLow k R 30 5)/10+(tailCell k R 30 5+1)%10 := by
    simpa only [scan30] using laws.2.2.1
  have next32 : tailCell k R 32 5=
      (tailCell k R 31 5+tailLow k R 31 5)%10+tailCell k R 31 5%10 := by
    have eqn := existingCorrelatedActualStep k R hk h 31 5
      (by decide) (by decide) (by rfl)
    have h316 : tailHigh k R 31 6=0 := tr.high_end 31
    simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod,Nat.one_ne_zero,
      ite_false,h316,Nat.add_zero] using eqn
  have fiveLow (a : tailCell k R 31 5=5) : tailLow k R 31 5=0 := by
    rcases fiber.1 with zero | five <;> omega
  have zeroLow (a : tailCell k R 31 5=0) : tailLow k R 31 5=1 := by
    rcases fiber.1 with zero | five <;> omega
  have middleBound := tr.low_bound 30 5
  have pairs := existingThirtyTwoOddPreimages
    (tailCell k R 29 5) (tailLow k R 29 5) (tailCell k R 30 5)
    (tr.low_bound 29 5) doubled29 fiber.2
  rcases pairs with ⟨b2,l0,d4⟩ | ⟨b4,l1,d9⟩ | ⟨b6,l1,d13⟩
  · have a31 : tailCell k R 31 5=5 := by
      have eqn := crop30
      simp only [d4,Nat.reduceAdd,Nat.reduceMod] at eqn
      omega
    have lo31 := fiveLow a31
    have a32 : tailCell k R 32 5=10 := by
      simpa only [a31,lo31] using next32
    exact Or.inl ⟨(cap 29 5 (by decide)).symm.trans b2,l0,
      (cap 30 5 (by decide)).symm.trans d4,
      (cap 31 5 (by decide)).symm.trans a31,lo31,
      (cap 32 5 (by decide)).symm.trans a32⟩
  · have lastMiddle : tailCell k R 31 5=tailLow k R 30 5 := by
      have eqn := crop30
      simp only [d9,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at eqn
      omega
    have middleZero : tailLow k R 30 5=0 := by
      rcases fiber.1 with zero | five <;> omega
    have a31 : tailCell k R 31 5=0 := lastMiddle.trans middleZero
    have lo31 := zeroLow a31
    have a32 : tailCell k R 32 5=1 := by
      simpa only [a31,lo31] using next32
    exact Or.inr (Or.inl ⟨(cap 29 5 (by decide)).symm.trans b4,l1,
      (cap 30 5 (by decide)).symm.trans d9,middleZero,
      (cap 31 5 (by decide)).symm.trans a31,lo31,
      (cap 32 5 (by decide)).symm.trans a32⟩)
  · have a31 : tailCell k R 31 5=5 := by
      have eqn := crop30
      simp only [d13,Nat.reduceAdd,Nat.reduceMod] at eqn
      omega
    have lo31 := fiveLow a31
    have a32 : tailCell k R 32 5=10 := by
      simpa only [a31,lo31] using next32
    exact Or.inr (Or.inr ⟨(cap 29 5 (by decide)).symm.trans b6,l1,
      (cap 30 5 (by decide)).symm.trans d13,
      (cap 31 5 (by decide)).symm.trans a31,lo31,
      (cap 32 5 (by decide)).symm.trans a32⟩)

/-- Compact original-row supplier for earlier phase28 predecessors. -/
theorem returning_phase_twenty_nine_last_low_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) :
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 29 1=2 ∧ tailLow k R 29 5=0) ∨
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 29 1=4 ∧ tailLow k R 29 5=1) ∨
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 29 1=6 ∧ tailLow k R 29 5=1) := by
  rcases returning_phase_twenty_nine_correlated_profile k R hk h hw with one | two | three
  · exact Or.inl ⟨one.1,one.2.1⟩
  · exact Or.inr (Or.inl ⟨two.1,two.2.1⟩)
  · exact Or.inr (Or.inr ⟨three.1,three.2.1⟩)

#print axioms returning_phase_twenty_nine_correlated_profile
#print axioms returning_phase_twenty_nine_last_low_profile
end NeutralNineCap.EightBulkLateThirtyTwoTerminalProfile
