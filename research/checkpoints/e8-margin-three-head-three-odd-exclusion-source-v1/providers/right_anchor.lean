import P196.NeutralNineCap.EightBulkNineIntervalExactProfile
import P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction
import P196.NeutralNineCap.EightBulkPhaseSevenTerminalDefect

/-!
SOURCE ONLY, UNCOMPILED.

This module treats one supplied phase-eight interval of eighteens whose
last cell is fourth from the right: r+n+3=w. All rows and scans belong to
the same positive return. No occurrence of that interval is supplied.

The terminal provider remains uncompiled. The exact-profile provider has
an accepted history. The phase-eight suffix source is pinned separately;
its earlier acceptance locator is not bound by this unit. No merged native
input is asserted or constructed.
-/
namespace NeutralNineCap.EightBulkRightAnchoredEighteenProfile

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEighteenIntervalPullback
open NeutralNineCap.EightBulkNineIntervalExactProfile
open NeutralNineCap.EightBulkPhaseSevenTerminalDefect

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingRightAnchorLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPhaseSevenTerminalDefect
    `NeutralNineCap.EightBulkPhaseSevenTerminalDefect.actual_length))

macro "existingRightAnchorHighEnd" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPhaseSevenTerminalDefect
    `NeutralNineCap.EightBulkPhaseSevenTerminalDefect.actual_high_end))

macro "existingRightAnchorEvenTerminal" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPhaseSevenTerminalDefect
    `NeutralNineCap.EightBulkPhaseSevenTerminalDefect.actual_even_terminal))

macro "existingRightAnchorLowLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPhaseSevenTerminalDefect
    `NeutralNineCap.EightBulkPhaseSevenTerminalDefect.actual_low_last))

macro "existingRightAnchorFiveFiber" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPhaseSevenTerminalDefect
    `NeutralNineCap.EightBulkPhaseSevenTerminalDefect.five_terminal_fiber))

macro "existingRightAnchorHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

/-- Offset zero is the fourth-last complete-row cell, at N-4. -/
def rightCell (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  cell (fullRow k R u) (4+(R 0).length+i)

def rightLow (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn (4+(R 0).length+i)

/-- This reverse scan includes the displayed current cell. -/
def rightHigh (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  highAt (fullRow k R u) (rightFrameAt u).highIn (4+(R 0).length+i)

private theorem cell_le (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u i : Nat) :
    rightCell k R u i≤18 := by
  exact existingSevenTerminalCellBound _
    (existingSevenTerminalEdge k R hk h u).1 _

private theorem low_le (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u i : Nat) :
    rightLow k R u i≤1 := by
  exact existingSevenTerminalLowBound _
    (existingSevenTerminalEdge k R hk h u).1 _ _ (low_in_le u)

private theorem high_six_le (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (i : Nat) :
    rightHigh k R 6 i≤1 := by
  exact existingRightAnchorHighBound _
    (existingSevenTerminalEdge k R hk h 6).1 _ _ (by decide)

private theorem low_step (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (u i : Nat) (hi : i<4) :
    rightLow k R u (i+1)=
      (rightCell k R u i+rightLow k R u i)/10 := by
  have hlen := existingRightAnchorLength k R hk h u
  have step := existingSevenTerminalLowSucc (fullRow k R u)
    (rightFrameAt u).lowIn (4+(R 0).length+i) (by omega)
  simpa only [rightLow,rightCell,Nat.add_assoc] using step

private theorem high_step (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (u i : Nat) (hi : i<4) :
    rightHigh k R u i=
      (rightCell k R u i+rightHigh k R u (i+1))/10 := by
  have hlen := existingRightAnchorLength k R hk h u
  have step := existingSevenTerminalHighSucc (fullRow k R u)
    (rightFrameAt u).highIn (4+(R 0).length+i) (by omega)
  simpa only [rightHigh,rightCell,Nat.add_assoc] using step

private theorem high_end (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u : Nat) :
    rightHigh k R u 4=(rightFrameAt u).highIn := by
  have index : 4+(R 0).length+4=8+(R 0).length := by omega
  simpa only [rightHigh,index] using existingRightAnchorHighEnd k R hk h u

private theorem row_seven (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (i : Nat) (hi : i<3) :
    rightCell k R 8 i=
      (rightCell k R 7 (i+1)+rightLow k R 7 (i+1))%10+
      (rightCell k R 7 (i+1)+rightHigh k R 7 (i+2))%10 := by
  have crop : (rightFrameAt 7).targetLeft.length=1 := rfl
  have hlen7 := existingRightAnchorLength k R hk h 7
  have hlen8 := existingRightAnchorLength k R hk h 8
  have step := right_cap_interior_step 7 (4+(R 0).length+(i+1))
    (fullRow k R 7) (fullRow k R 8) (existingSevenTerminalEdge k R hk h 7)
    (by omega) (by omega) (by rw [crop]; omega) (by rw [crop]; omega)
  change (fullRow k R 8).getD (4+(R 0).length+(i+1)-1) 0=
    (cell (fullRow k R 7) (4+(R 0).length+(i+1))+
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn
        (4+(R 0).length+(i+1)))%10+
    (cell (fullRow k R 7) (4+(R 0).length+(i+1))+
      highAt (fullRow k R 7) (rightFrameAt 7).highIn
        (4+(R 0).length+(i+1)+1))%10 at step
  have target : 4+(R 0).length+(i+1)-1=4+(R 0).length+i := by omega
  have next : 4+(R 0).length+(i+1)+1=4+(R 0).length+(i+2) := by omega
  simpa only [target,next,rightCell,rightLow,rightHigh,cell] using step

private theorem row_six (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (i : Nat) (hi : i<3) :
    rightCell k R 7 (i+1)=
      (rightCell k R 6 (i+1)+rightLow k R 6 (i+1))%10+
      (rightCell k R 6 i+rightHigh k R 6 (i+1))%10 := by
  have crop : (rightFrameAt 6).targetLeft.length=0 := rfl
  have hlen6 := existingRightAnchorLength k R hk h 6
  have hlen7 := existingRightAnchorLength k R hk h 7
  have step := right_cap_interior_step 6 (4+(R 0).length+(i+1))
    (fullRow k R 6) (fullRow k R 7) (existingSevenTerminalEdge k R hk h 6)
    (by omega) (by omega) (by rw [crop]; omega) (by rw [crop]; omega)
  change (fullRow k R 7).getD (4+(R 0).length+(i+1)-0) 0=
    (cell (fullRow k R 6) (4+(R 0).length+(i+1))+
      lowAt (fullRow k R 6) (rightFrameAt 6).lowIn
        (4+(R 0).length+(i+1)))%10+
    (cell (fullRow k R 6) (4+(R 0).length+(i+1)-1)+
      highAt (fullRow k R 6) (rightFrameAt 6).highIn
        (4+(R 0).length+(i+1)))%10 at step
  have before : 4+(R 0).length+(i+1)-1=4+(R 0).length+i := by omega
  simpa only [Nat.sub_zero,before,rightCell,rightLow,rightHigh,cell] using step

private theorem terminal_values (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) :
    rightLow k R 7 3=0 ∧ rightCell k R 8 3=10 ∧
      ((rightCell k R 7 3=5 ∧ rightCell k R 8 2=10) ∨
       (rightCell k R 7 3=7 ∧ rightCell k R 8 2=14)) := by
  have profile := returning_phase_seven_terminal_profile k R hk h hw
  have ilast : 4+(R 0).length+3=7+(R 0).length := by omega
  have iprev : 4+(R 0).length+2=6+(R 0).length := by omega
  simpa only [rightLow,rightCell,lastLow,lastCell,penultimateCell,ilast,iprev]
    using profile.2

private theorem cap_at (k : Nat) (R : Nat → List Nat)
    (hw : 4≤(R 0).length) (d : Nat) (hd : d≤4) :
    EightBulkPhaseEightSuffixRestriction.capCell k R 8 d=
      rightCell k R 8 (4-d) := by
  have word_length : (word 8).length=8 := (existingSevenTerminalPorts 8).1
  have append := existingSevenTerminalAppendGet (word 8)
    (periodicRow (304*k) R 8) ((R 0).length-d)
  rw [word_length] at append
  have index : 8+((R 0).length-d)=4+(R 0).length+(4-d) := by omega
  simpa only [EightBulkPhaseEightSuffixRestriction.capCell,
    rightCell,fullRow,cell,index] using append.symm

private theorem phase_eight_suffix_values
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) :
    (((rightCell k R 8 2=1 ∨ rightCell k R 8 2=10) ∧
        (rightCell k R 8 1=4 ∨ rightCell k R 8 1=13)) ∨
      (rightCell k R 8 1=9 ∧
        (rightCell k R 8 2=5 ∨ rightCell k R 8 2=10)) ∨
      ((rightCell k R 8 1=5 ∨ rightCell k R 8 1=14) ∧
        (rightCell k R 8 2=5 ∨ rightCell k R 8 2=14))) := by
  have suffix := EightBulkPhaseEightSuffixRestriction.returning_phase_eight_suffix_alternatives
    k R hk h hw
  have cap2 := cap_at k R hw 2 (by omega)
  have cap3 := cap_at k R hw 3 (by omega)
  change EightBulkPhaseEightSuffixRestriction.capCell k R 8 2=
    rightCell k R 8 2 at cap2
  change EightBulkPhaseEightSuffixRestriction.capCell k R 8 3=
    rightCell k R 8 1 at cap3
  rcases suffix.2 with a | b | c
  · exact Or.inl (by simpa only [cap2,cap3] using And.intro a.1 a.2.1)
  · exact Or.inr (Or.inl (by simpa only [cap2,cap3] using And.intro b.1 b.2.1))
  · exact Or.inr (Or.inr (by simpa only [cap2,cap3] using c))

private theorem six_last_fiber (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) :
    rightCell k R 6 3=4 ∨ rightCell k R 6 3=13 := by
  have terminal := existingRightAnchorEvenTerminal k R hk h hw 6 (by rfl) (by rfl)
  change 5=0+endLow k R 6+(lastCell k R 6+1)%10 at terminal
  have scalar : 5=(lastCell k R 6+lastLow k R 6)/10+
      (lastCell k R 6+1)%10 := by
    simpa only [Nat.zero_add,existingRightAnchorLowLast k R hk h 6] using terminal
  have result := existingRightAnchorFiveFiber (lastCell k R 6) (lastLow k R 6)
    (existingSevenTerminalCellBound _ (existingSevenTerminalEdge k R hk h 6).1 _)
    (existingSevenTerminalLowBound _ (existingSevenTerminalEdge k R hk h 6).1 _ _
      (low_in_le 6)) scalar
  have index : 4+(R 0).length+3=7+(R 0).length := by omega
  simpa only [rightCell,lastCell,index] using result

private theorem endpoint_fiber
    (U V W p q r t B C F : Nat)
    (_hU : U≤18) (hV : V≤18)
    (hp : p≤1) (_hq : q≤1) (hr : r≤1) (ht : t≤1)
    (hqeq : q=(V+t)/10) (hreq : r=(V+p)/10)
    (hteq : t=(W+1)/10) (hW : W=4 ∨ W=13)
    (hsync : (U+q)/10=p) (hnormal : U=F+9*p)
    (hB : B=(V+p)%10+(U+q)%10)
    (hC : C=(W+r)%10+(V+t)%10)
    (harms : (B=2 ∧ C=5) ∨ (B=7 ∧ C=7)) :
    F=1 ∨ F=4 := by
  have wrem : (W+r)%10=4-t+r := by
    rcases hW with hW | hW <;> omega
  have Cparts := Nat.mod_add_div (V+t) 10
  have linearC : C+10*q=4+V+r := by omega
  have not_nine : V≠9 := by
    intro hVnine
    rcases harms with small | large
    · by_cases hz : t=0 <;> omega
    · by_cases hz : t=0 <;> omega
  have common : r=q := by
    by_cases hsmall : V≤8
    · omega
    · have hlarge : 10≤V := by omega
      omega
  have linearC' : C+9*q=4+V := by omega
  have Vparts := Nat.mod_add_div (V+p) 10
  have Uparts := Nat.mod_add_div (U+q) 10
  have linearB : B+9*q=F+V := by omega
  have balance : B+4=F+C := by omega
  rcases harms with small | large
  · left; omega
  · right; omega

/-- A fourth-last eighteen forces a correlated phase-seven terminal
triple. All three low/reverse zero statements refer to the actual scans. -/
theorem returning_fourth_last_eighteen_terminal_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (heighteen : rightCell k R 8 0=18) :
    rightCell k R 7 1=9 ∧ rightLow k R 7 1=0 ∧
      rightLow k R 7 2=0 ∧ rightHigh k R 7 2=0 ∧
      ((rightCell k R 7 2=2 ∧ rightCell k R 7 3=5 ∧
          rightCell k R 8 1=4 ∧ rightCell k R 8 2=10) ∨
       (rightCell k R 7 2=7 ∧ rightCell k R 7 3=7 ∧
          rightCell k R 8 1=14 ∧ rightCell k R 8 2=14)) := by
  have terminal := terminal_values k R hk h (by omega)
  have last_bound : rightCell k R 7 3≤7 := by
    rcases terminal.2.2 with a | b <;> omega
  have rev4 : rightHigh k R 7 4=0 := high_end k R hk h 7
  have rev3 : rightHigh k R 7 3=0 := by
    have step := high_step k R hk h 7 3 (by omega)
    change rightHigh k R 7 3=(rightCell k R 7 3+rightHigh k R 7 4)/10 at step
    omega
  have before_bound : rightCell k R 7 2≤9 := by
    have step := low_step k R hk h 7 2 (by omega)
    change rightLow k R 7 3=(rightCell k R 7 2+rightLow k R 7 2)/10 at step
    omega
  have rev2 : rightHigh k R 7 2=0 := by
    have step := high_step k R hk h 7 2 (by omega)
    change rightHigh k R 7 2=(rightCell k R 7 2+rightHigh k R 7 3)/10 at step
    omega
  have output0 := row_seven k R hk h 0 (by omega)
  change rightCell k R 8 0=
    (rightCell k R 7 1+rightLow k R 7 1)%10+
    (rightCell k R 7 1+rightHigh k R 7 2)%10 at output0
  have coeff1 := cell_le k R hk h 7 1
  have bit1 := low_le k R hk h 7 1
  have first : rightCell k R 7 1=9 ∧ rightLow k R 7 1=0 := by
    rw [heighteen,rev2,Nat.add_zero] at output0
    omega
  have low2 : rightLow k R 7 2=0 := by
    have step := low_step k R hk h 7 1 (by omega)
    change rightLow k R 7 2=(rightCell k R 7 1+rightLow k R 7 1)/10 at step
    omega
  have linear : rightCell k R 8 1=2*rightCell k R 7 2 := by
    have output1 := row_seven k R hk h 1 (by omega)
    change rightCell k R 8 1=
      (rightCell k R 7 2+rightLow k R 7 2)%10+
      (rightCell k R 7 2+rightHigh k R 7 3)%10 at output1
    rw [low2,rev3,Nat.add_zero] at output1
    omega
  have suffix := phase_eight_suffix_values k R hk h hw
  refine ⟨first.1,first.2,low2,rev2,?_⟩
  rcases terminal.2.2 with ten | fourteen
  · left
    rcases suffix with a | b | c
    · rcases a.2 with a4 | a13
      · exact ⟨by omega,ten.1,a4,ten.2⟩
      · omega
    · omega
    · rcases c.1 with c5 | c14
      · omega
      · rcases c.2 with c2 | c2 <;> omega
  · right
    rcases suffix with a | b | c
    · rcases a.1 with a1 | a10 <;> omega
    · rcases b.2 with b5 | b10 <;> omega
    · rcases c.1 with c5 | c14
      · omega
      · exact ⟨by omega,fourteen.1,c14,fourteen.2⟩

/-- The right-anchored interval selects the nine predecessor branch and
restricts the exact phase-six profile parameter. The final source position
i=n remains included; no endpoint scan is independently chosen. -/
theorem returning_right_anchored_eighteen_interval_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3≤n) (hanchor : r+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :
    (∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=9) ∧
      ∃ d, 1≤d ∧ d≤8 ∧
        (if n%2=0 then d=1 ∨ d=4 else d=8 ∨ d=5) ∧
        ∀ i, i≤n →
          highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+i)=
            lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1) ∧
          cell (fullRow k R 6) (8+r+i)=
            (if i%2=0 then d else 9-d)+
              9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1) := by
  have hw : 4≤(R 0).length := by omega
  have hmargin : r+n<(R 0).length := by omega
  have hlast : rightCell k R 8 0=18 := by
    have value := hrun (n-1) (by omega)
    have index : 8+r+(n-1)=4+(R 0).length := by omega
    simpa only [rightCell,Nat.add_zero,index] using value
  have terminal := returning_fourth_last_eighteen_terminal_profile
    k R hk h hw hlast
  have nine : ∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=9 := by
    rcases returning_phase_eight_eighteen_interval_predecessor
      k R hk h r n (by omega) hmargin hrun with nine | eighteen
    · exact nine.1
    · have value := eighteen.1 (n-1) (by omega)
      have index : 8+r+1+(n-1)=4+(R 0).length+1 := by omega
      have contradiction : rightCell k R 7 1=18 := by
        simpa only [rightCell,index] using value
      omega
  have inlet : cell (fullRow k R 7) (8+r+1)=9 := by
    simpa only [Nat.add_zero] using nine 0 (by omega)
  have profile := returning_phase_eight_eighteen_interval_nine_exact_profile
    k R hk h r n hn hmargin hrun inlet
  rcases profile.2 with ⟨d,hd,lift⟩
  have source_index : 8+r+n=4+(R 0).length+1 := by omega
  have exit_index : 8+r+n+1=4+(R 0).length+2 := by omega
  have endpoint :
      rightHigh k R 6 1=rightLow k R 6 2 ∧
      rightCell k R 6 1=(if n%2=0 then d else 9-d)+9*rightLow k R 6 2 := by
    have at_end := lift n (by omega)
    constructor
    · simpa only [rightHigh,rightLow,source_index,exit_index] using at_end.1
    · simpa only [rightCell,rightLow,source_index,exit_index] using at_end.2.1
  have reverse3 : rightHigh k R 6 3=(rightCell k R 6 3+1)/10 := by
    have end_bit : rightHigh k R 6 4=1 := high_end k R hk h 6
    have step := high_step k R hk h 6 3 (by omega)
    change rightHigh k R 6 3=(rightCell k R 6 3+rightHigh k R 6 4)/10 at step
    simpa only [end_bit] using step
  have source_sync :
      (rightCell k R 6 1+rightHigh k R 6 2)/10=rightLow k R 6 2 := by
    have step := high_step k R hk h 6 1 (by omega)
    change rightHigh k R 6 1=(rightCell k R 6 1+rightHigh k R 6 2)/10 at step
    rw [← step]
    exact endpoint.1
  have arms :
      (rightCell k R 7 2=2 ∧ rightCell k R 7 3=5) ∨
      (rightCell k R 7 2=7 ∧ rightCell k R 7 3=7) := by
    rcases terminal.2.2.2.2 with a | b
    · exact Or.inl ⟨a.1,a.2.1⟩
    · exact Or.inr ⟨b.1,b.2.1⟩
  have normalized := endpoint_fiber
    (rightCell k R 6 1) (rightCell k R 6 2) (rightCell k R 6 3)
    (rightLow k R 6 2) (rightHigh k R 6 2)
    (rightLow k R 6 3) (rightHigh k R 6 3)
    (rightCell k R 7 2) (rightCell k R 7 3)
    (if n%2=0 then d else 9-d)
    (cell_le k R hk h 6 1) (cell_le k R hk h 6 2)
    (low_le k R hk h 6 2) (high_six_le k R hk h 2)
    (low_le k R hk h 6 3) (high_six_le k R hk h 3)
    (high_step k R hk h 6 2 (by omega))
    (low_step k R hk h 6 2 (by omega))
    reverse3 (six_last_fiber k R hk h (by omega))
    source_sync endpoint.2
    (row_six k R hk h 1 (by omega))
    (row_six k R hk h 2 (by omega)) arms
  have restricted : if n%2=0 then d=1 ∨ d=4 else d=8 ∨ d=5 := by
    by_cases parity : n%2=0
    · simpa only [parity,ite_true] using normalized
    · simp only [parity,ite_false] at normalized ⊢
      rcases normalized with one | four
      · left; omega
      · right; omega
  have range : 1≤d ∧ d≤8 := by
    by_cases parity : n%2=0
    · simp only [parity,ite_true] at restricted
      rcases restricted with one | four <;> omega
    · simp only [parity,ite_false] at restricted
      rcases restricted with eight | five <;> omega
  refine ⟨nine,d,range.1,range.2,restricted,?_⟩
  intro i hi
  exact ⟨(lift i hi).1,(lift i hi).2.1⟩

/-- Every one of the n+1 phase-six source coefficients in this supplied
right-anchored interval is different from nine, including i=n. -/
theorem returning_right_anchored_eighteen_interval_no_nines
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3≤n) (hanchor : r+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :
    ∀ i, i≤n → cell (fullRow k R 6) (8+r+i)≠9 := by
  rcases (returning_right_anchored_eighteen_interval_profile
    k R hk h r n hn hanchor hrun).2 with ⟨d,hd0,hd8,_hdparity,lift⟩
  intro i hi hnine
  have value := (lift i hi).2
  by_cases parity : i%2=0
  · simp only [parity,ite_true] at value
    omega
  · simp only [parity,ite_false] at value
    omega

/-- The initial actual phase-six coefficient has a nonzero residue whose
two possible values are fixed by the parity of the supplied interval. -/
theorem returning_right_anchored_eighteen_interval_start_residue
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3≤n) (hanchor : r+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :
    cell (fullRow k R 6) (8+r)%9≠0 ∧
      (if n%2=0 then
        cell (fullRow k R 6) (8+r)%9=1 ∨
        cell (fullRow k R 6) (8+r)%9=4
       else
        cell (fullRow k R 6) (8+r)%9=8 ∨
        cell (fullRow k R 6) (8+r)%9=5) := by
  rcases (returning_right_anchored_eighteen_interval_profile
    k R hk h r n hn hanchor hrun).2 with ⟨d,hd0,hd8,hdparity,lift⟩
  have start := (lift 0 (by omega)).2
  change cell (fullRow k R 6) (8+r)=d+
    9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+1) at start
  have residue : cell (fullRow k R 6) (8+r)%9=d := by
    rw [start,Nat.add_mod,Nat.mul_mod]
    simp only [Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,
      Nat.mod_eq_of_lt (show d<9 by omega)]
  exact ⟨by omega,by simpa only [residue] using hdparity⟩

end NeutralNineCap.EightBulkRightAnchoredEighteenProfile

#print axioms NeutralNineCap.EightBulkRightAnchoredEighteenProfile.returning_fourth_last_eighteen_terminal_profile
#print axioms NeutralNineCap.EightBulkRightAnchoredEighteenProfile.returning_right_anchored_eighteen_interval_profile
#print axioms NeutralNineCap.EightBulkRightAnchoredEighteenProfile.returning_right_anchored_eighteen_interval_no_nines
#print axioms NeutralNineCap.EightBulkRightAnchoredEighteenProfile.returning_right_anchored_eighteen_interval_start_residue
