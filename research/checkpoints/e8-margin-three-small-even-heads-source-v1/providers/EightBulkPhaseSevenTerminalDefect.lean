import P196.NeutralNineCap.EightBulkLocalColumns
import P196.NeutralNineCap.EightBulkEvenTerminalBoundary

/-! A necessary terminal profile for one SAME positive E8 return.
Write w=(R 0).length and N=8+w. The phase-seven last cap coefficient
is at N-1; the phase-eight coefficient used with it is at N-2.
The proof retains the actual forward scans and the original phase-seven
crop. Raw terminal columns are read from full window equalities.

The resulting two alternatives are necessary conditions, not witnesses.
No interval occurrence or global cap exclusion is assumed or asserted.
For w=1, phase-eight N-2=7 is a bulk coordinate, not a cap coordinate.
SOURCE ONLY: this new module has not been compiled.
-/
namespace NeutralNineCap.EightBulkPhaseSevenTerminalDefect

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEvenTerminalBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingSevenTerminalEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))

macro "existingSevenTerminalWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

macro "existingSevenTerminalPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingSevenTerminalCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

macro "existingSevenTerminalLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))

macro "existingSevenTerminalLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))

macro "existingSevenTerminalHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

macro "existingSevenTerminalAppendGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))

macro "existingSevenTerminalMiddleGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.middle_get))

macro "existingSevenTerminalZipTerminal" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkEvenTerminalBoundary
    `NeutralNineCap.EightBulkEvenTerminalBoundary.zip_prefix_terminal))

macro "existingSevenTerminalAppendLeft" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_left))

/-- Last complete-row coefficient, at N-1. -/
def lastCell (k : Nat) (R : Nat → List Nat) (u : Nat) : Nat :=
  cell (fullRow k R u) (7+(R 0).length)

def lastLow (k : Nat) (R : Nat → List Nat) (u : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn (7+(R 0).length)

/-- Actual forward exit at the complete source length N. -/
def endLow (k : Nat) (R : Nat → List Nat) (u : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn (8+(R 0).length)

/-- N-2; this is a cap coordinate only when w is at least two. -/
def penultimateCell (k : Nat) (R : Nat → List Nat) (u : Nat) : Nat :=
  cell (fullRow k R u) (6+(R 0).length)

def penultimateLow (k : Nat) (R : Nat → List Nat) (u : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn (6+(R 0).length)

private theorem actual_length (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u : Nat) :
    (fullRow k R u).length=8+(R 0).length := by
  have hw : (word u).length=8 := (existingSevenTerminalPorts u).1
  have hp := existingSevenTerminalWidth k R hk h u
  simp only [fullRow,List.length_append,hw,hp]

private theorem actual_exit (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u : Nat) :
    endLow k R u=exitCarry (fullRow k R u) (lowIn u) := by
  unfold endLow
  rw [← actual_length k R hk h u]
  simpa only [lowAt,List.take_length]

private theorem actual_high_end (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u : Nat) :
    highAt (fullRow k R u) (rightFrameAt u).highIn (8+(R 0).length)=
      (rightFrameAt u).highIn := by
  rw [← actual_length k R hk h u]
  simp only [highAt,List.drop_length,List.reverse_nil,exitCarry]

private theorem actual_low_last (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u : Nat) :
    endLow k R u=(lastCell k R u+lastLow k R u)/10 := by
  have hlen := actual_length k R hk h u
  have hs := existingSevenTerminalLowSucc (fullRow k R u)
    (rightFrameAt u).lowIn (7+(R 0).length) (by omega)
  have hi : 7+(R 0).length+1=8+(R 0).length := by omega
  simpa only [endLow,lastCell,lastLow,hi] using hs

private theorem reverse_head_at_last (Q : List Nat) (j : Nat)
    (hlen : Q.length=j+1) : Q.reverse.headD 0=cell Q j := by
  cases hr : Q.reverse with
  | nil =>
    have hQ : Q=[] := by
      have hh := congrArg List.reverse hr
      simpa only [List.reverse_reverse,List.reverse_nil] using hh
    rw [hQ] at hlen
    simp only [List.length_nil] at hlen
    omega
  | cons a P =>
    have hQ : Q=P.reverse++[a] := by
      have hh := congrArg List.reverse hr
      simpa only [List.reverse_reverse,List.reverse_cons] using hh
    have hj : P.reverse.length=j := by
      have hh := congrArg List.length hQ
      simp only [List.length_append,List.length_cons,List.length_nil] at hh
      omega
    have hc := existingSevenTerminalAppendGet P.reverse [a] 0
    rw [hj,Nat.add_zero] at hc
    have hcell : cell Q j=a := by
      rw [hQ]
      exact hc
    rw [hr]
    exact hcell.symm

private theorem drop_head_cell (Q : List Nat) (j : Nat) :
    (Q.drop j).headD 0=Q.getD j 0 := by
  induction Q generalizing j with
  | nil => cases j <;> rfl
  | cons a Q ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

private theorem odd_raw_cell (Q : List Nat) (li hi a b : Nat) :
    (window Q li hi [a] [] [b]).getD Q.length 0=a+b := by
  have hz := existingSevenTerminalZipTerminal
    (digits Q li) (digits Q.reverse hi).reverse a b [] []
    (by simp only [digits_length,List.length_reverse])
  have hd : ((window Q li hi [a] [] [b]).drop Q.length).headD 0=a+b := by
    simpa only [window,List.nil_append,digits_length] using hz
  rw [drop_head_cell] at hd
  exact hd

private theorem odd_raw_output (F : Frame) (Q : List Nat) (b : Nat)
    (hli : F.lowIn≤1) (hQ : bounded Q)
    (hf : F.lowHead0=[b] ∧ F.lowHead1=[b+1] ∧
      F.highLeft0=[] ∧ F.highLeft1=[] ∧
      F.highRight0=[b] ∧ F.highRight1=[b]) :
    (frameWindow F Q).getD Q.length 0=b+b+exitCarry Q F.lowIn := by
  have he : exitCarry Q F.lowIn≤1 := exit_bound Q F.lowIn hli hQ
  have hpad : (if exitCarry Q F.lowIn=0 then F.lowHead0 else F.lowHead1)=
      [b+exitCarry Q F.lowIn] := by
    have hb : exitCarry Q F.lowIn=0 ∨ exitCarry Q F.lowIn=1 := by omega
    rcases hb with hb | hb
    · simpa only [hb,ite_true,Nat.add_zero] using hf.1
    · simpa only [hb,Nat.one_ne_zero,ite_false] using hf.2.1
  have hwin : frameWindow F Q=
      window Q F.lowIn F.highIn [b+exitCarry Q F.lowIn] [] [b] := by
    simp only [frameWindow,hpad,hf.2.2.1,hf.2.2.2.1,
      hf.2.2.2.2.1,hf.2.2.2.2.2,ite_self]
  rw [hwin,odd_raw_cell]
  omega

private theorem actual_even_terminal (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) (u : Nat)
    (hleft : (tableFrame (u%76)).targetLeft.length=0)
    (heven : (tableFrame (u%76)).highLeft0.length=1) :
    (tableFrame (u%76)).targetRight.headD 0=
      (tableFrame (u%76)).lowHead0.headD 0+endLow k R u+
        (lastCell k R u+(tableFrame (u%76)).highIn)%10 := by
  have hp := existingSevenTerminalWidth k R hk h u
  have hlen := actual_length k R hk h u
  have hnext := actual_length k R hk h (u+1)
  have ht := even_edge_last_output u (periodicRow (304*k) R u)
    (fullRow k R (u+1)) (by omega)
    (existingSevenTerminalEdge k R hk h u) hleft heven (by
      change (fullRow k R u).length=(fullRow k R (u+1)).length
      omega)
  have hr := reverse_head_at_last (fullRow k R u) (7+(R 0).length) (by omega)
  change (tableFrame (u%76)).targetRight.headD 0=
    (tableFrame (u%76)).lowHead0.headD 0+
      exitCarry (fullRow k R u) (lowIn u)+
      ((fullRow k R u).reverse.headD 0+(tableFrame (u%76)).highIn)%10 at ht
  rw [← actual_exit k R hk h u,hr] at ht
  exact ht

private theorem actual_crop_seven_raw (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    lastCell k R 8=10+endLow k R 7 := by
  have hedge := existingSevenTerminalEdge k R hk h 7
  have h7 := actual_length k R hk h 7
  have h8 := actual_length k R hk h 8
  have hr := odd_raw_output (rightFrameAt 7) (fullRow k R 7) 5
    (low_in_le 7) hedge.1 (by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
  have hc : (rightFrameAt 7).targetLeft.length=1 := rfl
  have ht := existingSevenTerminalMiddleGet (rightFrameAt 7).targetLeft
    (fullRow k R 8) (rightFrameAt 7).targetRight (7+(R 0).length) (by omega)
  have hi : (rightFrameAt 7).targetLeft.length+(7+(R 0).length)=
      (fullRow k R 7).length := by omega
  rw [hi] at ht
  have hh := congrArg (fun Q : List Nat => Q.getD (fullRow k R 7).length 0)
    hedge.2.2.1
  have hv : (frameWindow (rightFrameAt 7) (fullRow k R 7)).getD
      (fullRow k R 7).length 0=lastCell k R 8 := hh.trans ht
  rw [hv] at hr
  simpa only [actual_exit k R hk h 7] using hr

private theorem actual_nine_exit (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    endLow k R 9=0 := by
  have hedge := existingSevenTerminalEdge k R hk h 9
  have h9 := actual_length k R hk h 9
  have h10 := actual_length k R hk h 10
  have hr := odd_raw_output (rightFrameAt 9) (fullRow k R 9) 5
    (low_in_le 9) hedge.1 (by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
  have hout : frameWindow (rightFrameAt 9) (fullRow k R 9)=
      fullRow k R 10++[10] := by
    simpa only [show (rightFrameAt 9).targetLeft=[] from rfl,
      show (rightFrameAt 9).targetRight=[10] from rfl,List.nil_append]
      using hedge.2.2.1
  have ht := existingSevenTerminalAppendGet (fullRow k R 10) [10] 0
  simp only [Nat.add_zero] at ht
  have heqlen : (fullRow k R 10).length=(fullRow k R 9).length := by omega
  rw [heqlen] at ht
  rw [hout,ht] at hr
  have hex := actual_exit k R hk h 9
  change 10=5+5+exitCarry (fullRow k R 9) (rightFrameAt 9).lowIn at hr
  change endLow k R 9=exitCarry (fullRow k R 9) (rightFrameAt 9).lowIn at hex
  omega

private theorem five_terminal_fiber (a l : Nat) (ha : a≤18) (hl : l≤1)
    (ht : 5=(a+l)/10+(a+1)%10) : a=4 ∨ a=13 := by
  by_cases hs : a≤8
  · left
    omega
  · by_cases hn : a=9
    · subst a
      omega
    · right
      omega

private theorem odd_four_thirteen_fiber (a l b : Nat) (hl : l≤1)
    (hexit : (a+l)/10=0) (hrow : b=(a+l)%10+a%10)
    (hb : b=4 ∨ b=13) : (a=2 ∧ l=0) ∨ (a=6 ∧ l=1) := by
  have hsmall : a+l<10 := by omega
  have hlinear : b=2*a+l := by omega
  rcases hb with hb | hb
  · left
    constructor <;> omega
  · right
    constructor <;> omega

private theorem even_two_six_fiber (q r y : Nat) (hq : q≤18) (hr : r≤1)
    (hy : y=2 ∨ y=6) (he : y=(q+r)/10+(q+1)%10) :
    q=1 ∨ q=10 ∨ q=5 ∨ q=14 := by
  rcases hy with hy | hy
  · by_cases hs : q≤8
    · exact Or.inl (by omega)
    · by_cases hn : q=9
      · subst q
        omega
      · exact Or.inr (Or.inl (by omega))
  · by_cases hs : q≤8
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · by_cases hn : q=9
      · subst q
        omega
      · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- Scalar consequences of the actual phase-seven crop, phase-eight
terminal, phase-nine zero exit, and phase-ten literal-five terminal. -/
private theorem scalar_four_profile
    (a l e7 q r d8 l8 d9 l9 d10 l10 : Nat)
    (hl : l≤1) (he7 : e7≤1) (hq : q≤18) (hr : r≤1)
    (hl8 : l8≤1) (hl9 : l9≤1) (hd10 : d10≤18) (hl10 : l10≤1)
    (low7 : e7=(a+l)/10)
    (crop7 : q=(a+l)%10+a%10) (raw8 : d8=10+e7)
    (term8 : 1=(d8+l8)/10+d8%10) (low8 : l8=(q+r)/10)
    (even8 : d9=(d8+l8)%10+(q+d8/10)%10)
    (exit9 : (d9+l9)/10=0) (odd9 : d10=(d9+l9)%10+d9%10)
    (term10 : 5=(d10+l10)/10+(d10+1)%10) :
    e7=0 ∧ d8=10 ∧
      ((a=0 ∧ l=1 ∧ q=1) ∨ (a=5 ∧ l=0 ∧ q=10) ∨
        (a=2 ∧ l=1 ∧ q=5) ∨ (a=7 ∧ l=0 ∧ q=14)) := by
  have hfixed : e7=0 ∧ d8=10 := by omega
  have hcut : (a+l)/10=0 := by omega
  have hsmall : a+l<10 := by omega
  have hlinear : q=2*a+l := by omega
  have hd := five_terminal_fiber d10 l10 hd10 hl10 term10
  have hy := odd_four_thirteen_fiber d9 l9 d10 hl9 exit9 odd9 hd
  have hyval : d9=2 ∨ d9=6 := by
    rcases hy with hy | hy
    · exact Or.inl hy.1
    · exact Or.inr hy.1
  have hev : d9=(q+r)/10+(q+1)%10 := by
    have hh := even8
    rw [hfixed.2] at hh
    have hm : (10+l8)%10=l8 := by omega
    rw [hm] at hh
    change d9=l8+(q+1)%10 at hh
    simpa only [low8] using hh
  have hqs := even_two_six_fiber q r d9 hq hr hyval hev
  refine ⟨hfixed.1,hfixed.2,?_⟩
  rcases hqs with hq1 | hq10 | hq5 | hq14
  · exact Or.inl ⟨by omega,by omega,hq1⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega,hq10⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,hq5⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,hq14⟩))

private theorem actual_four_profile (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) :
    endLow k R 7=0 ∧ lastCell k R 8=10 ∧
      ((lastCell k R 7=0 ∧ lastLow k R 7=1 ∧ penultimateCell k R 8=1) ∨
        (lastCell k R 7=5 ∧ lastLow k R 7=0 ∧ penultimateCell k R 8=10) ∨
        (lastCell k R 7=2 ∧ lastLow k R 7=1 ∧ penultimateCell k R 8=5) ∨
        (lastCell k R 7=7 ∧ lastLow k R 7=0 ∧ penultimateCell k R 8=14)) := by
  have hedge (u : Nat) := existingSevenTerminalEdge k R hk h u
  have hlen (u : Nat) := actual_length k R hk h u
  have hcell (u j : Nat) : cell (fullRow k R u) j≤18 :=
    existingSevenTerminalCellBound _ (hedge u).1 j
  have hlow (u j : Nat) : lowAt (fullRow k R u) (rightFrameAt u).lowIn j≤1 :=
    existingSevenTerminalLowBound _ (hedge u).1 _ j (low_in_le u)
  have hnext : 7+(R 0).length+1=8+(R 0).length := by omega
  have hprev : 7+(R 0).length-1=6+(R 0).length := by omega
  have hnextprev : 6+(R 0).length+1=7+(R 0).length := by omega
  have he7 : highAt (fullRow k R 7) (rightFrameAt 7).highIn
      (8+(R 0).length)=0 := actual_high_end k R hk h 7
  have he8 : highAt (fullRow k R 8) (rightFrameAt 8).highIn
      (8+(R 0).length)=0 := actual_high_end k R hk h 8
  have he9 : highAt (fullRow k R 9) (rightFrameAt 9).highIn
      (8+(R 0).length)=0 := actual_high_end k R hk h 9
  have hh8 : highAt (fullRow k R 8) (rightFrameAt 8).highIn
      (7+(R 0).length)=lastCell k R 8/10 := by
    have hs := existingSevenTerminalHighSucc (fullRow k R 8)
      (rightFrameAt 8).highIn (7+(R 0).length) (by rw [hlen 8]; omega)
    simpa only [hnext,he8,Nat.add_zero,lastCell] using hs
  have hl8 : lastLow k R 8=(penultimateCell k R 8+penultimateLow k R 8)/10 := by
    have hs := existingSevenTerminalLowSucc (fullRow k R 8)
      (rightFrameAt 8).lowIn (6+(R 0).length) (by rw [hlen 8]; omega)
    simpa only [hnextprev,lastLow,penultimateCell,penultimateLow] using hs
  have row7 : penultimateCell k R 8=
      (lastCell k R 7+lastLow k R 7)%10+lastCell k R 7%10 := by
    have hc : (rightFrameAt 7).targetLeft.length=1 := rfl
    have hs := right_cap_interior_step 7 (7+(R 0).length)
      (fullRow k R 7) (fullRow k R 8) (hedge 7)
      (by omega) (by rw [hlen 7]; omega) (by rw [hc]; omega)
      (by rw [hc,hlen 8]; omega)
    change (fullRow k R 8).getD (7+(R 0).length-1) 0=
      (cell (fullRow k R 7) (7+(R 0).length)+
        lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (7+(R 0).length))%10+
      (cell (fullRow k R 7) (7+(R 0).length)+
        highAt (fullRow k R 7) (rightFrameAt 7).highIn (7+(R 0).length+1))%10 at hs
    simpa only [hprev,hnext,he7,Nat.add_zero,penultimateCell,lastCell,lastLow,cell]
      using hs
  have row8 : lastCell k R 9=
      (lastCell k R 8+lastLow k R 8)%10+
        (penultimateCell k R 8+lastCell k R 8/10)%10 := by
    have hc : (rightFrameAt 8).targetLeft.length=0 := rfl
    have hs := right_cap_interior_step 8 (7+(R 0).length)
      (fullRow k R 8) (fullRow k R 9) (hedge 8)
      (by omega) (by rw [hlen 8]; omega) (by rw [hc]; omega)
      (by rw [hc,hlen 9]; omega)
    change (fullRow k R 9).getD (7+(R 0).length-0) 0=
      (cell (fullRow k R 8) (7+(R 0).length)+
        lowAt (fullRow k R 8) (rightFrameAt 8).lowIn (7+(R 0).length))%10+
      (cell (fullRow k R 8) (7+(R 0).length-1)+
        highAt (fullRow k R 8) (rightFrameAt 8).highIn (7+(R 0).length))%10 at hs
    rw [hh8] at hs
    simpa only [Nat.sub_zero,hprev,penultimateCell,lastCell,lastLow,cell] using hs
  have row9 : lastCell k R 10=
      (lastCell k R 9+lastLow k R 9)%10+lastCell k R 9%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hs := right_cap_interior_step 9 (7+(R 0).length)
      (fullRow k R 9) (fullRow k R 10) (hedge 9)
      (by omega) (by rw [hlen 9]; omega) (by rw [hc]; omega)
      (by rw [hc,hlen 10]; omega)
    change (fullRow k R 10).getD (7+(R 0).length-0) 0=
      (cell (fullRow k R 9) (7+(R 0).length)+
        lowAt (fullRow k R 9) (rightFrameAt 9).lowIn (7+(R 0).length))%10+
      (cell (fullRow k R 9) (7+(R 0).length)+
        highAt (fullRow k R 9) (rightFrameAt 9).highIn (7+(R 0).length+1))%10 at hs
    simpa only [Nat.sub_zero,hnext,he9,Nat.add_zero,lastCell,lastLow,cell] using hs
  have term8 : 1=(lastCell k R 8+lastLow k R 8)/10+lastCell k R 8%10 := by
    have ht := actual_even_terminal k R hk h hw 8 (by rfl) (by rfl)
    change 5=4+endLow k R 8+(lastCell k R 8+0)%10 at ht
    have hl := actual_low_last k R hk h 8
    omega
  have term10 : 5=(lastCell k R 10+lastLow k R 10)/10+
      (lastCell k R 10+1)%10 := by
    have ht := actual_even_terminal k R hk h hw 10 (by rfl) (by rfl)
    change 5=0+endLow k R 10+(lastCell k R 10+1)%10 at ht
    simpa only [Nat.zero_add,actual_low_last k R hk h 10] using ht
  have exit9 : (lastCell k R 9+lastLow k R 9)/10=0 :=
    (actual_low_last k R hk h 9).symm.trans (actual_nine_exit k R hk h)
  exact scalar_four_profile
    (lastCell k R 7) (lastLow k R 7) (endLow k R 7)
    (penultimateCell k R 8) (penultimateLow k R 8)
    (lastCell k R 8) (lastLow k R 8) (lastCell k R 9) (lastLow k R 9)
    (lastCell k R 10) (lastLow k R 10)
    (hlow 7 _) (hlow 7 _) (hcell 8 _) (hlow 8 _)
    (hlow 8 _) (hlow 9 _) (hcell 10 _) (hlow 10 _)
    (actual_low_last k R hk h 7) row7 (actual_crop_seven_raw k R hk h)
    term8 hl8 row8 exit9 row9 term10

/-- The earlier accepted even-six terminal excludes the two small
phase-seven alternatives. The actual last even-six equation supplies
a nonnegative second remainder, so no extra width margin is introduced. -/
private theorem actual_phase_seven_last_lower
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) : 3≤lastCell k R 7 := by
  have hedge := existingSevenTerminalEdge k R hk h 6
  have hlen6 := actual_length k R hk h 6
  have hlen7 := actual_length k R hk h 7
  have ha : lastCell k R 6≤18 :=
    existingSevenTerminalCellBound _ hedge.1 _
  have hl : lastLow k R 6≤1 :=
    existingSevenTerminalLowBound _ hedge.1 _ _ (low_in_le 6)
  have ht := actual_even_terminal k R hk h hw 6 (by rfl) (by rfl)
  change 5=0+endLow k R 6+(lastCell k R 6+1)%10 at ht
  have hf : 5=(lastCell k R 6+lastLow k R 6)/10+
      (lastCell k R 6+1)%10 := by
    simpa only [Nat.zero_add,actual_low_last k R hk h 6] using ht
  have hd := five_terminal_fiber (lastCell k R 6) (lastLow k R 6) ha hl hf
  have hmin : 3≤(lastCell k R 6+lastLow k R 6)%10 := by
    rcases hd with hd | hd <;> omega
  have hc : (rightFrameAt 6).targetLeft.length=0 := rfl
  have hs := right_cap_interior_step 6 (7+(R 0).length)
    (fullRow k R 6) (fullRow k R 7) hedge
    (by omega) (by omega) (by rw [hc]; omega) (by rw [hc]; omega)
  change (fullRow k R 7).getD (7+(R 0).length-0) 0=
    (cell (fullRow k R 6) (7+(R 0).length)+
      lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (7+(R 0).length))%10+
    (cell (fullRow k R 6) (7+(R 0).length-1)+
      highAt (fullRow k R 6) (rightFrameAt 6).highIn (7+(R 0).length))%10 at hs
  have hrow : lastCell k R 7=(lastCell k R 6+lastLow k R 6)%10+
      (cell (fullRow k R 6) (7+(R 0).length-1)+
        highAt (fullRow k R 6) (rightFrameAt 6).highIn (7+(R 0).length))%10 := by
    simpa only [Nat.sub_zero,lastCell,lastLow,cell] using hs
  omega

/-- Necessary correlated terminal alternatives for the SAME return.
The last phase-seven cap coefficient is 5 or 7, its incoming low carry
and complete exit are zero, the last phase-eight coefficient is 10,
and the corresponding phase-eight N-2 coefficient is respectively 10 or 14.
The N-2 coefficient may lie in the bulk when the cap has width one. -/
theorem returning_phase_seven_terminal_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) :
    endLow k R 7=0 ∧ lastLow k R 7=0 ∧ lastCell k R 8=10 ∧
      ((lastCell k R 7=5 ∧ penultimateCell k R 8=10) ∨
        (lastCell k R 7=7 ∧ penultimateCell k R 8=14)) := by
  obtain ⟨he,hd,hcases⟩ := actual_four_profile k R hk h hw
  have hge := actual_phase_seven_last_lower k R hk h hw
  rcases hcases with hz | hf | ht | hs
  · omega
  · exact ⟨he,hf.2.1,hd,Or.inl ⟨hf.1,hf.2.2⟩⟩
  · omega
  · exact ⟨he,hs.2.1,hd,Or.inr ⟨hs.1,hs.2.2⟩⟩

/-- For width at least two, the forced non-nine defect is the last
internal cap coordinate i=w-1, with its value sharpened to 5 or 7. -/
theorem returning_last_internal_phase_seven_defect
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 2≤(R 0).length) :
    ∃ i, i=(R 0).length-1 ∧ 1≤i ∧ i<(R 0).length ∧
      (cell (fullRow k R 7) (8+i)=5 ∨ cell (fullRow k R 7) (8+i)=7) ∧
      cell (fullRow k R 7) (8+i)≠9 := by
  have hp := (returning_phase_seven_terminal_profile k R hk h (by omega)).2.2.2
  have hi : 8+((R 0).length-1)=7+(R 0).length := by omega
  have hx : cell (fullRow k R 7) (8+((R 0).length-1))=5 ∨
      cell (fullRow k R 7) (8+((R 0).length-1))=7 := by
    rw [hi]
    change lastCell k R 7=5 ∨ lastCell k R 7=7
    rcases hp with hp | hp
    · exact Or.inl hp.1
    · exact Or.inr hp.1
  refine ⟨(R 0).length-1,rfl,by omega,by omega,hx,?_⟩
  rcases hx with hx | hx <;> omega

/-- A supplied nonempty phase-eight all-eighteen interval needs one more
right margin than r+n<w: it cannot contain the forced N-2 value 10 or 14.
This is a conditional restriction, not an interval-occurrence theorem. -/
theorem returning_phase_eight_eighteen_interval_right_margin
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 0<n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :
    r+n+1<(R 0).length := by
  have hp := (returning_phase_seven_terminal_profile k R hk h (by omega)).2.2.2
  by_contra hbad
  have he : r+n+1=(R 0).length := by omega
  have hi : 8+r+(n-1)=6+(R 0).length := by omega
  have hlast := hrun (n-1) (by omega)
  have hq : penultimateCell k R 8=18 := by
    simpa only [hi,penultimateCell] using hlast
  rcases hp with hp | hp <;> omega

/-- The phase-eight bulk coordinate seven is exactly zero in the
accepted word. This boundary read does not use an interior-column law. -/
private theorem phase_eight_bulk_seven (k : Nat) (R : Nat → List Nat) :
    cell (fullRow k R 8) 7=0 := by
  have hlen : (word 8).length=8 := (existingSevenTerminalPorts 8).1
  have ha := existingSevenTerminalAppendLeft (word 8) (periodicRow (304*k) R 8)
    7 (by omega)
  have hz : (word 8).getD 7 0=0 := rfl
  exact ha.trans hz

/-- The width-one specialization conflicts with the exact phase-eight
bulk value at seven. This is a local consequence of the terminal profile,
not an additional assertion about other small widths or original 196. -/
theorem returning_width_one_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=1) : False := by
  have hp := (returning_phase_seven_terminal_profile k R hk h (by omega)).2.2.2
  have hzero : penultimateCell k R 8=0 := by
    simpa only [penultimateCell,hw] using phase_eight_bulk_seven k R
  rcases hp with hp | hp <;> omega

#print axioms returning_phase_seven_terminal_profile
#print axioms returning_last_internal_phase_seven_defect
#print axioms returning_phase_eight_eighteen_interval_right_margin
#print axioms returning_width_one_impossible

end NeutralNineCap.EightBulkPhaseSevenTerminalDefect
