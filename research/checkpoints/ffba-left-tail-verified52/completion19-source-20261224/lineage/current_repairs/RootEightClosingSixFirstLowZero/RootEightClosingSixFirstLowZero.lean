import P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowPrefix
import P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
import P196.UniformCapLeftTailDynamics.RootEightClosingOneArithmetic
import Lean.PrivateName

/-! The zero phase-three prefix exit in the SAME first-low branch
forces a paired actual root-seventh coefficient and root-prefix exit.
No new return is assigned to an image prefix. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningSixthInternal OpeningThirdInternal
open ClosingSixCoupling ClosingSixFirstLow
open RootEightClosingOneArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "existingFirstLowOpeningPrefixLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventh
    `UniformCapLeftTailDynamics.opening_prefix_last))

macro "existingFirstLowShiftedLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.shifted_last))

macro "existingFirstLowAlignedLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.aligned_last))

private theorem eight_shift_zero_last (b d c t e : Nat)
    (hb4 : 4≤b) (hb18 : b≤18) (hd : d≤1)
    (hc : c=(b+d)/10) (ht : t=8+c+(b+1)%10)
    (hzero : (t+e)/10=0) : b=9 := by
  have ht9 : t≤9 := by omega
  by_cases hb8 : b≤8
  · have hm : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at ht
    omega
  · have hb9 : 9≤b := by omega
    by_cases heq : b=9
    · exact heq
    · have hb10 : 10≤b := by omega
      have hq : (b+d)/10=1 := by omega
      have hm : (b+1)%10=b-9 := by omega
      rw [hq] at hc
      rw [hm] at ht
      omega

theorem returning_left_root_eight_fifth_six_twelve_first_low_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[12,6,0,8,6,2])
    (hin1 : exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn=0)
    (hzero : exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn=0) :
    P0≠[] ∧
    ((P0.getLastD 0=1 ∧ exitCarry P0 (tableFrame 0).lowIn=0) ∨
     (P0.getLastD 0=10 ∧ exitCarry P0 (tableFrame 0).lowIn=1)) ∧
    (prefix5 (Q 1)).getLastD 0=4 ∧
    exitCarry (prefix5 (Q 1)).dropLast (tableFrame 1).lowIn=1 ∧
    (prefix5 (Q 2)).getLastD 0=9 := by
  let R := prefix5 (Q 1)
  let B := N152CarrySeparation.NeutralRunInverse.aligned R 1 0
  let C := phase2Prefix B
  let r := R.getLastD 0
  let a := exitCarry R.dropLast 1
  let b := B.getLastD 0
  let p := P0.getLastD 0
  let d := exitCarry P0.dropLast 1
  have ht := returning_left_root_eight_fifth_six_twelve_first_low_prefix
    Q h P0 hroot hin1
  rcases ht with ⟨hRimage,hrow1,hRexit,hrow2,hprefix2,hc,hRrev,
    hrow3,hprefix3,hk,hCrev,hrow4,hprefix4,hrow5,hprefix5,hout5,
    hkzero,hRb,hBb,hCb,hDb,hEb⟩
  change R=openingPrefix P0 at hRimage
  change exitCarry R 1=0 at hRexit
  change exitCarry R.reverse 0=1 at hRrev
  change prefix5 (Q 2)=B at hprefix2
  change prefix4 (Q 3)=C at hprefix3
  change bounded R at hRb
  change bounded B at hBb
  change bounded C at hCb
  have hCzero : exitCarry C 1=0 := by
    rw [hprefix3] at hzero
    exact hzero
  have hPne : P0≠[] := by
    intro he
    have hh := hRrev
    rw [hRimage,he] at hh
    change 0=1 at hh
    omega
  have hRne : R≠[] := by
    intro he
    have hh := hRrev
    rw [he] at hh
    change 0=1 at hh
    omega
  have hBne : B≠[] := by
    intro he
    have hh := hCzero
    change exitCarry (phase2Prefix B) 1=0 at hh
    rw [he] at hh
    change 1=0 at hh
    omega
  have hCne : C≠[] := by
    intro he
    have hh := congrArg List.length he
    simp [C,phase2Prefix,digits_length] at hh
  have hPs := opening_split_last P0 hPne
  have hRs := opening_split_last R hRne
  have hBs := opening_split_last B hBne
  have hCs := opening_split_last C hCne
  have hRdrop : bounded R.dropLast := by
    intro x hx
    apply hRb x
    rw [hRs]
    exact List.mem_append_left _ hx
  have ha : a≤1 := exit_bound R.dropLast 1 (by decide) hRdrop
  have hRquot : (r+a)/10=0 := by
    have hh := hRexit
    rw [hRs,exit_append] at hh
    exact hh
  have hra : r+a<10 := by omega
  have hrsmall : r<10 := by omega
  have hRlast : r=2+exitCarry P0 1+(p+1)%10 := by
    change R.getLastD 0=2+exitCarry P0 1+(P0.getLastD 0+1)%10
    rw [hRimage]
    exact existingFirstLowOpeningPrefixLast P0 hPne
  have hr2 : 2≤r := by omega
  have hBlast := existingFirstLowAlignedLast R 1 0 hRne
  change b=(r+a)%10+(r+0)%10 at hBlast
  rw [Nat.add_zero,Nat.mod_eq_of_lt hra,Nat.mod_eq_of_lt hrsmall] at hBlast
  have hb4 : 4≤b := by omega
  have hb18 : b≤18 := by
    apply hBb b
    rw [hBs]
    simp [b]
  have hBdrop : bounded B.dropLast := by
    intro x hx
    apply hBb x
    rw [hBs]
    exact List.mem_append_left _ hx
  have hbd : exitCarry B.dropLast 0≤1 :=
    exit_bound B.dropLast 0 (by decide) hBdrop
  have hBquot : exitCarry B 0=(b+exitCarry B.dropLast 0)/10 := by
    have he := congrArg (fun L : List Nat => exitCarry L 0) hBs
    dsimp only at he
    rw [exit_append] at he
    exact he
  have hClast := existingFirstLowShiftedLast B 0 1
    (8+exitCarry B 0) (4+exitCarry B.reverse 1) hBne
  change C.getLastD 0=8+exitCarry B 0+(b+1)%10 at hClast
  have hCquot : (C.getLastD 0+exitCarry C.dropLast 1)/10=0 := by
    have hh := hCzero
    rw [hCs,exit_append] at hh
    exact hh
  have hb9 : b=9 := eight_shift_zero_last b (exitCarry B.dropLast 0)
    (exitCarry B 0) (C.getLastD 0) (exitCarry C.dropLast 1)
    hb4 hb18 hbd hBquot hClast hCquot
  have hr4 : r=4 ∧ a=1 := by omega
  obtain ⟨S,_,_,_,_,_,_,hP0,_⟩ :=
    returning_left_root_eight_fifth_six_twelve_prefix_coupling Q h P0 hroot
  have hp18 : p≤18 := by
    apply hP0 p
    rw [hPs]
    simp [p]
  have hPdrop : bounded P0.dropLast := by
    intro x hx
    apply hP0 x
    rw [hPs]
    exact List.mem_append_left _ hx
  have hd : d≤1 := exit_bound P0.dropLast 1 (by decide) hPdrop
  have hPquot : exitCarry P0 1=(p+d)/10 := by
    have he := congrArg (fun L : List Nat => exitCarry L 1) hPs
    dsimp only at he
    rw [exit_append] at he
    exact he
  have hsum : (p+d)/10+(p+1)%10=2 := by
    have hh := hRlast
    rw [hPquot,hr4.1] at hh
    omega
  have hmask : p=1 ∨ p=10 :=
    existingRootEightClosingDigitPreimage p d 1 hp18 hd (by decide) (Or.inr hsum)
  have hpaired : (p=1 ∧ exitCarry P0 1=0) ∨
      (p=10 ∧ exitCarry P0 1=1) := by
    rcases hmask with hp|hp
    · left
      refine ⟨hp,?_⟩
      rw [hPquot,hp]
      exact Nat.div_eq_of_lt (by omega)
    · right
      refine ⟨hp,?_⟩
      rw [hPquot,hp]
      omega
  refine ⟨hPne,hpaired,hr4.1,hr4.2,?_⟩
  rw [hprefix2]
  exact hb9

theorem checked_left_root_eight_fifth_six_twelve_first_low_zero
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[12,6,0,8,6,2])
    (hin1 : exitCarry (prefix5 (rowFn rows 1)) (tableFrame 1).lowIn=0)
    (hzero : exitCarry (prefix4 (rowFn rows 3)) (tableFrame 3).lowIn=0) :
    P0≠[] ∧
    ((P0.getLastD 0=1 ∧ exitCarry P0 (tableFrame 0).lowIn=0) ∨
     (P0.getLastD 0=10 ∧ exitCarry P0 (tableFrame 0).lowIn=1)) ∧
    (prefix5 (rowFn rows 1)).getLastD 0=4 ∧
    exitCarry (prefix5 (rowFn rows 1)).dropLast (tableFrame 1).lowIn=1 ∧
    (prefix5 (rowFn rows 2)).getLastD 0=9 :=
  returning_left_root_eight_fifth_six_twelve_first_low_zero (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot hin1 hzero

#print axioms returning_left_root_eight_fifth_six_twelve_first_low_zero
#print axioms checked_left_root_eight_fifth_six_twelve_first_low_zero
end UniformCapLeftTailDynamics
