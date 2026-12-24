import P196.UniformCapLeftTailDynamics.RootEightClosingSixLowNext
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTwelveThirteen
import Lean.PrivateName

/-! The surviving low-Q2 continuation removes seventh values seven
and eight from the same conditional closing-six root family. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningSixthInternal OpeningThirdInternal
open OpeningSixthContinuationInternal ClosingSixCoupling ClosingSixLowNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "existingClosingSixOpeningPrefixLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventh
    `UniformCapLeftTailDynamics.opening_prefix_last))

macro "existingClosingSixShiftedLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.shifted_last))

macro "existingClosingSixAlignedLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.aligned_last))

private theorem seventh_six_scalar (p a r b : Nat)
    (hp : p∈[6,7,8]) (ha : a≤1) (hb : b≤1)
    (hr : r=2+(p+a)/10+(p+1)%10)
    (hlast : 9=(r+b)%10+r%10) : p=6 := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with hp|hp|hp
  · exact hp
  · rw [hp] at hr
    have hq : (7+a)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hq] at hr
    have hr10 : r=10 := by omega
    rw [hr10] at hlast
    omega
  · rw [hp] at hr
    have hq : (8+a)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hq] at hr
    have hr11 : r=11 := by omega
    rw [hr11] at hlast
    omega

theorem returning_left_root_eight_fifth_six_twelve_seventh_six
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[12,6,0,8,6,2])
    (hin1 : exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn=1) :
    P0.getLastD 0=6 ∧
    exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn=0 ∧
    Q 4=prefix4 (Q 4)++[7,5,14,14] ∧
    Q 5=prefix3 (Q 5)++[12,10,10] ∧
    exitCarry (prefix3 (Q 5)) (tableFrame 5).lowIn=1 := by
  let R := prefix5 (Q 1)
  let B := N152CarrySeparation.NeutralRunInverse.aligned R 1 0
  let C := lowNinePrefix B
  let U := N152CarrySeparation.NeutralRunInverse.aligned C 1 0
  let k := exitCarry C 1
  let V := sevenPrefix U k
  have ht := returning_left_root_eight_fifth_six_twelve_low_next Q h P0 hroot hin1
  rcases ht with ⟨hrow2,hprefix2,hBexit,hRrev,hrow3,hprefix3,hk,hCrev,
    hrow4,hprefix4,hrow5,hprefix5,hR,hB,hC,hU,hV⟩
  change Q 3=C++[3,12,16,16] at hrow3
  change prefix4 (Q 3)=C at hprefix3
  change Q 4=U++[7+k,5,14,14] at hrow4
  change prefix4 (Q 4)=U at hprefix4
  change Q 5=V++[12+k,10,10] at hrow5
  change prefix3 (Q 5)=V at hprefix5
  change exitCarry B 0=0 at hBexit
  change k≤1 at hk
  change bounded R at hR
  change bounded B at hB
  change bounded C at hC
  have hwidth : 5≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hs4 : prefix3 (Q 4)=U++[7+k] ∧
      tail2 (Q 4)=5 ∧ tail1 (Q 4)=14 ∧ tail0 (Q 4)=14 := by
    rw [hrow4]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      opening_append_tails (U++[7+k]) 5 14 14
  have hs5 : prefix3 (Q 5)=V ∧
      tail2 (Q 5)=12+k ∧ tail1 (Q 5)=10 ∧ tail0 (Q 5)=10 := by
    rw [hrow5]
    exact opening_append_tails V (12+k) 10 10
  have hpin := returning_phase5_twelve_thirteen_pins Q h hwidth k hk
    hs4.2.2.1 hs4.2.2.2 hs5.2.1 hs5.2.2.1 hs5.2.2.2
  have hCzero : exitCarry C 1=0 := hpin.1
  have hCne : C≠[] := by
    intro he
    have hh := congrArg List.length he
    simp [C,lowNinePrefix,digits_length] at hh
  have hCs := opening_split_last C hCne
  have hCquot : (C.getLastD 0+exitCarry C.dropLast 1)/10=0 := by
    have hh := hCzero
    rw [hCs,exit_append] at hh
    exact hh
  have hCsmall : C.getLastD 0≤9 := by omega
  obtain ⟨S,_,_,_,_,_,hrow1,hP0,_⟩ :=
    returning_left_root_eight_fifth_six_twelve_prefix_coupling Q h P0 hroot
  have hRimage : R=openingPrefix P0 := by
    dsimp only [R]
    rw [hrow1]
    simp only [prefix5,prefix4,prefix3,List.dropLast_append_cons,
      List.dropLast_cons₂,List.dropLast_single,List.append_nil]
  have hRne : R≠[] := by
    intro he
    have hh := congrArg List.length he
    rw [hRimage] at hh
    simp [openingPrefix,digits_length] at hh
  have hBne : B≠[] := by
    intro he
    have hh := congrArg List.length he
    have hzero : R.length=0 := by
      simpa [B,N152CarrySeparation.NeutralRunInverse.aligned,digits_length] using hh
    exact hRne (List.eq_nil_of_length_eq_zero hzero)
  have hBs := opening_split_last B hBne
  have hBquot : (B.getLastD 0+exitCarry B.dropLast 0)/10=0 := by
    have hh := hBexit
    rw [hBs,exit_append] at hh
    exact hh
  have hBsmall : B.getLastD 0≤9 := by omega
  have hClast := existingClosingSixShiftedLast B 0 1 9
    (4+exitCarry B.reverse 1) hBne
  change C.getLastD 0=9+(B.getLastD 0+1)%10 at hClast
  have hB9 : B.getLastD 0=9 := by omega
  have hBl := existingClosingSixAlignedLast R 1 0 hRne
  change B.getLastD 0=
    (R.getLastD 0+exitCarry R.dropLast 1)%10+(R.getLastD 0+0)%10 at hBl
  rw [hB9,Nat.add_zero] at hBl
  have hseven := returning_left_root_eight_fifth_six_twelve_seventh Q h P0 hroot
  have hmask := hseven.2.2.2 hin1
  have hPs := opening_split_last P0 hseven.1
  have hPd : bounded P0.dropLast := by
    intro x hx
    apply hP0 x
    rw [hPs]
    exact List.mem_append_left _ hx
  have hRd : bounded R.dropLast := by
    intro x hx
    apply hR x
    rw [opening_split_last R hRne]
    exact List.mem_append_left _ hx
  have ha : exitCarry P0.dropLast 1≤1 := exit_bound _ 1 (by decide) hPd
  have hb : exitCarry R.dropLast 1≤1 := exit_bound _ 1 (by decide) hRd
  have hPport : exitCarry P0 1=
      (P0.getLastD 0+exitCarry P0.dropLast 1)/10 := by
    have he := congrArg (fun L : List Nat => exitCarry L 1) hPs
    dsimp only at he
    rw [exit_append] at he
    exact he
  have hRlast : R.getLastD 0=
      2+exitCarry P0 1+(P0.getLastD 0+1)%10 := by
    rw [hRimage]
    exact existingClosingSixOpeningPrefixLast P0 hseven.1
  rw [hPport] at hRlast
  have hp6 := seventh_six_scalar (P0.getLastD 0) (exitCarry P0.dropLast 1)
    (R.getLastD 0) (exitCarry R.dropLast 1) hmask ha hb hRlast hBl
  have hport3 : exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn=0 := by
    rw [hprefix3]
    exact hCzero
  have hrow4' : Q 4=prefix4 (Q 4)++[7,5,14,14] := by
    rw [hprefix4]
    simpa only [hpin.1,Nat.add_zero] using hrow4
  have hrow5' : Q 5=prefix3 (Q 5)++[12,10,10] := by
    rw [hprefix5]
    simpa only [hpin.1,Nat.add_zero] using hrow5
  exact ⟨hp6,hport3,hrow4',hrow5',hpin.2.1⟩

theorem checked_left_root_eight_fifth_six_twelve_seventh_six
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : (rowFn rows) 0=P0++[12,6,0,8,6,2])
    (hin1 : exitCarry (prefix5 ((rowFn rows) 1)) (tableFrame 1).lowIn=1) :
    P0.getLastD 0=6 ∧
    exitCarry (prefix4 ((rowFn rows) 3)) (tableFrame 3).lowIn=0 ∧
    (rowFn rows) 4=prefix4 ((rowFn rows) 4)++[7,5,14,14] ∧
    (rowFn rows) 5=prefix3 ((rowFn rows) 5)++[12,10,10] ∧
    exitCarry (prefix3 ((rowFn rows) 5)) (tableFrame 5).lowIn=1 :=
  returning_left_root_eight_fifth_six_twelve_seventh_six (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot hin1

#print axioms returning_left_root_eight_fifth_six_twelve_seventh_six
#print axioms checked_left_root_eight_fifth_six_twelve_seventh_six
end UniformCapLeftTailDynamics
