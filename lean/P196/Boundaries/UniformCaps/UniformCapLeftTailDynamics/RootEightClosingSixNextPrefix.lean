import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingSixSeventh
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingSixNextPrefixEdges

/-! A paired next-row port restriction in the SAME returning family.
The root seventh is restricted only under its two actual prefix exits. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open ClosingSixCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem opening_seven_eight_split (A : List Nat) (r : Nat)
    (hA : bounded A) (hr : r=7 ∨ r=8) :
    ∃ B, openingPrefix (A++[r])=B++[r+3] := by
  have ha : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
  have hrsmall : r≤8 := by rcases hr with rfl|rfl <;> decide
  have hd : (r+exitCarry A 1)/10=0 := by omega
  have hm : (r+exitCarry A 1)%10=r+exitCarry A 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hhr : (r+1)/10=0 := by omega
  have hhm : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
  have hlo : digits (A++[r]) 1 =
      digits A 1++[r+exitCarry A 1] := by
    simp [digits_append,digits,hm]
  have hhi : (digits (A++[r]).reverse 1).reverse =
      (digits A.reverse 0).reverse++[r+1] := by
    simp [List.reverse_append,digits,hhr,hhm]
  have hlout : exitCarry (A++[r]) 1=0 := by
    simp [exit_append,exitCarry,hd]
  have hhout : exitCarry (A++[r]).reverse 1=exitCarry A.reverse 0 := by
    simp [List.reverse_append,exitCarry,hhr]
  let B := List.zipWith (·+·)
    (digits A 1++[r+exitCarry A 1])
    ((3+exitCarry A.reverse 0)::(digits A.reverse 0).reverse)
  refine ⟨B,?_⟩
  have hlen : (digits A 1++[r+exitCarry A 1]).length =
      ((3+exitCarry A.reverse 0)::(digits A.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2]) (l₂' := [r+1]) hlen
  have hadd : 2+(r+1)=r+3 := by omega
  unfold openingPrefix
  rw [hlo,hhi,hlout,hhout]
  simpa only [B,List.append_assoc,List.cons_append,List.nil_append,
    Nat.add_zero,List.zipWith_cons_cons,List.zipWith_nil_left,hadd] using hj

private theorem seven_eight_next_exit_zero (A : List Nat) (r : Nat)
    (hA : bounded A) (hr : r=7 ∨ r=8)
    (hR : bounded (openingPrefix (A++[r])))
    (hT : bounded (N152CarrySeparation.NeutralRunInverse.aligned
      (openingPrefix (A++[r])) 1 0)) :
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned
      (openingPrefix (A++[r])) 1 0) 0=0 := by
  obtain ⟨B,hBform⟩ := opening_seven_eight_split A r hA hr
  have hB : bounded B := by
    intro y hy
    apply hR y
    rw [hBform]
    exact List.mem_append_left _ hy
  have hb : exitCarry B 1≤1 := exit_bound B 1 (by decide) hB
  have hrange : 7≤r ∧ r≤8 := by rcases hr with rfl|rfl <;> omega
  have hq : (r+3)/10=1 := by omega
  have hform : N152CarrySeparation.NeutralRunInverse.aligned
      (openingPrefix (A++[r])) 1 0 =
      N152CarrySeparation.NeutralRunInverse.aligned B 1 1++
        [(r+3+exitCarry B 1)%10+(r+3)%10] := by
    rw [hBform,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hq]
  have hsmall : (r+3+exitCarry B 1)%10+(r+3)%10≤3 := by
    have hl : (r+3+exitCarry B 1)%10=r+3+exitCarry B 1-10 := by omega
    have hh : (r+3)%10=r+3-10 := by omega
    rw [hl,hh]
    omega
  have hprefix : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) := by
    intro y hy
    apply hT y
    rw [hform]
    exact List.mem_append_left _ hy
  have hp : exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0≤1 :=
    exit_bound _ 0 (by decide) hprefix
  rw [hform,exit_append]
  change (((r+3+exitCarry B 1)%10+(r+3)%10)+
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0)/10=0
  omega

/-- The next prefix is an aligned normalization of the SAME phase-one
prefix. If both actual phase-one and phase-two prefix-five exits are one,
the root seventh must be six. The phase-two inlet is zero. -/
theorem returning_left_root_eight_fifth_six_twelve_next_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[12,6,0,8,6,2])
    (hin1 : exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn=1) :
    prefix5 (Q 2)=
      N152CarrySeparation.NeutralRunInverse.aligned (prefix5 (Q 1)) 1 0 ∧
    exitCarry (prefix5 (Q 1)).reverse 0=1 ∧
    (exitCarry (prefix5 (Q 2)) (tableFrame 2).lowIn=1 →
      P0.getLastD 0=6) := by
  obtain ⟨S,_,_,_,_,_,hrow1,hPB,hRB⟩ :=
    returning_left_root_eight_fifth_six_twelve_prefix_coupling Q h P0 hroot
  have hprefix1 : prefix5 (Q 1)=openingPrefix P0 := by
    rw [hrow1]
    simp [prefix5,prefix4,prefix3,List.dropLast_append_cons]
  have hRport : exitCarry (openingPrefix P0) 1=1 := by
    rw [hprefix1] at hin1
    exact hin1
  have h1 := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at h1
  rw [hrow1] at h1
  obtain ⟨hrow2,hrev⟩ := phase1_nine_six_prefix (openingPrefix P0) (Q 2) hRport
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h1)
  have hprefix2 : prefix5 (Q 2)=
      N152CarrySeparation.NeutralRunInverse.aligned (openingPrefix P0) 1 0 := by
    rw [hrow2]
    simp [prefix5,prefix4,prefix3,List.dropLast_append_cons]
  have h2 := h 2 (by decide)
  change Accept (leftFrame (tableFrame 2) 0 8 16)
    (Q 2++[8,8]) (Q 3++[16,16]) at h2
  have hTB : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (openingPrefix P0) 1 0) := by
    intro y hy
    apply h2.1 y
    rw [hrow2]
    exact List.mem_append_left _ (List.mem_append_left _ hy)
  refine ⟨?_,?_,?_⟩
  · rw [hprefix1]
    exact hprefix2
  · rw [hprefix1]
    exact hrev
  · intro hin2
    have hseven := returning_left_root_eight_fifth_six_twelve_seventh Q h P0 hroot
    have hmask := hseven.2.2.2 hin1
    by_cases hsix : P0.getLastD 0=6
    · exact hsix
    · have hr : P0.getLastD 0=7 ∨ P0.getLastD 0=8 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hmask
        omega
      have hsplit := opening_split_last P0 hseven.1
      have hA : bounded P0.dropLast := by
        intro y hy
        apply hPB y
        rw [hsplit]
        exact List.mem_append_left _ hy
      have hRB' : bounded (openingPrefix (P0.dropLast++[P0.getLastD 0])) := by
        rw [←hsplit]
        exact hRB
      have hTB' : bounded (N152CarrySeparation.NeutralRunInverse.aligned
          (openingPrefix (P0.dropLast++[P0.getLastD 0])) 1 0) := by
        rw [←hsplit]
        exact hTB
      have hz := seven_eight_next_exit_zero P0.dropLast (P0.getLastD 0)
        hA hr hRB' hTB'
      rw [←hsplit,←hprefix2] at hz
      change exitCarry (prefix5 (Q 2)) 0=1 at hin2
      omega

theorem checked_left_root_eight_fifth_six_twelve_next_prefix
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[12,6,0,8,6,2])
    (hin1 : exitCarry (prefix5 (rowFn rows 1)) (tableFrame 1).lowIn=1) :
    prefix5 (rowFn rows 2)=
      N152CarrySeparation.NeutralRunInverse.aligned (prefix5 (rowFn rows 1)) 1 0 ∧
    exitCarry (prefix5 (rowFn rows 1)).reverse 0=1 ∧
    (exitCarry (prefix5 (rowFn rows 2)) (tableFrame 2).lowIn=1 →
      P0.getLastD 0=6) :=
  returning_left_root_eight_fifth_six_twelve_next_prefix (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot hin1

#print axioms returning_left_root_eight_fifth_six_twelve_next_prefix
#print axioms checked_left_root_eight_fifth_six_twelve_next_prefix
end UniformCapLeftTailDynamics
