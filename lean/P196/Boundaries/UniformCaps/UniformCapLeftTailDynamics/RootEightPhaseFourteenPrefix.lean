import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! The two complete physical edges after the phase13 zero-port word.
The phase14 terminal border and phase15 consumed head remain explicit. -/
namespace UniformCapLeftTailDynamics.PhaseFourteenPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase14Prefix (U : List Nat) : List Nat :=
  List.zipWith (·+·) (digits U 0++[8+exitCarry U 0])
    ((7+exitCarry U.reverse 0)::(digits U.reverse 0).reverse)

theorem phase14_eight_prefix (U A : List Nat)
    (h : Accept (leftFrame (tableFrame 14) 0 8 16)
      (U++[8,8]) (A++[16,16])) :
    phase14Prefix U=A++[16] := by
  have hU : bounded U := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry U 0≤1 := exit_bound U 0 (by decide) hU
  have hr : exitCarry U.reverse 0≤1 :=
    exit_bound U.reverse 0 (by decide) (by simpa [bounded] using hU)
  have hcq : (8+exitCarry U 0)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hcm : (8+exitCarry U 0)%10=8+exitCarry U 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : digits (U++[8,8]) 0=digits U 0++[8+exitCarry U 0,8] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (U++[8,8]).reverse 0).reverse=
      (digits U.reverse 0).reverse++[8,8] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (U++[8,8]).reverse 0=exitCarry U.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 14).lowIn=0 := rfl
  have hH0 : (tableFrame 14).highLeft0=[7] := rfl
  have hH1 : (tableFrame 14).highLeft1=[8] := rfl
  have hR : (tableFrame 14).highRight0=[] := rfl
  have hTL : (tableFrame 14).targetLeft=[] := rfl
  have hTR : (tableFrame 14).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (U++[8,8]).reverse 0=0 then
        (tableFrame 14).highLeft0 else (tableFrame 14).highLeft1)=
      [7+exitCarry U.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry U.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry U.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (U++[8,8]) 0 0 [8]
      [7+exitCarry U.reverse 0] []=A++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits U 0++[8+exitCarry U 0]).length=
      ((7+exitCarry U.reverse 0)::(digits U.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8,8]) (l₂' := [8,8]) hlen
  have hraw : window (U++[8,8]) 0 0 [8]
      [7+exitCarry U.reverse 0] []=phase14Prefix U++[16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase14Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase14Prefix U++[16,16]=(A++[16])++[16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

theorem phase15_sixteen_prefix (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 15) 1 7 14)
      (A++[16,16]) (Z++[14,14])) :
    N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
        [13+exitCarry A 0]=3::Z ∧
      ∃ B, A=11::B ∧ exitCarry B.reverse 1=1 := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry A 0≤1 := exit_bound A 0 (by decide) hA
  have hr : exitCarry A.reverse 1≤1 :=
    exit_bound A.reverse 1 (by decide) (by simpa [bounded] using hA)
  have hcq : (16+exitCarry A 0)/10=1 := by omega
  have hcm : (16+exitCarry A 0)%10=6+exitCarry A 0 := by omega
  have hl : (tableFrame 15).lowIn=0 := rfl
  have hH0 : (tableFrame 15).highLeft0=[] := rfl
  have hH1 : (tableFrame 15).highLeft1=[] := rfl
  have hR : (tableFrame 15).highRight0.length=1 := rfl
  have hTL : (tableFrame 15).targetLeft=[3] := rfl
  have hTR : (tableFrame 15).targetRight.length=0 := rfl
  have hp0 : (tableFrame 15).prefix0=false := rfl
  have hp1 : (tableFrame 15).prefix1=true := rfl
  have hex : exitCarry (A++[16,16]).reverse 1=exitCarry A.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hr1 : exitCarry A.reverse 1=1 := by
    have hg : (if exitCarry A.reverse 1=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    by_cases hz : exitCarry A.reverse 1=0
    · simp [hz] at hg
    · omega
  have hwnd : window (A++[16,16]) 0 1 [7] [] [7]=
      (3::Z)++[14,14] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hraw0 : window (A++[16,16]) 0 1 [7] [] [7]=
      N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
      [(6+exitCarry A 0)+7,14,14] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,
      hcq,hcm,List.append_assoc]
  have hraw : window (A++[16,16]) 0 1 [7] [] [7]=
      N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
      [13+exitCarry A 0,14,14] := by
    have hadd : (6+exitCarry A 0)+7=13+exitCarry A 0 := by omega
    simpa only [hadd] using hraw0
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
        [13+exitCarry A 0])++[14,14]=(3::Z)++[14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hmap := List.append_cancel_right he
  refine ⟨hmap,?_⟩
  cases A with
  | nil =>
    have hh := congrArg (fun L : List Nat => L.headD 0) hmap
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] at hh
  | cons a B =>
    have ha : a≤18 := hA a (by simp)
    have hB : bounded B := by
      intro x hx
      exact hA x (by simp [hx])
    have hb : exitCarry B.reverse 1≤1 :=
      exit_bound B.reverse 1 (by decide) (by simpa [bounded] using hB)
    have hout : (a+exitCarry B.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hr1
    have hd : (a+0)%10+(a+exitCarry B.reverse 1)%10=3 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hmap
      simpa only [aligned_cons,List.cons_append,List.headD_cons] using hh
    have hi := nonnine_cell_unique a 11 0 (exitCarry B.reverse 1) 1
      ha (by decide) (by decide) hb (by decide) hout hd (by rw [hd]; decide)
    exact ⟨B,by rw [hi.1],hi.2⟩

#print axioms phase14_eight_prefix
#print axioms phase15_sixteen_prefix
end UniformCapLeftTailDynamics.PhaseFourteenPrefix
