import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! Full physical prefix maps at phases eight and nine. These statements
retain the actual collars, selected pad and phase-nine reverse guard. -/
namespace UniformCapLeftTailDynamics.PhaseEightSixteenPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase8Prefix (W : List Nat) (w : Nat) : List Nat :=
  List.zipWith (·+·) (digits W 1++[w+exitCarry W 1])
    ((7+exitCarry W.reverse 0)::(digits W.reverse 0).reverse)

theorem phase8_small_eight_prefix
    (W Z : List Nat) (w : Nat) (hw : w≤8)
    (h : Accept (leftFrame (tableFrame 8) 0 8 16)
      (W++[w,8,8,8,8]) (Z++[16,16])) :
    Z=phase8Prefix W w++[8+w,16] := by
  have hW : bounded W := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hc : exitCarry W 1≤1 := exit_bound W 1 (by decide) hW
  have hr : exitCarry W.reverse 0≤1 :=
    exit_bound W.reverse 0 (by decide) (by simpa [bounded] using hW)
  have hwq : (w+exitCarry W 1)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hwm : (w+exitCarry W 1)%10=w+exitCarry W 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hwq0 : w/10=0 := Nat.div_eq_of_lt (by omega)
  have hwm0 : w%10=w := Nat.mod_eq_of_lt (by omega)
  have hlo : digits (W++[w,8,8,8,8]) 1 =
      digits W 1++[w+exitCarry W 1,8,8,8,8] := by
    simp [digits_append,digits,hwq,hwm]
  have hhi : (digits (W++[w,8,8,8,8]).reverse 0).reverse =
      (digits W.reverse 0).reverse++[w,8,8,8,8] := by
    simp [List.reverse_append,digits,hwq0,hwm0]
  have hex : exitCarry (W++[w,8,8,8,8]).reverse 0 =
      exitCarry W.reverse 0 := by
    simp [List.reverse_append,exitCarry,hwq0]
  have hl : (tableFrame 8).lowIn=1 := rfl
  have hH0 : (tableFrame 8).highLeft0=[7] := rfl
  have hH1 : (tableFrame 8).highLeft1=[8] := rfl
  have hR : (tableFrame 8).highRight0=[] := rfl
  have hTL : (tableFrame 8).targetLeft=[] := rfl
  have hTR : (tableFrame 8).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (W++[w,8,8,8,8]).reverse 0=0 then
        (tableFrame 8).highLeft0 else (tableFrame 8).highLeft1) =
      [7+exitCarry W.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry W.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry W.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (W++[w,8,8,8,8]) 1 0 [8]
      [7+exitCarry W.reverse 0] []=Z++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits W 1++[w+exitCarry W 1]).length =
      ((7+exitCarry W.reverse 0)::(digits W.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8,8,8,8,8]) (l₂' := [w,8,8,8,8]) hlen
  have hraw : window (W++[w,8,8,8,8]) 1 0 [8]
      [7+exitCarry W.reverse 0] [] =
      phase8Prefix W w++[8+w,16,16,16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase8Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : (phase8Prefix W w++[8+w,16])++[16,16,16]=
      Z++[16,16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact (List.append_cancel_right he).symm

theorem phase9_large_sixteen_prefix
    (L Z : List Nat) (z : Nat) (hzlo : 10≤z) (hzhi : z≤18)
    (h : Accept (leftFrame (tableFrame 9) 1 7 14)
      (L++[z,16,16,16]) (Z++[14,14])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
      [(z+exitCarry L 1)%10+(z+1)%10,14] ∧
      exitCarry L.reverse 1=1 := by
  have hL : bounded L := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hc : exitCarry L 1≤1 := exit_bound L 1 (by decide) hL
  have hr : exitCarry L.reverse 1≤1 :=
    exit_bound L.reverse 1 (by decide) (by simpa [bounded] using hL)
  have hzq : (z+exitCarry L 1)/10=1 := by omega
  have hz1q : (z+1)/10=1 := by omega
  have hl : (tableFrame 9).lowIn=1 := rfl
  have hH0 : (tableFrame 9).highLeft0=[] := rfl
  have hH1 : (tableFrame 9).highLeft1=[] := rfl
  have hR : (tableFrame 9).highRight0.length=1 := rfl
  have hTL : (tableFrame 9).targetLeft=[] := rfl
  have hTR : (tableFrame 9).targetRight.length=1 := rfl
  have hp0 : (tableFrame 9).prefix0=false := rfl
  have hp1 : (tableFrame 9).prefix1=true := rfl
  have hex : exitCarry (L++[z,16,16,16]).reverse 1 =
      exitCarry L.reverse 1 := by
    simp [List.reverse_append,exitCarry,hz1q]
  have hwnd : window (L++[z,16,16,16]) 1 1 [7] [] [7]=
      Z++[14,14,14] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (L++[z,16,16,16]) 1 1 [7] [] [7]=
      N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
      [(z+exitCarry L 1)%10+(z+1)%10,14,14,14,14] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,
      hzq,hz1q,List.append_assoc]
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
        [(z+exitCarry L 1)%10+(z+1)%10,14])++[14,14,14]=
      Z++[14,14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hguard : exitCarry L.reverse 1=1 := by
    have hg : (if exitCarry L.reverse 1=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    have hn : exitCarry L.reverse 1≠0 := by
      intro hzero
      simp [hzero] at hg
    omega
  exact ⟨(List.append_cancel_right he).symm,hguard⟩

#print axioms phase8_small_eight_prefix
#print axioms phase9_large_sixteen_prefix
end UniformCapLeftTailDynamics.PhaseEightSixteenPrefix
