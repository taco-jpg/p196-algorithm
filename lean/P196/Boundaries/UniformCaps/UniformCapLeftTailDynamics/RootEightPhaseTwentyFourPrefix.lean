import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwelvePrefix

/-! Complete phase23--26 continuation. Repeated physical frames reuse
accepted maps; phase26 retains the actual high-pad wrap and guard. -/
namespace UniformCapLeftTailDynamics.PhaseTwentyFourPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem phase23_ten_prefix (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 23) 1 1 2)
      (A++[10,10]) (Z++[2,2])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 ∧
      exitCarry A 1=1 ∧ exitCarry A.reverse 1=0 := by
  have he : leftFrame (tableFrame 23) 1 1 2=
      leftFrame (tableFrame 17) 1 1 2 := rfl
  rw [he] at h
  exact PhaseSixteenPrefix.phase17_ten_prefix A Z h

theorem phase25_four_prefix (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 25) 0 4 8)
      (A++[4,4]) (Z++[8,8])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned A 0 0 ∧
      exitCarry A 0=0 ∧ exitCarry A.reverse 0=0 := by
  have he : leftFrame (tableFrame 25) 0 4 8=
      leftFrame (tableFrame 13) 0 4 8 := rfl
  rw [he] at h
  exact PhaseTwelvePrefix.phase13_four_prefix A Z h

def phase24Prefix (U : List Nat) : List Nat :=
  List.zipWith (·+·) (digits U 0++[2+exitCarry U 0])
    ((1+exitCarry U.reverse 0)::(digits U.reverse 0).reverse)

theorem phase24_two_prefix (U A : List Nat)
    (h : Accept (leftFrame (tableFrame 24) 0 2 4)
      (U++[2,2]) (A++[4,4])) :
    phase24Prefix U=A++[4] := by
  have hU : bounded U := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry U 0≤1 := exit_bound U 0 (by decide) hU
  have hr : exitCarry U.reverse 0≤1 :=
    exit_bound U.reverse 0 (by decide) (by simpa [bounded] using hU)
  have hcq : (2+exitCarry U 0)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hcm : (2+exitCarry U 0)%10=2+exitCarry U 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : digits (U++[2,2]) 0=digits U 0++[2+exitCarry U 0,2] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (U++[2,2]).reverse 0).reverse=
      (digits U.reverse 0).reverse++[2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (U++[2,2]).reverse 0=exitCarry U.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 24).lowIn=0 := rfl
  have hH0 : (tableFrame 24).highLeft0=[1] := rfl
  have hH1 : (tableFrame 24).highLeft1=[2] := rfl
  have hR : (tableFrame 24).highRight0=[] := rfl
  have hTL : (tableFrame 24).targetLeft=[] := rfl
  have hTR : (tableFrame 24).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (U++[2,2]).reverse 0=0 then
        (tableFrame 24).highLeft0 else (tableFrame 24).highLeft1)=
      [1+exitCarry U.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry U.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry U.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (U++[2,2]) 0 0 [2]
      [1+exitCarry U.reverse 0] []=A++[4,4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits U 0++[2+exitCarry U 0]).length=
      ((1+exitCarry U.reverse 0)::(digits U.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2,2]) (l₂' := [2,2]) hlen
  have hraw : window (U++[2,2]) 0 0 [2]
      [1+exitCarry U.reverse 0] []=phase24Prefix U++[4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase24Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase24Prefix U++[4,4]=(A++[4])++[4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

def phase26Prefix (U : List Nat) : List Nat :=
  List.zipWith (·+·) (digits U 0++[8+exitCarry U 0])
    ((0)::(digits U.reverse 0).reverse)

theorem phase26_eight_prefix (U A : List Nat)
    (h : Accept (leftFrame (tableFrame 26) 0 8 16)
      (U++[8,8]) (A++[16,16])) :
    phase26Prefix U=A++[16] ∧ exitCarry U.reverse 0=1 := by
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
  have hl : (tableFrame 26).lowIn=0 := rfl
  have hH0 : (tableFrame 26).highLeft0=[9] := rfl
  have hH1 : (tableFrame 26).highLeft1=[0] := rfl
  have hR : (tableFrame 26).highRight0=[] := rfl
  have hTL : (tableFrame 26).targetLeft=[] := rfl
  have hTR : (tableFrame 26).targetRight.length=1 := rfl
  have hp0 : (tableFrame 26).prefix0=false := rfl
  have hp1 : (tableFrame 26).prefix1=true := rfl
  have hr1 : exitCarry U.reverse 0=1 := by
    have hg : (if exitCarry U.reverse 0=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    have hn : exitCarry U.reverse 0≠0 := by
      intro hz
      simp [hz] at hg
    omega
  have hpad :
      (if exitCarry (U++[8,8]).reverse 0=0 then
        (tableFrame 26).highLeft0 else (tableFrame 26).highLeft1)=[0] := by
    simp only [hex,hr1,Nat.one_ne_zero,ite_false,hH1]
  have hwnd : window (U++[8,8]) 0 0 [8]
      [0] []=A++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits U 0++[8+exitCarry U 0]).length=
      ((0)::(digits U.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8,8]) (l₂' := [8,8]) hlen
  have hraw : window (U++[8,8]) 0 0 [8]
      [0] []=phase26Prefix U++[16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase26Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase26Prefix U++[16,16]=(A++[16])++[16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact ⟨List.append_cancel_right he,hr1⟩


#print axioms phase23_ten_prefix
#print axioms phase24_two_prefix
#print axioms phase25_four_prefix
#print axioms phase26_eight_prefix
end UniformCapLeftTailDynamics.PhaseTwentyFourPrefix
