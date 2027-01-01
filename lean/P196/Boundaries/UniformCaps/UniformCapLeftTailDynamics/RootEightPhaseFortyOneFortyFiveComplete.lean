import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyHeadExclusion

/-! Complete same-Q maps and actual guards for the next five left-cap edges.
The consumed phase45 head retains its genuine terminal13/14 carry. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFortyHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyOneFortyFiveComplete

def phase42Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 0++[2+exitCarry D 0])
    ((5+exitCarry D.reverse 0)::(digits D.reverse 0).reverse)

def phase44Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[8+exitCarry D 1])
    ((4+exitCarry D.reverse 0)::(digits D.reverse 0).reverse)

theorem phase41_ten_aligned (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 41) 1 1 2)
      (A++[10,10]) (Z++[2,2])) :
    exitCarry A 1=1 ∧ exitCarry A.reverse 1=1 ∧
      Z=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
  have hcq : (10+exitCarry A 1)/10=1 := by omega
  have hcm : (10+exitCarry A 1)%10=exitCarry A 1 := by omega
  have hlo : digits (A++[10,10]) 1=digits A 1++[exitCarry A 1,1] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (A++[10,10]).reverse 1).reverse=
      (digits A.reverse 1).reverse++[1,1] := by
    simp [List.reverse_append,digits]
  have hl : (tableFrame 41).lowIn=1 := rfl
  have hH0 : (tableFrame 41).highLeft0=[] := rfl
  have hH1 : (tableFrame 41).highLeft1=[] := rfl
  have hR : (tableFrame 41).highRight0.length=1 := rfl
  have hTL : (tableFrame 41).targetLeft=[] := rfl
  have hTR : (tableFrame 41).targetRight.length=1 := rfl
  have hwnd : window (A++[10,10]) 1 1 [1] [] [1]=Z++[2,2,2] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 1).length=(digits A.reverse 1).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [exitCarry A 1,1,1]) (l₂' := [1,1,1]) hlen
  have hraw : window (A++[10,10]) 1 1 [1] [] [1]=
      N152CarrySeparation.NeutralRunInverse.aligned A 1 1++
        [exitCarry A 1+1,2,2] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil,
      List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1++[exitCarry A 1+1])++[2,2]=
      (Z++[2])++[2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hh := List.append_cancel_right he
  have hf : exitCarry A 1=1 := by
    have hlast := congrArg (fun X : List Nat => X.getLastD 0) hh
    simp only [List.getLastD_concat] at hlast
    omega
  have hw : N152CarrySeparation.NeutralRunInverse.aligned A 1 1++[2]=Z++[2] := by
    simpa only [hf,Nat.reduceAdd] using hh
  exact ⟨hf,phase41_ten_reverse_guard A Z h,(List.append_cancel_right hw).symm⟩

theorem phase42_two_prefix (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 42) 0 2 4)
      (D++[2,2]) (Z++[4,4])) :
    phase42Prefix D=Z++[4] := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry D 0≤1 := exit_bound D 0 (by decide) hD
  have hr : exitCarry D.reverse 0≤1 :=
    exit_bound D.reverse 0 (by decide) (by simpa [bounded] using hD)
  have hcq : (2+exitCarry D 0)/10=0 := by omega
  have hcm : (2+exitCarry D 0)%10=2+exitCarry D 0 := by omega
  have hlo : digits (D++[2,2]) 0=digits D 0++[2+exitCarry D 0,2] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (D++[2,2]).reverse 0).reverse=
      (digits D.reverse 0).reverse++[2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[2,2]).reverse 0=exitCarry D.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 42).lowIn=0 := rfl
  have hH0 : (tableFrame 42).highLeft0=[5] := rfl
  have hH1 : (tableFrame 42).highLeft1=[6] := rfl
  have hR : (tableFrame 42).highRight0=[] := rfl
  have hTL : (tableFrame 42).targetLeft=[] := rfl
  have hTR : (tableFrame 42).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[2,2]).reverse 0=0 then
        (tableFrame 42).highLeft0 else (tableFrame 42).highLeft1)=
      [5+exitCarry D.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[2,2]) 0 0 [2]
      [5+exitCarry D.reverse 0] []=Z++[4,4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 0++[2+exitCarry D 0]).length=
      ((5+exitCarry D.reverse 0)::(digits D.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2,2]) (l₂' := [2,2]) hlen
  have hraw : window (D++[2,2]) 0 0 [2]
      [5+exitCarry D.reverse 0] []=phase42Prefix D++[4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase42Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase42Prefix D++[4,4]=(Z++[4])++[4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

theorem phase43_four_aligned (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 43) 0 4 8)
      (A++[4,4]) (Z++[8,8])) :
    exitCarry A 0=0 ∧ exitCarry A.reverse 0=0 ∧
      Z=N152CarrySeparation.NeutralRunInverse.aligned A 0 0 := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry A 0≤1 := exit_bound A 0 (by decide) hA
  have hcq : (4+exitCarry A 0)/10=0 := by omega
  have hcm : (4+exitCarry A 0)%10=4+exitCarry A 0 := by omega
  have hlo : digits (A++[4,4]) 0=digits A 0++[4+exitCarry A 0,4] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (A++[4,4]).reverse 0).reverse=
      (digits A.reverse 0).reverse++[4,4] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (A++[4,4]).reverse 0=exitCarry A.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 43).prefix0=true := rfl
  have hp1 : (tableFrame 43).prefix1=false := rfl
  have hg : (if exitCarry A.reverse 0=0 then true else false)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hr : exitCarry A.reverse 0=0 := by
    by_cases hz : exitCarry A.reverse 0=0
    · exact hz
    · simp [hz] at hg
  have hl : (tableFrame 43).lowIn=0 := rfl
  have hH0 : (tableFrame 43).highLeft0=[] := rfl
  have hH1 : (tableFrame 43).highLeft1=[] := rfl
  have hR : (tableFrame 43).highRight0.length=1 := rfl
  have hTL : (tableFrame 43).targetLeft=[] := rfl
  have hTR : (tableFrame 43).targetRight.length=1 := rfl
  have hwnd : window (A++[4,4]) 0 0 [4] [] [4]=Z++[8,8,8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 0).length=(digits A.reverse 0).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [4+exitCarry A 0,4,4]) (l₂' := [4,4,4]) hlen
  have hsum : 4+exitCarry A 0+4=8+exitCarry A 0 := by omega
  have hraw : window (A++[4,4]) 0 0 [4] [] [4]=
      N152CarrySeparation.NeutralRunInverse.aligned A 0 0++
        [8+exitCarry A 0,8,8] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil,
      List.zipWith_cons_cons,List.zipWith_nil_left,hsum,Nat.reduceAdd] using hj
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 0++[8+exitCarry A 0])++[8,8]=
      (Z++[8])++[8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hh := List.append_cancel_right he
  have hf : exitCarry A 0=0 := by
    have hlast := congrArg (fun X : List Nat => X.getLastD 0) hh
    simp only [List.getLastD_concat] at hlast
    omega
  have hw : N152CarrySeparation.NeutralRunInverse.aligned A 0 0++[8]=Z++[8] := by
    simpa only [hf,Nat.reduceAdd] using hh
  exact ⟨hf,hr,(List.append_cancel_right hw).symm⟩

theorem phase44_eight_prefix (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 44) 0 8 16)
      (D++[8,8]) (Z++[16,16])) :
    phase44Prefix D=Z++[16] := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 0≤1 :=
    exit_bound D.reverse 0 (by decide) (by simpa [bounded] using hD)
  have hcq : (8+exitCarry D 1)/10=0 := by omega
  have hcm : (8+exitCarry D 1)%10=8+exitCarry D 1 := by omega
  have hlo : digits (D++[8,8]) 1=digits D 1++[8+exitCarry D 1,8] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (D++[8,8]).reverse 0).reverse=
      (digits D.reverse 0).reverse++[8,8] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[8,8]).reverse 0=exitCarry D.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 44).lowIn=1 := rfl
  have hH0 : (tableFrame 44).highLeft0=[4] := rfl
  have hH1 : (tableFrame 44).highLeft1=[5] := rfl
  have hR : (tableFrame 44).highRight0=[] := rfl
  have hTL : (tableFrame 44).targetLeft=[] := rfl
  have hTR : (tableFrame 44).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[8,8]).reverse 0=0 then
        (tableFrame 44).highLeft0 else (tableFrame 44).highLeft1)=
      [4+exitCarry D.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[8,8]) 1 0 [8]
      [4+exitCarry D.reverse 0] []=Z++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[8+exitCarry D 1]).length=
      ((4+exitCarry D.reverse 0)::(digits D.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8,8]) (l₂' := [8,8]) hlen
  have hraw : window (D++[8,8]) 1 0 [8]
      [4+exitCarry D.reverse 0] []=phase44Prefix D++[16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase44Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase44Prefix D++[16,16]=(Z++[16])++[16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

theorem phase45_sixteen_consumed (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 45) 1 7 14)
      (A++[16,16]) (Z++[14,14])) :
    N152CarrySeparation.NeutralRunInverse.aligned A 0 1++[13+exitCarry A 0]=16::Z ∧
      ∃ U : List Nat, A=8::U ∧ bounded U ∧ U≠[] ∧
        exitCarry U.reverse 1=0 ∧ exitCarry A.reverse 1=0 ∧
        Z=N152CarrySeparation.NeutralRunInverse.aligned U 0 1++[13+exitCarry U 0] := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry A 0≤1 := exit_bound A 0 (by decide) hA
  have hcq : (16+exitCarry A 0)/10=1 := by omega
  have hcm : (16+exitCarry A 0)%10=6+exitCarry A 0 := by omega
  have hlo : digits (A++[16,16]) 0=digits A 0++[6+exitCarry A 0,7] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (A++[16,16]).reverse 1).reverse=
      (digits A.reverse 1).reverse++[7,7] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (A++[16,16]).reverse 1=exitCarry A.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 45).prefix0=true := rfl
  have hp1 : (tableFrame 45).prefix1=false := rfl
  have hg : (if exitCarry A.reverse 1=0 then true else false)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hr : exitCarry A.reverse 1=0 := by
    by_cases hz : exitCarry A.reverse 1=0
    · exact hz
    · simp [hz] at hg
  have hl : (tableFrame 45).lowIn=0 := rfl
  have hH0 : (tableFrame 45).highLeft0=[] := rfl
  have hH1 : (tableFrame 45).highLeft1=[] := rfl
  have hR : (tableFrame 45).highRight0.length=1 := rfl
  have hTL : (tableFrame 45).targetLeft=[16] := rfl
  have hTR : (tableFrame 45).targetRight=[] := rfl
  have hwnd : window (A++[16,16]) 0 1 [7] [] [7]=(16::Z)++[14,14] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.length_nil,List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 0).length=(digits A.reverse 1).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [6+exitCarry A 0,7,7]) (l₂' := [7,7,7]) hlen
  have hsum : 6+exitCarry A 0+7=13+exitCarry A 0 := by omega
  have hraw : window (A++[16,16]) 0 1 [7] [] [7]=
      N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
        [13+exitCarry A 0,14,14] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil,
      List.zipWith_cons_cons,List.zipWith_nil_left,hsum,Nat.reduceAdd] using hj
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1++[13+exitCarry A 0])++[14,14]=
      (16::Z)++[14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hshort := List.append_cancel_right he
  refine ⟨hshort,?_⟩
  cases A with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] at hshort
  | cons a U =>
    have hU : bounded U := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    have hb : exitCarry U.reverse 1≤1 := exit_bound U.reverse 1 (by decide)
      (fun x hx => hU x (List.mem_reverse.mp hx))
    have hwhole : (a+exitCarry U.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hr
    have hfirst := congrArg (fun X : List Nat => X.headD 0) hshort
    rw [aligned_cons] at hfirst
    simp only [List.cons_append,List.headD_cons,Nat.add_zero] at hfirst
    have ha8 : a=8 := by omega
    have hu0 : exitCarry U.reverse 1=0 := by omega
    subst a
    have hUne : U≠[] := by
      intro hz
      subst U
      simp [exitCarry] at hu0
    have hf : exitCarry (8::U) 0=exitCarry U 0 := by simp [exitCarry]
    have hal : N152CarrySeparation.NeutralRunInverse.aligned (8::U) 0 1=
        16::N152CarrySeparation.NeutralRunInverse.aligned U 0 1 := by
      rw [aligned_cons]
      simp only [hu0,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hw :
        16::(N152CarrySeparation.NeutralRunInverse.aligned U 0 1++[13+exitCarry U 0])=
          16::Z := by
      simpa only [hal,hf,List.cons_append] using hshort
    exact ⟨U,rfl,hU,hUne,hu0,hr,(List.cons.inj hw).2.symm⟩

abbrev ActualFortyOneFortyFiveEdges (Q : Nat → List Nat) : Prop :=
  Accept (leftFrame (tableFrame 41) 1 1 2)
    (Q 41++[10,10]) (Q 42++[2,2]) ∧
  Accept (leftFrame (tableFrame 42) 0 2 4)
    (Q 42++[2,2]) (Q 43++[4,4]) ∧
  Accept (leftFrame (tableFrame 43) 0 4 8)
    (Q 43++[4,4]) (Q 44++[8,8]) ∧
  Accept (leftFrame (tableFrame 44) 0 8 16)
    (Q 44++[8,8]) (Q 45++[16,16]) ∧
  Accept (leftFrame (tableFrame 45) 1 7 14)
    (Q 45++[16,16]) (Q 46++[14,14])

abbrev FortyOneFortyFiveTrace (Q : Nat → List Nat) : Prop :=
  ActualFortyOneFortyFiveEdges Q ∧
  ∃ U : List Nat,
    bounded (Q 42) ∧ bounded (Q 43) ∧ bounded (Q 44) ∧ bounded (Q 45) ∧
    exitCarry (Q 41) 1=1 ∧
    Q 42=N152CarrySeparation.NeutralRunInverse.aligned (Q 41) 1 1 ∧
    phase42Prefix (Q 42)=Q 43++[4] ∧
    exitCarry (Q 43) 0=0 ∧ exitCarry (Q 43).reverse 0=0 ∧
    Q 44=N152CarrySeparation.NeutralRunInverse.aligned (Q 43) 0 0 ∧
    phase44Prefix (Q 44)=Q 45++[16] ∧
    N152CarrySeparation.NeutralRunInverse.aligned (Q 45) 0 1++
      [13+exitCarry (Q 45) 0]=16::Q 46 ∧
    Q 45=8::U ∧ bounded U ∧ U≠[] ∧
    exitCarry U.reverse 1=0 ∧ exitCarry (Q 45).reverse 1=0 ∧
    Q 46=N152CarrySeparation.NeutralRunInverse.aligned U 0 1++[13+exitCarry U 0]

theorem returning_phase41_fortyfive_complete
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q ∧ FortyHeadTrace Q ∧
      FortyOneFortyFiveTrace Q := by
  have hprior := returning_phase40_head_exclusions Q h
  have he41 := h 41 (by decide)
  change Accept (leftFrame (tableFrame 41) 1 1 2)
    (Q 41++[10,10]) (Q 42++[2,2]) at he41
  have he42 := h 42 (by decide)
  change Accept (leftFrame (tableFrame 42) 0 2 4)
    (Q 42++[2,2]) (Q 43++[4,4]) at he42
  have he43 := h 43 (by decide)
  change Accept (leftFrame (tableFrame 43) 0 4 8)
    (Q 43++[4,4]) (Q 44++[8,8]) at he43
  have he44 := h 44 (by decide)
  change Accept (leftFrame (tableFrame 44) 0 8 16)
    (Q 44++[8,8]) (Q 45++[16,16]) at he44
  have he45 := h 45 (by decide)
  change Accept (leftFrame (tableFrame 45) 1 7 14)
    (Q 45++[16,16]) (Q 46++[14,14]) at he45
  have h42 : bounded (Q 42) := by
    intro x hx
    exact he42.1 x (List.mem_append_left _ hx)
  have h43 : bounded (Q 43) := by
    intro x hx
    exact he43.1 x (List.mem_append_left _ hx)
  have h44 : bounded (Q 44) := by
    intro x hx
    exact he44.1 x (List.mem_append_left _ hx)
  have h45 : bounded (Q 45) := by
    intro x hx
    exact he45.1 x (List.mem_append_left _ hx)
  have h41map := phase41_ten_aligned (Q 41) (Q 42) he41
  have h42map := phase42_two_prefix (Q 42) (Q 43) he42
  have h43map := phase43_four_aligned (Q 43) (Q 44) he43
  have h44map := phase44_eight_prefix (Q 44) (Q 45) he44
  have h45result := phase45_sixteen_consumed (Q 45) (Q 46) he45
  have h45map := h45result.1
  obtain ⟨U,hUword,hU,hUne,hUr,h45r,h46word⟩ := h45result.2
  have hnew : FortyOneFortyFiveTrace Q := by
    exact ⟨⟨he41,he42,he43,he44,he45⟩,U,
      h42,h43,h44,h45,h41map.1,h41map.2.2,h42map,
      h43map.1,h43map.2.1,h43map.2.2,h44map,h45map,
      hUword,hU,hUne,hUr,h45r,h46word⟩
  exact ⟨hprior.1,hprior.2.1,hprior.2.2,hnew⟩

#print axioms phase41_ten_aligned
#print axioms phase42_two_prefix
#print axioms phase43_four_aligned
#print axioms phase44_eight_prefix
#print axioms phase45_sixteen_consumed
#print axioms returning_phase41_fortyfive_complete
end PhaseFortyOneFortyFiveComplete
end UniformCapLeftTailDynamics
