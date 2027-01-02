import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The literal actual64--68 frames force phase65 to begin with12 and
phase67 to begin with13. The complete residual maps and terminal states
retain both arbitrary tails and every physical carry inlet. The same
future collar also restricts every phase61 head at least10 to11/13/15/17/18.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyFiveTwelveForced

private theorem phase61_aligned (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 61) 0 4 8)
      (A++[4,4]) (Z++[8,8])) :
    exitCarry A 0=0 ∧ exitCarry A.reverse 0=1 ∧
      Z=aligned A 0 0 := by
  have hA : bounded A := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry A 0≤1 := exit_bound A 0 (by decide) hA
  have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hfq : (4+exitCarry A 0)/10=0 := by omega
  have hfm : (4+exitCarry A 0)%10=4+exitCarry A 0 := by omega
  have hlo : digits (A++[4,4]) 0=
      digits A 0++[4+exitCarry A 0,4] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (A++[4,4]).reverse 0).reverse=
      (digits A.reverse 0).reverse++[4,4] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (A++[4,4]).reverse 0=exitCarry A.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 61).prefix0=false := rfl
  have hp1 : (tableFrame 61).prefix1=true := rfl
  have hg : (if exitCarry A.reverse 0=0 then false
      else true)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hAr : exitCarry A.reverse 0=1 := by
    by_cases hz : exitCarry A.reverse 0=0
    · simp [hz] at hg
    · omega
  have hl : (tableFrame 61).lowIn=0 := rfl
  have hH0 : (tableFrame 61).highLeft0=[] := rfl
  have hH1 : (tableFrame 61).highLeft1=[] := rfl
  have hR : (tableFrame 61).highRight0.length=1 := rfl
  have hTL : (tableFrame 61).targetLeft=[] := rfl
  have hTR : (tableFrame 61).targetRight.length=1 := rfl
  have hwnd : window (A++[4,4]) 0 0 [4] [] [4]=Z++[8,8,8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 0).length=(digits A.reverse 0).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [4+exitCarry A 0,4,4]) (l₂' := [4,4,4]) hlen
  have hsum : (4+exitCarry A 0)+4=8+exitCarry A 0 := by omega
  have hraw : window (A++[4,4]) 0 0 [4] [] [4]=
      aligned A 0 0++[8+exitCarry A 0,8,8] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,List.append_assoc,List.cons_append,List.nil_append,
      List.append_nil,List.zipWith_cons_cons,List.zipWith_nil_left,hsum,Nat.reduceAdd] using hj
  have he : (aligned A 0 0++[8+exitCarry A 0])++[8,8]=
      (Z++[8])++[8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw.symm.trans hwnd
  have hh := List.append_cancel_right he
  have hAf : exitCarry A 0=0 := by
    have hlast := congrArg (fun X : List Nat => X.getLastD 0) hh
    simp only [List.getLastD_concat] at hlast
    omega
  have hw : aligned A 0 0++[8]=Z++[8] := by
    simpa only [hAf,Nat.reduceAdd] using hh
  exact ⟨hAf,hAr,(List.append_cancel_right hw).symm⟩

private theorem phase62_complete (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 62) 0 8 16)
      (D++[8,8]) (Z++[16,16])) :
    paddedScan D 1 0 (1+exitCarry D.reverse 0) 8=Z++[16] := by
  have hD : bounded D := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hfq : (8+exitCarry D 1)/10=0 := by omega
  have hfm : (8+exitCarry D 1)%10=8+exitCarry D 1 := by omega
  have hlo : digits (D++[8,8]) 1=
      digits D 1++[8+exitCarry D 1,8] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (D++[8,8]).reverse 0).reverse=
      (digits D.reverse 0).reverse++[8,8] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[8,8]).reverse 0=exitCarry D.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 62).lowIn=1 := rfl
  have hH0 : (tableFrame 62).highLeft0=[1] := rfl
  have hH1 : (tableFrame 62).highLeft1=[2] := rfl
  have hR : (tableFrame 62).highRight0=[] := rfl
  have hTL : (tableFrame 62).targetLeft=[] := rfl
  have hTR : (tableFrame 62).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[8,8]).reverse 0=0 then
        (tableFrame 62).highLeft0 else (tableFrame 62).highLeft1)=
      [1+exitCarry D.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 0=0
    · simp [hz,hH0]
    · have ho : exitCarry D.reverse 0=1 := by omega
      simp [ho,hH1]
  have hwnd : window (D++[8,8]) 1 0 [8]
      [1+exitCarry D.reverse 0] []=Z++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[8+exitCarry D 1]).length=
      ((1+exitCarry D.reverse 0)::(digits D.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8,8]) (l₂' := [8,8]) hlen
  have hraw : window (D++[8,8]) 1 0 [8]
      [1+exitCarry D.reverse 0] []=
      paddedScan D 1 0 (1+exitCarry D.reverse 0) 8++[16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [paddedScan,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : (paddedScan D 1 0 (1+exitCarry D.reverse 0) 8)++[16,16]=
      (Z++[16])++[16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw.symm.trans hwnd
  exact List.append_cancel_right he

private theorem phase63_aligned (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 63) 1 7 14)
      (A++[16,16]) (Z++[14,14])) :
    exitCarry A 1=1 ∧ exitCarry A.reverse 1=0 ∧
      Z=aligned A 1 1 := by
  have hA : bounded A := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
  have hr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hfq : (16+exitCarry A 1)/10=1 := by omega
  have hfm : (16+exitCarry A 1)%10=6+exitCarry A 1 := by omega
  have hlo : digits (A++[16,16]) 1=
      digits A 1++[6+exitCarry A 1,7] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (A++[16,16]).reverse 1).reverse=
      (digits A.reverse 1).reverse++[7,7] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (A++[16,16]).reverse 1=exitCarry A.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 63).prefix0=true := rfl
  have hp1 : (tableFrame 63).prefix1=false := rfl
  have hg : (if exitCarry A.reverse 1=0 then true
      else false)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hAr : exitCarry A.reverse 1=0 := by
    by_cases hz : exitCarry A.reverse 1=0
    · exact hz
    · have hOne : exitCarry A.reverse 1=1 := by omega
      simp [hOne] at hg
  have hl : (tableFrame 63).lowIn=1 := rfl
  have hH0 : (tableFrame 63).highLeft0=[] := rfl
  have hH1 : (tableFrame 63).highLeft1=[] := rfl
  have hR : (tableFrame 63).highRight0.length=1 := rfl
  have hTL : (tableFrame 63).targetLeft=[] := rfl
  have hTR : (tableFrame 63).targetRight.length=1 := rfl
  have hwnd : window (A++[16,16]) 1 1 [7] [] [7]=Z++[14,14,14] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 1).length=(digits A.reverse 1).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [6+exitCarry A 1,7,7]) (l₂' := [7,7,7]) hlen
  have hsum : (6+exitCarry A 1)+7=13+exitCarry A 1 := by omega
  have hraw : window (A++[16,16]) 1 1 [7] [] [7]=
      aligned A 1 1++[13+exitCarry A 1,14,14] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,List.append_assoc,List.cons_append,List.nil_append,
      List.append_nil,List.zipWith_cons_cons,List.zipWith_nil_left,hsum,Nat.reduceAdd] using hj
  have he : (aligned A 1 1++[13+exitCarry A 1])++[14,14]=
      (Z++[14])++[14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw.symm.trans hwnd
  have hh := List.append_cancel_right he
  have hAf : exitCarry A 1=1 := by
    have hlast := congrArg (fun X : List Nat => X.getLastD 0) hh
    simp only [List.getLastD_concat] at hlast
    omega
  have hw : aligned A 1 1++[14]=Z++[14] := by
    simpa only [hAf,Nat.reduceAdd] using hh
  exact ⟨hAf,hAr,(List.append_cancel_right hw).symm⟩

private theorem phase64_complete (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 64) 1 5 10)
      (D++[14,14]) (Z++[10,10])) :
    paddedScan D 0 1 (3+exitCarry D.reverse 1) 4=Z++[10] := by
  have hD : bounded D := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry D 0≤1 := exit_bound D 0 (by decide) hD
  have hr : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hfq : (14+exitCarry D 0)/10=1 := by omega
  have hfm : (14+exitCarry D 0)%10=4+exitCarry D 0 := by omega
  have hlo : digits (D++[14,14]) 0=
      digits D 0++[4+exitCarry D 0,5] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (D++[14,14]).reverse 1).reverse=
      (digits D.reverse 1).reverse++[5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[14,14]).reverse 1=exitCarry D.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 64).lowIn=0 := rfl
  have hH0 : (tableFrame 64).highLeft0=[3] := rfl
  have hH1 : (tableFrame 64).highLeft1=[4] := rfl
  have hR : (tableFrame 64).highRight0=[] := rfl
  have hTL : (tableFrame 64).targetLeft=[] := rfl
  have hTR : (tableFrame 64).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[14,14]).reverse 1=0 then
        (tableFrame 64).highLeft0 else (tableFrame 64).highLeft1)=
      [3+exitCarry D.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 1=0
    · simp [hz,hH0]
    · have ho : exitCarry D.reverse 1=1 := by omega
      simp [ho,hH1]
  have hwnd : window (D++[14,14]) 0 1 [5]
      [3+exitCarry D.reverse 1] []=Z++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 0++[4+exitCarry D 0]).length=
      ((3+exitCarry D.reverse 1)::(digits D.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,5]) (l₂' := [5,5]) hlen
  have hraw : window (D++[14,14]) 0 1 [5]
      [3+exitCarry D.reverse 1] []=
      paddedScan D 0 1 (3+exitCarry D.reverse 1) 4++[10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [paddedScan,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : (paddedScan D 0 1 (3+exitCarry D.reverse 1) 4)++[10,10]=
      (Z++[10])++[10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw.symm.trans hwnd
  exact List.append_cancel_right he

private theorem phase65_aligned (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 65) 1 1 2)
      (A++[10,10]) (Z++[2,2])) :
    exitCarry A 0=1 ∧ exitCarry A.reverse 1=1 ∧
      Z=aligned A 0 1 := by
  have hA : bounded A := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry A 0≤1 := exit_bound A 0 (by decide) hA
  have hr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hfq : (10+exitCarry A 0)/10=1 := by omega
  have hfm : (10+exitCarry A 0)%10=0+exitCarry A 0 := by omega
  have hlo : digits (A++[10,10]) 0=
      digits A 0++[0+exitCarry A 0,1] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (A++[10,10]).reverse 1).reverse=
      (digits A.reverse 1).reverse++[1,1] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (A++[10,10]).reverse 1=exitCarry A.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 65).prefix0=false := rfl
  have hp1 : (tableFrame 65).prefix1=true := rfl
  have hg : (if exitCarry A.reverse 1=0 then false else true)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hAr : exitCarry A.reverse 1=1 := by
    by_cases hz : exitCarry A.reverse 1=0
    · simp [hz] at hg
    · omega
  have hl : (tableFrame 65).lowIn=0 := rfl
  have hH0 : (tableFrame 65).highLeft0=[] := rfl
  have hH1 : (tableFrame 65).highLeft1=[] := rfl
  have hR : (tableFrame 65).highRight0.length=1 := rfl
  have hTL : (tableFrame 65).targetLeft=[] := rfl
  have hTR : (tableFrame 65).targetRight.length=1 := rfl
  have hwnd : window (A++[10,10]) 0 1 [1] [] [1]=Z++[2,2,2] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 0).length=(digits A.reverse 1).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [0+exitCarry A 0,1,1]) (l₂' := [1,1,1]) hlen
  have hsum : (0+exitCarry A 0)+1=1+exitCarry A 0 := by omega
  have hraw : window (A++[10,10]) 0 1 [1] [] [1]=
      aligned A 0 1++[1+exitCarry A 0,2,2] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,List.append_assoc,List.cons_append,List.nil_append,
      List.append_nil,List.zipWith_cons_cons,List.zipWith_nil_left,hsum,Nat.reduceAdd] using hj
  have he : (aligned A 0 1++[1+exitCarry A 0])++[2,2]=
      (Z++[2])++[2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw.symm.trans hwnd
  have hh := List.append_cancel_right he
  have hAf : exitCarry A 0=1 := by
    have hlast := congrArg (fun X : List Nat => X.getLastD 0) hh
    simp only [List.getLastD_concat] at hlast
    omega
  have hw : aligned A 0 1++[2]=Z++[2] := by
    simpa only [hAf,Nat.reduceAdd] using hh
  exact ⟨hAf,hAr,(List.append_cancel_right hw).symm⟩

private theorem phase66_complete (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 66) 0 2 4)
      (D++[2,2]) (Z++[4,4])) :
    paddedScan D 1 0 (7+exitCarry D.reverse 0) 2=Z++[4] := by
  have hD : bounded D := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hfq : (2+exitCarry D 1)/10=0 := by omega
  have hfm : (2+exitCarry D 1)%10=2+exitCarry D 1 := by omega
  have hlo : digits (D++[2,2]) 1=
      digits D 1++[2+exitCarry D 1,2] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (D++[2,2]).reverse 0).reverse=
      (digits D.reverse 0).reverse++[2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[2,2]).reverse 0=exitCarry D.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 66).lowIn=1 := rfl
  have hH0 : (tableFrame 66).highLeft0=[7] := rfl
  have hH1 : (tableFrame 66).highLeft1=[8] := rfl
  have hR : (tableFrame 66).highRight0=[] := rfl
  have hTL : (tableFrame 66).targetLeft=[] := rfl
  have hTR : (tableFrame 66).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[2,2]).reverse 0=0 then
        (tableFrame 66).highLeft0 else (tableFrame 66).highLeft1)=
      [7+exitCarry D.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 0=0
    · simp [hz,hH0]
    · have ho : exitCarry D.reverse 0=1 := by omega
      simp [ho,hH1]
  have hwnd : window (D++[2,2]) 1 0 [2]
      [7+exitCarry D.reverse 0] []=Z++[4,4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[2+exitCarry D 1]).length=
      ((7+exitCarry D.reverse 0)::(digits D.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2,2]) (l₂' := [2,2]) hlen
  have hraw : window (D++[2,2]) 1 0 [2]
      [7+exitCarry D.reverse 0] []=
      paddedScan D 1 0 (7+exitCarry D.reverse 0) 2++[4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [paddedScan,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : (paddedScan D 1 0 (7+exitCarry D.reverse 0) 2)++[4,4]=
      (Z++[4])++[4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw.symm.trans hwnd
  exact List.append_cancel_right he

private theorem phase67_aligned (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 67) 0 4 8)
      (A++[4,4]) (Z++[8,8])) :
    exitCarry A 1=0 ∧ exitCarry A.reverse 0=1 ∧
      Z=aligned A 1 0 := by
  have hA : bounded A := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
  have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hfq : (4+exitCarry A 1)/10=0 := by omega
  have hfm : (4+exitCarry A 1)%10=4+exitCarry A 1 := by omega
  have hlo : digits (A++[4,4]) 1=
      digits A 1++[4+exitCarry A 1,4] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (A++[4,4]).reverse 0).reverse=
      (digits A.reverse 0).reverse++[4,4] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (A++[4,4]).reverse 0=exitCarry A.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 67).prefix0=false := rfl
  have hp1 : (tableFrame 67).prefix1=true := rfl
  have hg : (if exitCarry A.reverse 0=0 then false else true)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hAr : exitCarry A.reverse 0=1 := by
    by_cases hz : exitCarry A.reverse 0=0
    · simp [hz] at hg
    · omega
  have hl : (tableFrame 67).lowIn=1 := rfl
  have hH0 : (tableFrame 67).highLeft0=[] := rfl
  have hH1 : (tableFrame 67).highLeft1=[] := rfl
  have hR : (tableFrame 67).highRight0.length=1 := rfl
  have hTL : (tableFrame 67).targetLeft=[] := rfl
  have hTR : (tableFrame 67).targetRight.length=1 := rfl
  have hwnd : window (A++[4,4]) 1 0 [4] [] [4]=Z++[8,8,8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 1).length=(digits A.reverse 0).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [4+exitCarry A 1,4,4]) (l₂' := [4,4,4]) hlen
  have hsum : (4+exitCarry A 1)+4=8+exitCarry A 1 := by omega
  have hraw : window (A++[4,4]) 1 0 [4] [] [4]=
      aligned A 1 0++[8+exitCarry A 1,8,8] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,List.append_assoc,List.cons_append,List.nil_append,
      List.append_nil,List.zipWith_cons_cons,List.zipWith_nil_left,hsum,Nat.reduceAdd] using hj
  have he : (aligned A 1 0++[8+exitCarry A 1])++[8,8]=
      (Z++[8])++[8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw.symm.trans hwnd
  have hh := List.append_cancel_right he
  have hAf : exitCarry A 1=0 := by
    have hlast := congrArg (fun X : List Nat => X.getLastD 0) hh
    simp only [List.getLastD_concat] at hlast
    omega
  have hw : aligned A 1 0++[8]=Z++[8] := by
    simpa only [hAf,Nat.reduceAdd] using hh
  exact ⟨hAf,hAr,(List.append_cancel_right hw).symm⟩

private theorem phase68_complete (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 68) 0 8 16)
      (D++[8,8]) (Z++[16,16])) :
    exitCarry D.reverse 0=0 ∧ paddedScan D 1 0 9 8=17::Z := by
  have hD : bounded D := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hfq : (8+exitCarry D 1)/10=0 := by omega
  have hfm : (8+exitCarry D 1)%10=8+exitCarry D 1 := by omega
  have hlo : digits (D++[8,8]) 1=
      digits D 1++[8+exitCarry D 1,8] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (D++[8,8]).reverse 0).reverse=
      (digits D.reverse 0).reverse++[8,8] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[8,8]).reverse 0=exitCarry D.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 68).prefix0=true := rfl
  have hp1 : (tableFrame 68).prefix1=false := rfl
  have hg : (if exitCarry D.reverse 0=0 then true else false)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hDr : exitCarry D.reverse 0=0 := by
    by_cases hz : exitCarry D.reverse 0=0
    · exact hz
    · simp [hz] at hg
  have hl : (tableFrame 68).lowIn=1 := rfl
  have hH0 : (tableFrame 68).highLeft0=[9] := rfl
  have hR : (tableFrame 68).highRight0=[] := rfl
  have hTL : (tableFrame 68).targetLeft=[17] := rfl
  have hTR : (tableFrame 68).targetRight.length=0 := rfl
  have hpad :
      (if exitCarry (D++[8,8]).reverse 0=0 then
        (tableFrame 68).highLeft0 else (tableFrame 68).highLeft1)=[9] := by
    rw [hex,hDr,if_pos rfl,hH0]
  have hwnd : window (D++[8,8]) 1 0 [8] [9] []=
      [17]++Z++[16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[8+exitCarry D 1]).length=
      (9::(digits D.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8,8]) (l₂' := [8,8]) hlen
  have hraw : window (D++[8,8]) 1 0 [8] [9] []=
      paddedScan D 1 0 9 8++[16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [paddedScan,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : paddedScan D 1 0 9 8++[16,16]=
      ([17]++Z)++[16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw.symm.trans hwnd
  exact ⟨hDr,List.append_cancel_right he⟩

private theorem head68_scalar (x r : Nat)
    (hx : x≤18) (hr : r≤1)
    (hReverse : (x+r)/10=0) (hHead : (x+1)%10+9=17) :
    x=7 := by
  omega

private theorem head67_scalar (x r : Nat)
    (hx : x≤18) (hr : r≤1)
    (hReverse : (x+r)/10=1)
    (hHead : (x+1)%10+(x+r)%10=7) :
    x=13 ∧ r=0 := by
  have _ := hx
  omega

private theorem head66_scalar (x r : Nat)
    (hx : x≤18) (hr : r≤1)
    (hHead : (x+1)%10+7+(x+r)/10=13) :
    x=5 ∨ x=14 := by
  by_cases hLow : x<9
  · have hMod : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    have hDiv : (x+r)/10=0 := by omega
    rw [hMod,hDiv] at hHead
    exact Or.inl (by omega)
  · by_cases hNine : x=9
    · subst x
      simp only [Nat.reduceAdd,Nat.reduceMod] at hHead
      omega
    · have hTen : 10≤x := by omega
      have hMod : (x+1)%10=x+1-10 := by omega
      have hDiv : (x+r)/10=1 := by omega
      rw [hMod,hDiv] at hHead
      exact Or.inr (by omega)

private theorem head65_scalar (x r : Nat)
    (hx : x≤13) (hr : r≤1)
    (hReverse : (x+r)/10=1)
    (hImage : x%10+(x+r)%10=5 ∨ x%10+(x+r)%10=14) :
    x=12 ∧ r=1 := by
  omega

private theorem high_head61_scalar (x r g j b v y w : Nat)
    (hx0 : 10≤x) (hx1 : x≤18)
    (hr : r≤1) (hj : j≤1) (hv : v≤1) (hw : w≤1)
    (hImage61 : g=x%10+(x+r)%10)
    (hHead62 : (g+1)%10+1+(g+j)/10=b)
    (hReverse63 : (b+v)/10=0)
    (hImage63 : y=(b+1)%10+(b+v)%10)
    (hHead64 : y%10+3+(y+w)/10=12) :
    x=11 ∨ x=13 ∨ x=15 ∨ x=17 ∨ x=18 := by
  have h10 : x≠10 := by
    intro hx
    subst x
    have hg : g=r := by omega
    have hq : (g+j)/10=0 := by omega
    have hb : b=2+r := by omega
    have hy : y=5+2*r+v := by omega
    have hq64 : (y+w)/10=0 := by omega
    omega
  have h12 : x≠12 := by
    intro hx
    subst x
    have hg : g=4+r := by omega
    have hq : (g+j)/10=0 := by omega
    have hb : b=6+r := by omega
    have hy : y=13+2*r+v := by omega
    have hq64 : (y+w)/10=1 := by omega
    omega
  have h14 : x≠14 := by
    intro hx
    subst x
    have hg : g=8+r := by omega
    by_cases hr0 : r=0
    · have hq : (g+j)/10=0 := by omega
      have hb : b=10 := by omega
      omega
    · have hr1 : r=1 := by omega
      have hq : (g+j)/10=j := by omega
      have hb : b=1+j := by omega
      have hy : y=3+2*j+v := by omega
      have hq64 : (y+w)/10=0 := by omega
      omega
  have h16 : x≠16 := by
    intro hx
    subst x
    have hg : g=12+r := by omega
    have hq : (g+j)/10=1 := by omega
    have hb : b=5+r := by omega
    have hy : y=11+2*r+v := by omega
    have hq64 : (y+w)/10=1 := by omega
    omega
  omega

/-- The complete actual64--68 carrier and the two linked arbitrary tails.
The reflected inlet into the phase65 tail is one; it is not replaced by zero. -/
structure SixtyFiveTwelveSixtyNineData
    (Q : Nat → List Nat) (A B : List Nat) : Prop where
  returning : ReturningLeftCap 0 Q
  word65 : Q 65=12::A
  word66 : Q 66=5::aligned A 1 1
  word67 : Q 67=13::B
  word68 : Q 68=7::aligned B 1 0
  source65_tail : A=(Q 65).tail
  source67_tail : B=(Q 67).tail
  bounded65_tail : bounded A
  bounded67_tail : bounded B
  bounded65_image : bounded (aligned A 1 1)
  bounded67_image : bounded (aligned B 1 0)
  nonempty65_tail : A≠[]
  nonempty67_tail : B≠[]
  reverse65_tail : exitCarry A.reverse 1=1
  forward65_tail : exitCarry A 1=1
  reverse67_tail : exitCarry B.reverse 0=0
  forward67_tail : exitCarry B 1=0
  image65_reverse : exitCarry (Q 66).reverse 0=0
  image67_reverse : exitCarry (Q 68).reverse 0=0
  full64 : paddedScan (Q 64) 0 1 (3+exitCarry (Q 64).reverse 1) 4=Q 65++[10]
  full65 : Q 66=aligned (Q 65) 0 1
  full66 : paddedScan (Q 66) 1 0 (7+exitCarry (Q 66).reverse 0) 2=Q 67++[4]
  full67 : Q 68=aligned (Q 67) 1 0
  full68 : paddedScan (Q 68) 1 0 9 8=17::Q 69
  residual66 : paddedScan (aligned A 1 1) 0 0
    (5+exitCarry (aligned A 1 1).reverse 0) 2=B++[4]
  residual68 : paddedScan (aligned B 1 0) 0 0
    (7+exitCarry (aligned B 1 0).reverse 0) 8=Q 69
  state65_tail : Terminal16State (A++[10,13]) 9
  state67_tail : Terminal16State (B++[4,10]) 5
  state69 : Terminal16State (Q 69++[16]) 7

theorem phase64_phase68_forced_twelve
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ A B, SixtyFiveTwelveSixtyNineData Q A B := by
  have he64 := h 64 (by decide)
  change Accept (leftFrame (tableFrame 64) 1 5 10)
    (Q 64++[14,14]) (Q 65++[10,10]) at he64
  have he65 := h 65 (by decide)
  change Accept (leftFrame (tableFrame 65) 1 1 2)
    (Q 65++[10,10]) (Q 66++[2,2]) at he65
  have he66 := h 66 (by decide)
  change Accept (leftFrame (tableFrame 66) 0 2 4)
    (Q 66++[2,2]) (Q 67++[4,4]) at he66
  have he67 := h 67 (by decide)
  change Accept (leftFrame (tableFrame 67) 0 4 8)
    (Q 67++[4,4]) (Q 68++[8,8]) at he67
  have he68 := h 68 (by decide)
  change Accept (leftFrame (tableFrame 68) 0 8 16)
    (Q 68++[8,8]) (Q 69++[16,16]) at he68
  have h64 : bounded (Q 64) := fun x hx => he64.1 x (List.mem_append_left _ hx)
  have h65 : bounded (Q 65) := fun x hx => he65.1 x (List.mem_append_left _ hx)
  have h66 : bounded (Q 66) := fun x hx => he66.1 x (List.mem_append_left _ hx)
  have h67 : bounded (Q 67) := fun x hx => he67.1 x (List.mem_append_left _ hx)
  have h68 : bounded (Q 68) := fun x hx => he68.1 x (List.mem_append_left _ hx)
  have hm64 := phase64_complete (Q 64) (Q 65) he64
  have hd65 := phase65_aligned (Q 65) (Q 66) he65
  have hm66 := phase66_complete (Q 66) (Q 67) he66
  have hd67 := phase67_aligned (Q 67) (Q 68) he67
  have hd68 := phase68_complete (Q 68) (Q 69) he68
  have h65ne : Q 65≠[] := by
    intro hn
    have hh := hd65.1
    simp [hn,exitCarry] at hh
  obtain ⟨e,A,h65Word⟩ := List.exists_cons_of_ne_nil h65ne
  have hA : bounded A := fun x hx => h65 x
    (by rw [h65Word]; exact List.mem_cons_of_mem e hx)
  let r := exitCarry A.reverse 1
  have hr : r≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have her : (e+r)/10=1 := by
    simpa only [h65Word,List.reverse_cons,exit_append,exitCarry,r] using hd65.2.1
  have h64ne : Q 64≠[] := by
    intro hn
    have hh := congrArg List.length hm64
    simp only [padded_scan_length,hn,h65Word,List.length_nil,List.length_cons,
      List.length_append] at hh
    omega
  obtain ⟨c,C,h64Word⟩ := List.exists_cons_of_ne_nil h64ne
  have hc : c≤18 := h64 c (by rw [h64Word]; exact List.mem_cons_self)
  have h64r : exitCarry (Q 64).reverse 1≤1 :=
    exit_bound (Q 64).reverse 1 (by decide)
      (fun x hx => h64 x (List.mem_reverse.mp hx))
  have he13 : e≤13 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hm64
    rw [h64Word,padded_scan_cons] at hh
    simp only [h65Word,List.headD_cons,List.cons_append,Nat.add_zero] at hh
    rw [← h64Word] at hh
    have hmod : c%10<10 := Nat.mod_lt c (by decide)
    omega
  have h68ne : Q 68≠[] := by
    intro hn
    have hh := congrArg (fun W : List Nat => W.headD 0) hd68.2
    simp [hn,paddedScan,digits,exitCarry] at hh
  obtain ⟨x,X,h68Word⟩ := List.exists_cons_of_ne_nil h68ne
  have hx : x≤18 := h68 x (by rw [h68Word]; exact List.mem_cons_self)
  have hX : bounded X := fun y hy => h68 y
    (by rw [h68Word]; exact List.mem_cons_of_mem x hy)
  have hXr : exitCarry X.reverse 0≤1 := exit_bound X.reverse 0 (by decide)
    (fun y hy => hX y (List.mem_reverse.mp hy))
  have h68Reverse : (x+exitCarry X.reverse 0)/10=0 := by
    simpa only [h68Word,List.reverse_cons,exit_append,exitCarry] using hd68.1
  have h68Head : (x+1)%10+9=17 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hd68.2
    simpa only [h68Word,padded_scan_cons,List.headD_cons] using hh
  have hx7 : x=7 := head68_scalar x (exitCarry X.reverse 0) hx hXr h68Reverse h68Head
  have h67ne : Q 67≠[] := by
    intro hn
    have hh := hd67.2.1
    simp [hn,exitCarry] at hh
  obtain ⟨z,B,h67Word⟩ := List.exists_cons_of_ne_nil h67ne
  have hz : z≤18 := h67 z (by rw [h67Word]; exact List.mem_cons_self)
  have hB : bounded B := fun y hy => h67 y
    (by rw [h67Word]; exact List.mem_cons_of_mem z hy)
  have hBr : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun y hy => hB y (List.mem_reverse.mp hy))
  have h67Reverse : (z+exitCarry B.reverse 0)/10=1 := by
    simpa only [h67Word,List.reverse_cons,exit_append,exitCarry] using hd67.2.1
  have h67Head : (z+1)%10+(z+exitCarry B.reverse 0)%10=7 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hd67.2.2
    simpa only [h68Word,hx7,h67Word,aligned_cons,List.headD_cons] using hh.symm
  obtain ⟨hz13,hBReverse⟩ := head67_scalar z (exitCarry B.reverse 0)
    hz hBr h67Reverse h67Head
  let g := e%10+(e+r)%10
  let J := aligned A (e/10) 1
  have h66Word : Q 66=g::J := by
    simpa only [h65Word,aligned_cons,Nat.add_zero,g,J,r] using hd65.2.2
  have hg : g≤18 := h66 g (by rw [h66Word]; exact List.mem_cons_self)
  have hJ : bounded J := fun y hy => h66 y
    (by rw [h66Word]; exact List.mem_cons_of_mem g hy)
  let j := exitCarry J.reverse 0
  have hj : j≤1 := exit_bound J.reverse 0 (by decide)
    (fun y hy => hJ y (List.mem_reverse.mp hy))
  have h66Reverse : exitCarry (Q 66).reverse 0=(g+j)/10 := by
    simp only [h66Word,List.reverse_cons,exit_append,exitCarry,j]
  have h66Head : (g+1)%10+7+(g+j)/10=13 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hm66
    rw [h66Reverse,h66Word,padded_scan_cons] at hh
    simpa only [h67Word,hz13,List.cons_append,List.headD_cons,Nat.add_assoc] using hh
  have hgCases := head66_scalar g j hg hj h66Head
  have hImageCases : e%10+(e+r)%10=5 ∨ e%10+(e+r)%10=14 := by
    simpa only [g] using hgCases
  obtain ⟨he12,hrOne⟩ := head65_scalar e r he13 hr her hImageCases
  have word65 : Q 65=12::A := by simpa only [he12] using h65Word
  have word66 : Q 66=5::aligned A 1 1 := by
    simpa only [g,J,he12,hrOne,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] using h66Word
  have word67 : Q 67=13::B := by simpa only [hz13] using h67Word
  have word68 : Q 68=7::aligned B 1 0 := by
    simpa only [word67,aligned_cons,hBReverse,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hd67.2.2
  have hAI : bounded (aligned A 1 1) := fun y hy => h66 y
    (by rw [word66]; exact List.mem_cons_of_mem 5 hy)
  have hBI : bounded (aligned B 1 0) := fun y hy => h68 y
    (by rw [word68]; exact List.mem_cons_of_mem 7 hy)
  have hAIr : exitCarry (aligned A 1 1).reverse 0≤1 :=
    exit_bound (aligned A 1 1).reverse 0 (by decide)
      (fun y hy => hAI y (List.mem_reverse.mp hy))
  have hBIr : exitCarry (aligned B 1 0).reverse 0≤1 :=
    exit_bound (aligned B 1 0).reverse 0 (by decide)
      (fun y hy => hBI y (List.mem_reverse.mp hy))
  have h66Zero : exitCarry (Q 66).reverse 0=0 := by
    rw [word66,List.reverse_cons,exit_append]
    change (5+exitCarry (aligned A 1 1).reverse 0)/10=0
    omega
  have hAForward : exitCarry A 1=1 := by
    simpa only [word65,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hd65.1
  have hBForward : exitCarry B 1=0 := by
    simpa only [word67,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hd67.1
  have hBne : B≠[] := by
    intro hn
    have hh := hBForward
    simp [hn,exitCarry] at hh
  have hFiveMod : (5+exitCarry (aligned A 1 1).reverse 0)%10=
      5+exitCarry (aligned A 1 1).reverse 0 := by omega
  have hSevenMod : (7+exitCarry (aligned B 1 0).reverse 0)%10=
      7+exitCarry (aligned B 1 0).reverse 0 := by omega
  have hResidual66 : paddedScan (aligned A 1 1) 0 0
      (5+exitCarry (aligned A 1 1).reverse 0) 2=B++[4] := by
    have hh := hm66
    rw [h66Zero,word66,padded_scan_cons,word67] at hh
    simpa only [List.cons_append,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,
      hFiveMod] using (List.cons.inj hh).2
  have hResidual68 : paddedScan (aligned B 1 0) 0 0
      (7+exitCarry (aligned B 1 0).reverse 0) 8=Q 69 := by
    have hh := hd68.2
    rw [word68,padded_scan_cons] at hh
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hSevenMod] using (List.cons.inj hh).2
  have hAne : A≠[] := by
    intro hn
    have hh := congrArg List.length hResidual66
    simp only [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      hn,List.length_nil,List.length_append,List.length_cons] at hh
    have hb0 : B.length=0 := by omega
    exact hBne (List.eq_nil_of_length_eq_zero hb0)
  have hState65 := padded_terminal16_state (Q 64) (Q 65++[10])
    0 1 (3+exitCarry (Q 64).reverse 1) 4 3
    h64 (by decide) (by decide) (by decide) (by omega) hm64.symm
  have hState65Word : Terminal16State (12::(A++[10,13])) 3 := by
    simpa only [word65,List.append_assoc,List.cons_append,List.nil_append,Nat.reduceAdd]
      using hState65
  have hAState : Terminal16State (A++[10,13]) 9 :=
    terminal16_normal_step (A++[10,13]) 3 12 hState65Word (by decide) (by decide)
  have hState67 := padded_terminal16_state (aligned A 1 1) (B++[4])
    0 0 (5+exitCarry (aligned A 1 1).reverse 0) 2 5
    hAI (by decide) (by decide) (by decide) (by omega) hResidual66.symm
  have hBState : Terminal16State (B++[4,10]) 5 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,Nat.reduceAdd] using hState67
  have h69State : Terminal16State (Q 69++[16]) 7 := by
    have hh := padded_terminal16_state (aligned B 1 0) (Q 69)
      0 0 (7+exitCarry (aligned B 1 0).reverse 0) 8 7
      hBI (by decide) (by decide) (by decide) (by omega) hResidual68.symm
    simpa only [Nat.reduceAdd] using hh
  refine ⟨A,B,{
    returning := h
    word65 := word65
    word66 := word66
    word67 := word67
    word68 := word68
    source65_tail := ?_
    source67_tail := ?_
    bounded65_tail := hA
    bounded67_tail := hB
    bounded65_image := hAI
    bounded67_image := hBI
    nonempty65_tail := hAne
    nonempty67_tail := hBne
    reverse65_tail := hrOne
    forward65_tail := hAForward
    reverse67_tail := hBReverse
    forward67_tail := hBForward
    image65_reverse := h66Zero
    image67_reverse := hd68.1
    full64 := hm64
    full65 := hd65.2.2
    full66 := hm66
    full67 := hd67.2.2
    full68 := hd68.2
    residual66 := hResidual66
    residual68 := hResidual68
    state65_tail := hAState
    state67_tail := hBState
    state69 := h69State }⟩
  · simp only [word65,List.tail_cons]
  · simp only [word67,List.tail_cons]

#print axioms phase64_phase68_forced_twelve
/-- The high phase61 alternatives are restricted by the actual future
phase68 collar, with the complete twelve/thirteen carrier returned. -/
theorem phase61_high_head_cases
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hLower : 10≤(Q 61).headD 0) :
    ∃ A B, SixtyFiveTwelveSixtyNineData Q A B ∧
      ((Q 61).headD 0=11 ∨ (Q 61).headD 0=13 ∨
       (Q 61).headD 0=15 ∨ (Q 61).headD 0=17 ∨ (Q 61).headD 0=18) := by
  obtain ⟨A65,B67,hLater⟩ := phase64_phase68_forced_twelve Q h
  have he61 := h 61 (by decide)
  change Accept (leftFrame (tableFrame 61) 0 4 8)
    (Q 61++[4,4]) (Q 62++[8,8]) at he61
  have he62 := h 62 (by decide)
  change Accept (leftFrame (tableFrame 62) 0 8 16)
    (Q 62++[8,8]) (Q 63++[16,16]) at he62
  have he63 := h 63 (by decide)
  change Accept (leftFrame (tableFrame 63) 1 7 14)
    (Q 63++[16,16]) (Q 64++[14,14]) at he63
  have he64 := h 64 (by decide)
  change Accept (leftFrame (tableFrame 64) 1 5 10)
    (Q 64++[14,14]) (Q 65++[10,10]) at he64
  have h61 : bounded (Q 61) := fun x hx => he61.1 x (List.mem_append_left _ hx)
  have h62 : bounded (Q 62) := fun x hx => he62.1 x (List.mem_append_left _ hx)
  have h63 : bounded (Q 63) := fun x hx => he63.1 x (List.mem_append_left _ hx)
  have h64 : bounded (Q 64) := fun x hx => he64.1 x (List.mem_append_left _ hx)
  have hd61 := phase61_aligned (Q 61) (Q 62) he61
  have hm62 := phase62_complete (Q 62) (Q 63) he62
  have hd63 := phase63_aligned (Q 63) (Q 64) he63
  have hm64 := hLater.full64
  have h61ne : Q 61≠[] := by
    intro hn
    simp only [hn,List.headD_nil] at hLower
    omega
  obtain ⟨x,A,h61Word⟩ := List.exists_cons_of_ne_nil h61ne
  have hx0 : 10≤x := by simpa only [h61Word,List.headD_cons] using hLower
  have hx1 : x≤18 := h61 x (by rw [h61Word]; exact List.mem_cons_self)
  have hA : bounded A := fun z hz => h61 z
    (by rw [h61Word]; exact List.mem_cons_of_mem x hz)
  let r := exitCarry A.reverse 0
  have hr : r≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => hA z (List.mem_reverse.mp hz))
  let g := x%10+(x+r)%10
  let J := aligned A (x/10) 0
  have h62Word : Q 62=g::J := by
    simpa only [h61Word,aligned_cons,Nat.add_zero,g,J,r] using hd61.2.2
  have hJ : bounded J := fun z hz => h62 z
    (by rw [h62Word]; exact List.mem_cons_of_mem g hz)
  let j := exitCarry J.reverse 0
  have hj : j≤1 := exit_bound J.reverse 0 (by decide)
    (fun z hz => hJ z (List.mem_reverse.mp hz))
  have h62Reverse : exitCarry (Q 62).reverse 0=(g+j)/10 := by
    simp only [h62Word,List.reverse_cons,exit_append,exitCarry,j]
  have h63ne : Q 63≠[] := by
    intro hn
    have hh := congrArg List.length hm62
    simp only [padded_scan_length,h62Word,hn,List.length_cons,List.length_append,
      List.length_nil] at hh
    omega
  obtain ⟨b,B,h63Word⟩ := List.exists_cons_of_ne_nil h63ne
  have hB : bounded B := fun z hz => h63 z
    (by rw [h63Word]; exact List.mem_cons_of_mem b hz)
  let v := exitCarry B.reverse 1
  have hv : v≤1 := exit_bound B.reverse 1 (by decide)
    (fun z hz => hB z (List.mem_reverse.mp hz))
  have hHead62 : (g+1)%10+1+(g+j)/10=b := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hm62
    rw [h62Reverse,h62Word,padded_scan_cons] at hh
    simpa only [h63Word,List.cons_append,List.headD_cons,Nat.add_assoc] using hh
  have hReverse63 : (b+v)/10=0 := by
    simpa only [h63Word,List.reverse_cons,exit_append,exitCarry,v] using hd63.2.1
  let y := (b+1)%10+(b+v)%10
  let V := aligned B ((b+1)/10) 1
  have h64Word : Q 64=y::V := by
    simpa only [h63Word,aligned_cons,y,V,v] using hd63.2.2
  have hV : bounded V := fun z hz => h64 z
    (by rw [h64Word]; exact List.mem_cons_of_mem y hz)
  let w := exitCarry V.reverse 1
  have hw : w≤1 := exit_bound V.reverse 1 (by decide)
    (fun z hz => hV z (List.mem_reverse.mp hz))
  have h64Reverse : exitCarry (Q 64).reverse 1=(y+w)/10 := by
    simp only [h64Word,List.reverse_cons,exit_append,exitCarry,w]
  have hHead64 : y%10+3+(y+w)/10=12 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hm64
    rw [h64Reverse,h64Word,padded_scan_cons] at hh
    simpa only [hLater.word65,List.cons_append,List.headD_cons,
      Nat.add_zero,Nat.add_assoc] using hh
  have hCases := high_head61_scalar x r g j b v y w
    hx0 hx1 hr hj hv hw rfl hHead62 hReverse63 rfl hHead64
  refine ⟨A65,B67,hLater,?_⟩
  simpa only [h61Word,List.headD_cons] using hCases

#print axioms phase61_high_head_cases

private theorem eighteen_state_eight_scalar
    (k t g j b v w : Nat)
    (hk0 : 7≤k) (hk1 : k≤9) (ht : t≤1) (hj : j≤1) (hv : v≤1)
    (hKReverse : (k+t)/10=0)
    (hImage : g=(k+1)%10+(k+t)%10)
    (hHead : (g+1)%10+6+(g+j)/10=b)
    (hRReverse : (b+v)/10=0)
    (hIReverse : ((b+1)%10+(b+v)%10+w)/10=0) : False := by
  have hk7 : k≠7 := by
    intro hSeven
    subst k
    have hg : g=15+t := by omega
    have hq : (g+j)/10=1 := by omega
    have hb : b=13+t := by omega
    omega
  have hk8 : k≠8 := by
    intro hEight
    subst k
    have hg : g=17+t := by omega
    have hq : (g+j)/10=1 := by omega
    have hb : b=15+t := by omega
    omega
  have hk9 : k=9 := by omega
  have ht0 : t=0 := by omega
  have hg9 : g=9 := by omega
  have hq : (g+j)/10=j := by omega
  have hb : b=6+j := by omega
  have hI : 13≤(b+1)%10+(b+v)%10 := by omega
  omega

/-- The actual phase61--65 collar excludes an eighteen head when its
same arbitrary tail has the retained terminal state eight. The empty tail
is rejected from the complete phase62 map, not from an inlet-one bound. -/
theorem phase61_eighteen_state_eight_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (K : List Nat)
    (hWord : Q 61=18::K)
    (hState : Terminal16State (K++[10]) 8) : False := by
  obtain ⟨A65,B67,hLater⟩ := phase64_phase68_forced_twelve Q h
  have he61 := h 61 (by decide)
  change Accept (leftFrame (tableFrame 61) 0 4 8)
    (Q 61++[4,4]) (Q 62++[8,8]) at he61
  have he62 := h 62 (by decide)
  change Accept (leftFrame (tableFrame 62) 0 8 16)
    (Q 62++[8,8]) (Q 63++[16,16]) at he62
  have he63 := h 63 (by decide)
  change Accept (leftFrame (tableFrame 63) 1 7 14)
    (Q 63++[16,16]) (Q 64++[14,14]) at he63
  have h61 : bounded (Q 61) := fun x hx => he61.1 x (List.mem_append_left _ hx)
  have h62 : bounded (Q 62) := fun x hx => he62.1 x (List.mem_append_left _ hx)
  have h63 : bounded (Q 63) := fun x hx => he63.1 x (List.mem_append_left _ hx)
  have he64 := h 64 (by decide)
  change Accept (leftFrame (tableFrame 64) 1 5 10)
    (Q 64++[14,14]) (Q 65++[10,10]) at he64
  have h64 : bounded (Q 64) := fun x hx => he64.1 x (List.mem_append_left _ hx)
  have hd61 := phase61_aligned (Q 61) (Q 62) he61
  have hm62 := phase62_complete (Q 62) (Q 63) he62
  have hd63 := phase63_aligned (Q 63) (Q 64) he63
  have hK : bounded K := fun x hx => h61 x
    (by rw [hWord]; exact List.mem_cons_of_mem 18 hx)
  let r := exitCarry K.reverse 0
  have hr : r≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  let J := aligned K 1 0
  have hMod18 : (18+r)%10=8+r := by omega
  have h62Word : Q 62=(16+r)::J := by
    have hh := hd61.2.2
    rw [hWord,aligned_cons] at hh
    change Q 62=(18%10+(18+r)%10)::J at hh
    have hSum : 18%10+(18+r)%10=16+r := by omega
    simpa only [hSum] using hh
  have hJ : bounded J := fun x hx => h62 x
    (by rw [h62Word]; exact List.mem_cons_of_mem (16+r) hx)
  let j := exitCarry J.reverse 0
  have hj : j≤1 := exit_bound J.reverse 0 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have h62Reverse : exitCarry (Q 62).reverse 0=1 := by
    rw [h62Word,List.reverse_cons,exit_append]
    change (16+r+j)/10=1
    omega
  have h63ne : Q 63≠[] := by
    intro hn
    have hh := congrArg List.length hm62
    simp only [padded_scan_length,h62Word,hn,List.length_cons,List.length_append,
      List.length_nil] at hh
    omega
  obtain ⟨b,R,h63Word⟩ := List.exists_cons_of_ne_nil h63ne
  have hR : bounded R := fun x hx => h63 x
    (by rw [h63Word]; exact List.mem_cons_of_mem b hx)
  let v := exitCarry R.reverse 1
  have hv : v≤1 := exit_bound R.reverse 1 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hMod17 : (16+r+1)%10=7+r := by omega
  have hb : b=9+r := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hm62
    rw [h62Reverse,h62Word,padded_scan_cons] at hh
    simp only [h63Word,List.cons_append,List.headD_cons,hMod17,Nat.reduceAdd] at hh
    omega
  have hReverse63 : (b+v)/10=0 := by
    simpa only [h63Word,List.reverse_cons,exit_append,exitCarry,v] using hd63.2.1
  have hr0 : r=0 := by omega
  have hb9 : b=9 := by omega
  have hv0 : v=0 := by omega
  have hKReverse : exitCarry K.reverse 0=0 := hr0
  have hRReverse : exitCarry R.reverse 1=0 := hv0
  have word62 : Q 62=16::J := by
    simpa only [hr0,Nat.add_zero] using h62Word
  have word63 : Q 63=9::R := by
    simpa only [hb9] using h63Word
  have hSixMod : (16+j)%10=6+j := by omega
  have hResidual62 : paddedScan J 1 0 (6+j) 8=R++[16] := by
    have hh := hm62
    rw [h62Reverse,word62,padded_scan_cons,word63] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan J 1 0 ((16+j)%10) 8=R++[16] at ht
    simpa only [hSixMod] using ht
  have word64 : Q 64=9::aligned R 1 1 := by
    simpa only [word63,aligned_cons,hRReverse,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hd63.2.2
  have hI : bounded (aligned R 1 1) := fun x hx => h64 x
    (by rw [word64]; exact List.mem_cons_of_mem 9 hx)
  let w := exitCarry (aligned R 1 1).reverse 1
  have hw : w≤1 := exit_bound (aligned R 1 1).reverse 1 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have h64Reverse : exitCarry (Q 64).reverse 1=(9+w)/10 := by
    simp only [word64,List.reverse_cons,exit_append,exitCarry,w]
  have hImageZero : exitCarry (aligned R 1 1).reverse 1=0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hLater.full64
    rw [h64Reverse,word64,padded_scan_cons] at hh
    simp only [hLater.word65,List.cons_append,List.headD_cons,
      Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] at hh
    change w=0
    omega
  have hRne : R≠[] := by
    intro hn
    have hh := hRReverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  have hKne : K≠[] := by
    intro hn
    have hh := congrArg List.length hResidual62
    simp only [padded_scan_length,J,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      hn,List.length_nil,List.length_append,List.length_cons] at hh
    have hRLength : R.length=0 := by omega
    exact hRne (List.eq_nil_of_length_eq_zero hRLength)
  obtain ⟨k,A,hKWord⟩ := List.exists_cons_of_ne_nil hKne
  have hA : bounded A := fun x hx => hK x
    (by rw [hKWord]; exact List.mem_cons_of_mem k hx)
  let t := exitCarry A.reverse 0
  have ht : t≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hKq : (k+t)/10=0 := by
    simpa only [hKWord,List.reverse_cons,exit_append,exitCarry,t] using hKReverse
  have hk1 : k≤9 := by omega
  have hk0 : 7≤k := by
    have hh := (terminal16_head_bounds (K++[10]) 8 hState).1
    simp only [hKWord,List.cons_append,List.headD_cons] at hh
    omega
  let g := (k+1)%10+(k+t)%10
  let H := aligned A ((k+1)/10) 0
  have hJWord : J=g::H := by
    simp only [J,hKWord,aligned_cons,g,H,t]
  have hH : bounded H := fun x hx => hJ x
    (by rw [hJWord]; exact List.mem_cons_of_mem g hx)
  let z := exitCarry H.reverse 0
  have hz : z≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hJReverse : j=(g+z)/10 := by
    simp only [j,hJWord,List.reverse_cons,exit_append,exitCarry,z]
  obtain ⟨u,B,hRWord⟩ := List.exists_cons_of_ne_nil hRne
  have hB : bounded B := fun x hx => hR x
    (by rw [hRWord]; exact List.mem_cons_of_mem u hx)
  let q := exitCarry B.reverse 1
  have hq : q≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hRHead : (g+1)%10+6+(g+z)/10=u := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hResidual62
    rw [hJReverse,hJWord,padded_scan_cons] at hh
    simpa only [hRWord,List.cons_append,List.headD_cons,Nat.add_assoc] using hh
  have hRq : (u+q)/10=0 := by
    simpa only [hRWord,List.reverse_cons,exit_append,exitCarry,q] using hRReverse
  have hIq :
      ((u+1)%10+(u+q)%10+
        exitCarry (aligned B ((u+1)/10) 1).reverse 1)/10=0 := by
    simpa only [hRWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,q]
      using hImageZero
  exact eighteen_state_eight_scalar k t g z u q
    (exitCarry (aligned B ((u+1)/10) 1).reverse 1)
    hk0 hk1 ht hz hq hKq rfl hRHead hRq hIq

#print axioms phase61_eighteen_state_eight_impossible


/-- Public whole-word interface for the four original61--64 frames.
The complete Returning guard and literal accepted frames are retained. -/
structure SixtyOneSixtyFourReturningData (Q : Nat → List Nat) : Prop where
  returning : ReturningLeftCap 0 Q
  frame61 : Accept (leftFrame (tableFrame 61) 0 4 8)
    (Q 61++[4,4]) (Q 62++[8,8])
  frame62 : Accept (leftFrame (tableFrame 62) 0 8 16)
    (Q 62++[8,8]) (Q 63++[16,16])
  frame63 : Accept (leftFrame (tableFrame 63) 1 7 14)
    (Q 63++[16,16]) (Q 64++[14,14])
  frame64 : Accept (leftFrame (tableFrame 64) 1 5 10)
    (Q 64++[14,14]) (Q 65++[10,10])
  bounded61 : bounded (Q 61)
  bounded62 : bounded (Q 62)
  bounded63 : bounded (Q 63)
  bounded64 : bounded (Q 64)
  bounded65 : bounded (Q 65)
  forward61 : exitCarry (Q 61) 0=0
  reverse61 : exitCarry (Q 61).reverse 0=1
  full61 : Q 62=aligned (Q 61) 0 0
  full62 : paddedScan (Q 62) 1 0
    (1+exitCarry (Q 62).reverse 0) 8=Q 63++[16]
  forward63 : exitCarry (Q 63) 1=1
  reverse63 : exitCarry (Q 63).reverse 1=0
  full63 : Q 64=aligned (Q 63) 1 1
  full64 : paddedScan (Q 64) 0 1
    (3+exitCarry (Q 64).reverse 1) 4=Q 65++[10]

theorem phase61_phase64_returning_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    SixtyOneSixtyFourReturningData Q := by
  have he61 := h 61 (by decide)
  change Accept (leftFrame (tableFrame 61) 0 4 8)
    (Q 61++[4,4]) (Q 62++[8,8]) at he61
  have he62 := h 62 (by decide)
  change Accept (leftFrame (tableFrame 62) 0 8 16)
    (Q 62++[8,8]) (Q 63++[16,16]) at he62
  have he63 := h 63 (by decide)
  change Accept (leftFrame (tableFrame 63) 1 7 14)
    (Q 63++[16,16]) (Q 64++[14,14]) at he63
  have he64 := h 64 (by decide)
  change Accept (leftFrame (tableFrame 64) 1 5 10)
    (Q 64++[14,14]) (Q 65++[10,10]) at he64
  have he65 := h 65 (by decide)
  change Accept (leftFrame (tableFrame 65) 1 1 2)
    (Q 65++[10,10]) (Q 66++[2,2]) at he65
  have hd61 := phase61_aligned (Q 61) (Q 62) he61
  have hm62 := phase62_complete (Q 62) (Q 63) he62
  have hd63 := phase63_aligned (Q 63) (Q 64) he63
  have hm64 := phase64_complete (Q 64) (Q 65) he64
  exact
    { returning := h
      frame61 := he61
      frame62 := he62
      frame63 := he63
      frame64 := he64
      bounded61 := fun x hx => he61.1 x (List.mem_append_left _ hx)
      bounded62 := fun x hx => he62.1 x (List.mem_append_left _ hx)
      bounded63 := fun x hx => he63.1 x (List.mem_append_left _ hx)
      bounded64 := fun x hx => he64.1 x (List.mem_append_left _ hx)
      bounded65 := fun x hx => he65.1 x (List.mem_append_left _ hx)
      forward61 := hd61.1
      reverse61 := hd61.2.1
      full61 := hd61.2.2
      full62 := hm62
      forward63 := hd63.1
      reverse63 := hd63.2.1
      full63 := hd63.2.2
      full64 := hm64 }

#print axioms phase61_phase64_returning_trace

end PhaseSixtyFiveTwelveForced
end UniformCapLeftTailDynamics
