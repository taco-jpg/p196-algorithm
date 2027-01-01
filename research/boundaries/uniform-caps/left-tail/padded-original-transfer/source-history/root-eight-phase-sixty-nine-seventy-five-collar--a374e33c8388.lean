import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSixty

/-! The actual69--75 collar retains every whole-word map and the terminal
flush at75. Four exact frame identities reuse the accepted54/55/58/59
interfaces. The literal state7 at69 then restricts its predecessor tail
at67 without discarding an arbitrary tail or inventing a carry inlet.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseSixtyFiveTwelveForced
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyNineSeventyFiveCollar



private theorem phase69_aligned (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 69) 1 7 14)
      (A++[16,16]) (Z++[14,14])) :
    exitCarry A 1=1 ∧ exitCarry A.reverse 1=1 ∧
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
  have hp0 : (tableFrame 69).prefix0=false := rfl
  have hp1 : (tableFrame 69).prefix1=true := rfl
  have hg : (if exitCarry A.reverse 1=0 then false
      else true)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hAr : exitCarry A.reverse 1=1 := by
    by_cases hz : exitCarry A.reverse 1=0
    · simp [hz] at hg
    · omega
  have hl : (tableFrame 69).lowIn=1 := rfl
  have hH0 : (tableFrame 69).highLeft0=[] := rfl
  have hH1 : (tableFrame 69).highLeft1=[] := rfl
  have hR : (tableFrame 69).highRight0.length=1 := rfl
  have hTL : (tableFrame 69).targetLeft=[] := rfl
  have hTR : (tableFrame 69).targetRight.length=1 := rfl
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

private theorem phase74_complete (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 74) 0 8 16)
      (D++[8,8]) (Z++[16,16])) :
    paddedScan D 0 0 (5+exitCarry D.reverse 0) 8=Z++[16] := by
  have hD : bounded D := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry D 0≤1 := exit_bound D 0 (by decide) hD
  have hr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hfq : (8+exitCarry D 0)/10=0 := by omega
  have hfm : (8+exitCarry D 0)%10=8+exitCarry D 0 := by omega
  have hlo : digits (D++[8,8]) 0=
      digits D 0++[8+exitCarry D 0,8] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (D++[8,8]).reverse 0).reverse=
      (digits D.reverse 0).reverse++[8,8] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[8,8]).reverse 0=exitCarry D.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 74).lowIn=0 := rfl
  have hH0 : (tableFrame 74).highLeft0=[5] := rfl
  have hH1 : (tableFrame 74).highLeft1=[6] := rfl
  have hR : (tableFrame 74).highRight0=[] := rfl
  have hTL : (tableFrame 74).targetLeft=[] := rfl
  have hTR : (tableFrame 74).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[8,8]).reverse 0=0 then
        (tableFrame 74).highLeft0 else (tableFrame 74).highLeft1)=
      [5+exitCarry D.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 0=0
    · simp [hz,hH0]
    · have ho : exitCarry D.reverse 0=1 := by omega
      simp [ho,hH1]
  have hwnd : window (D++[8,8]) 0 0 [8]
      [5+exitCarry D.reverse 0] []=Z++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 0++[8+exitCarry D 0]).length=
      ((5+exitCarry D.reverse 0)::(digits D.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8,8]) (l₂' := [8,8]) hlen
  have hraw : window (D++[8,8]) 0 0 [8]
      [5+exitCarry D.reverse 0] []=
      paddedScan D 0 0 (5+exitCarry D.reverse 0) 8++[16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [paddedScan,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : (paddedScan D 0 0 (5+exitCarry D.reverse 0) 8)++[16,16]=
      (Z++[16])++[16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw.symm.trans hwnd
  exact List.append_cancel_right he

private theorem phase75_consumed (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 75) 1 7 14)
      (A++[16,16]) (Z++[14,14])) :
    exitCarry A.reverse 1=0 ∧
      aligned A 1 1++[13+exitCarry A 1]=13::Z := by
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
  have hp0 : (tableFrame 75).prefix0=true := rfl
  have hp1 : (tableFrame 75).prefix1=false := rfl
  have hg : (if exitCarry A.reverse 1=0 then true
      else false)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hAr : exitCarry A.reverse 1=0 := by
    by_cases hz : exitCarry A.reverse 1=0
    · exact hz
    · have hOne : exitCarry A.reverse 1=1 := by omega
      simp [hOne] at hg
  have hl : (tableFrame 75).lowIn=1 := rfl
  have hH0 : (tableFrame 75).highLeft0=[] := rfl
  have hH1 : (tableFrame 75).highLeft1=[] := rfl
  have hR : (tableFrame 75).highRight0.length=1 := rfl
  have hTL : (tableFrame 75).targetLeft=[13] := rfl
  have hTR : (tableFrame 75).targetRight.length=0 := rfl
  have hwnd : window (A++[16,16]) 1 1 [7] [] [7]=13::(Z++[14,14]) := by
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
      (13::Z)++[14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw.symm.trans hwnd
  exact ⟨hAr,List.append_cancel_right he⟩

private theorem phase75_head_scalar (x c : Nat)
    (hx : x≤18) (hc : c≤1)
    (hr : (x+c)/10=0)
    (hh : (x+1)%10+(x+c)%10=13) : x=6 ∧ c=0 := by
  have hxc : x+c<10 := by omega
  by_cases hNine : x=9
  · have hc0 : c=0 := by omega
    subst x
    subst c
    simp only [Nat.reduceAdd,Nat.reduceMod] at hh <;> omega
  · have hx8 : x≤8 := by omega
    rw [Nat.mod_eq_of_lt (show x+1<10 by omega),
      Nat.mod_eq_of_lt hxc] at hh
    omega


structure SixtyNineSeventySixData (Q : Nat → List Nat) : Prop where
  returning : ReturningLeftCap 0 Q
  frame69 : Accept (leftFrame (tableFrame 69) 1 7 14)
    (Q 69++[16,16]) (Q 70++[14,14])
  frame70 : Accept (leftFrame (tableFrame 70) 1 5 10)
    (Q 70++[14,14]) (Q 71++[10,10])
  frame71 : Accept (leftFrame (tableFrame 71) 1 1 2)
    (Q 71++[10,10]) (Q 72++[2,2])
  frame72 : Accept (leftFrame (tableFrame 72) 0 2 4)
    (Q 72++[2,2]) (Q 73++[4,4])
  frame73 : Accept (leftFrame (tableFrame 73) 0 4 8)
    (Q 73++[4,4]) (Q 74++[8,8])
  frame74 : Accept (leftFrame (tableFrame 74) 0 8 16)
    (Q 74++[8,8]) (Q 75++[16,16])
  frame75 : Accept (leftFrame (tableFrame 75) 1 7 14)
    (Q 75++[16,16]) (Q 76++[14,14])
  bounded69 : bounded (Q 69)
  bounded70 : bounded (Q 70)
  bounded71 : bounded (Q 71)
  bounded72 : bounded (Q 72)
  bounded73 : bounded (Q 73)
  bounded74 : bounded (Q 74)
  bounded75 : bounded (Q 75)
  bounded76 : bounded (Q 76)
  forward69 : exitCarry (Q 69) 1=1
  reverse69 : exitCarry (Q 69).reverse 1=1
  full69 : Q 70=aligned (Q 69) 1 1
  full70 : paddedScan (Q 70) 1 1
    (5+exitCarry (Q 70).reverse 1) 4=Q 71++[10]
  forward71 : exitCarry (Q 71) 0=1
  reverse71 : exitCarry (Q 71).reverse 1=1
  full71 : Q 72=aligned (Q 71) 0 1
  full72 : paddedScan (Q 72) 1 0
    (8+exitCarry (Q 72).reverse 0) 2=Q 73++[4]
  forward73 : exitCarry (Q 73) 1=0
  reverse73 : exitCarry (Q 73).reverse 0=1
  full73 : Q 74=aligned (Q 73) 1 0
  full74 : paddedScan (Q 74) 0 0
    (5+exitCarry (Q 74).reverse 0) 8=Q 75++[16]
  reverse75 : exitCarry (Q 75).reverse 1=0
  full75 : aligned (Q 75) 1 1++[13+exitCarry (Q 75) 1]=13::Q 76
  word75 : Q 75=6::(Q 75).tail
  tail75_reverse : exitCarry (Q 75).tail.reverse 1=0
  tail75_map : aligned (Q 75).tail 0 1++
    [13+exitCarry (Q 75).tail 0]=Q 76
  nonempty69 : Q 69≠[]
  nonempty71 : Q 71≠[]
  nonempty73 : Q 73≠[]
  nonempty75 : Q 75≠[]


theorem phase69_phase75_returning_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    SixtyNineSeventySixData Q := by
  have he69 := h 69 (by decide)
  change Accept (leftFrame (tableFrame 69) 1 7 14)
    (Q 69++[16,16]) (Q 70++[14,14]) at he69
  have he70 := h 70 (by decide)
  change Accept (leftFrame (tableFrame 70) 1 5 10)
    (Q 70++[14,14]) (Q 71++[10,10]) at he70
  have he71 := h 71 (by decide)
  change Accept (leftFrame (tableFrame 71) 1 1 2)
    (Q 71++[10,10]) (Q 72++[2,2]) at he71
  have he72 := h 72 (by decide)
  change Accept (leftFrame (tableFrame 72) 0 2 4)
    (Q 72++[2,2]) (Q 73++[4,4]) at he72
  have he73 := h 73 (by decide)
  change Accept (leftFrame (tableFrame 73) 0 4 8)
    (Q 73++[4,4]) (Q 74++[8,8]) at he73
  have he74 := h 74 (by decide)
  change Accept (leftFrame (tableFrame 74) 0 8 16)
    (Q 74++[8,8]) (Q 75++[16,16]) at he74
  have he75 := h 75 (by decide)
  change Accept (leftFrame (tableFrame 75) 1 7 14)
    (Q 75++[16,16]) (Q 76++[14,14]) at he75
  have he76 := h 76 (by decide)
  change Accept (leftFrame (tableFrame 0) 1 5 10)
    (Q 76++[14,14]) (Q 77++[10,10]) at he76
  have hAlias70 : leftFrame (tableFrame 70) 1 5 10=
      leftFrame (tableFrame 58) 1 5 10 := rfl
  have hAlias71 : leftFrame (tableFrame 71) 1 1 2=
      leftFrame (tableFrame 59) 1 1 2 := rfl
  have hAlias72 : leftFrame (tableFrame 72) 0 2 4=
      leftFrame (tableFrame 54) 0 2 4 := rfl
  have hAlias73 : leftFrame (tableFrame 73) 0 4 8=
      leftFrame (tableFrame 55) 0 4 8 := rfl
  have hd69 := phase69_aligned (Q 69) (Q 70) he69
  have hm70 : paddedScan (Q 70) 1 1
      (5+exitCarry (Q 70).reverse 1) 4=Q 71++[10] := by
    simpa only [paddedScan,PhaseFortyThreeTwoSixty.phase58Prefix] using
      PhaseFortyThreeTwoSixty.phase58_fourteen_complete (Q 70) (Q 71)
        (by simpa only [hAlias70] using he70)
  have hd71 := PhaseFortyThreeTwoSixty.phase59_ten_aligned (Q 71) (Q 72)
    (by simpa only [hAlias71] using he71)
  have hm72 : paddedScan (Q 72) 1 0
      (8+exitCarry (Q 72).reverse 0) 2=Q 73++[4] := by
    simpa only [paddedScan,PhaseFortyThreeTwoFiftyFive.phase54Prefix] using
      PhaseFortyThreeTwoFiftyFive.phase54_two_complete (Q 72) (Q 73)
        (by simpa only [hAlias72] using he72)
  have hd73 := PhaseFortyThreeTwoFiftyFive.phase55_four_complete (Q 73) (Q 74)
    (by simpa only [hAlias73] using he73)
  have hm74 := phase74_complete (Q 74) (Q 75) he74
  have hd75 := phase75_consumed (Q 75) (Q 76) he75
  have h75 : bounded (Q 75) :=
    fun x hx => he75.1 x (List.mem_append_left _ hx)
  have h75ne : Q 75≠[] := by
    intro hn
    have hh := congrArg (fun W : List Nat => W.headD 0) hd75.2
    simp only [hn,N152CarrySeparation.NeutralRunInverse.aligned,
      List.reverse_nil,digits,List.zipWith_nil_left,exitCarry,
      List.nil_append,List.headD_cons,Nat.reduceAdd] at hh <;> omega
  obtain ⟨x,T,h75Word⟩ := List.exists_cons_of_ne_nil h75ne
  have hx : x≤18 := h75 x (by rw [h75Word]; exact List.mem_cons_self)
  have hT : bounded T := fun y hy => h75 y
    (by rw [h75Word]; exact List.mem_cons_of_mem x hy)
  let c := exitCarry T.reverse 1
  have hc : c≤1 := exit_bound T.reverse 1 (by decide)
    (fun y hy => hT y (List.mem_reverse.mp hy))
  have hrev : (x+c)/10=0 := by
    simpa only [h75Word,List.reverse_cons,exit_append,exitCarry,c] using hd75.1
  have hhead : (x+1)%10+(x+c)%10=13 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hd75.2
    simpa only [h75Word,aligned_cons,List.cons_append,List.headD_cons,c] using hh
  obtain ⟨hx6,hc0⟩ := phase75_head_scalar x c hx hc hrev hhead
  have h75Six : Q 75=6::T := by simpa only [hx6] using h75Word
  have hTZero : exitCarry T.reverse 1=0 := hc0
  have hTail75 : T=(Q 75).tail := by simp only [h75Six,List.tail_cons]
  have hTailMap : aligned T 0 1++[13+exitCarry T 0]=Q 76 := by
    have hh := hd75.2
    rw [h75Six,aligned_cons,hTZero] at hh
    change 13::(aligned T 0 1++[13+exitCarry T 0])=13::Q 76 at hh
    exact (List.cons.inj hh).2
  have h73ne : Q 73≠[] := by
    intro hn
    have hh := congrArg List.length hm74
    simp only [hd73.2.2,hn,padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_nil,List.length_append,List.length_cons] at hh
    exact h75ne (List.eq_nil_of_length_eq_zero (by omega))
  have h71ne : Q 71≠[] := by
    intro hn
    have hh := congrArg List.length hm72
    simp only [hd71.2.2,hn,padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_nil,List.length_append,List.length_cons] at hh
    exact h73ne (List.eq_nil_of_length_eq_zero (by omega))
  have h69ne : Q 69≠[] := by
    intro hn
    have hh := congrArg List.length hm70
    simp only [hd69.2.2,hn,padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_nil,List.length_append,List.length_cons] at hh
    exact h71ne (List.eq_nil_of_length_eq_zero (by omega))
  exact
    { returning := h
      frame69 := he69
      frame70 := he70
      frame71 := he71
      frame72 := he72
      frame73 := he73
      frame74 := he74
      frame75 := he75
      bounded69 := fun y hy => he69.1 y (List.mem_append_left _ hy)
      bounded70 := fun y hy => he70.1 y (List.mem_append_left _ hy)
      bounded71 := fun y hy => he71.1 y (List.mem_append_left _ hy)
      bounded72 := fun y hy => he72.1 y (List.mem_append_left _ hy)
      bounded73 := fun y hy => he73.1 y (List.mem_append_left _ hy)
      bounded74 := fun y hy => he74.1 y (List.mem_append_left _ hy)
      bounded75 := h75
      bounded76 := fun y hy => he76.1 y (List.mem_append_left _ hy)
      forward69 := hd69.1
      reverse69 := hd69.2.1
      full69 := hd69.2.2
      full70 := hm70
      forward71 := hd71.1
      reverse71 := hd71.2.1
      full71 := hd71.2.2
      full72 := hm72
      forward73 := hd73.1
      reverse73 := hd73.2.1
      full73 := hd73.2.2
      full74 := hm74
      reverse75 := hd75.1
      full75 := hd75.2
      word75 := by simpa only [hTail75] using h75Six
      tail75_reverse := by simpa only [hTail75] using hTZero
      tail75_map := by simpa only [hTail75] using hTailMap
      nonempty69 := h69ne
      nonempty71 := h71ne
      nonempty73 := h73ne
      nonempty75 := h75ne }


private theorem phase74_head_scalar
    (x c g q : Nat) (hx : x≤18) (hc : c≤1) (hg : g≤18) (hq : q≤1)
    (hr : (x+c)/10=1)
    (hCoeff : g=(x+1)%10+(x+c)%10)
    (hOut : g%10+5+(g+q)/10=6) :
    (x=10 ∧ c=0) ∨ (x=14 ∧ c=1) := by
  have hgCases : g=1 ∨ g=10 := by
    by_cases hl : g<10
    · rw [Nat.mod_eq_of_lt hl] at hOut
      have hg1 : g≤1 := by omega
      have hDiv : (g+q)/10=0 := by omega
      rw [hDiv] at hOut
      exact Or.inl (by omega)
    · have hMod : g%10=g-10 := by omega
      have hDiv : (g+q)/10=1 := by omega
      rw [hMod,hDiv] at hOut
      exact Or.inr (by omega)
  have hx9 : 9≤x := by omega
  by_cases hNine : x=9
  · have hc1 : c=1 := by omega
    subst x
    subst c
    simp only [Nat.reduceAdd,Nat.reduceMod] at hCoeff
    omega
  · have hx10 : 10≤x := by omega
    have hM1 : (x+1)%10=x+1-10 := by omega
    have hM2 : (x+c)%10=x+c-10 := by omega
    rw [hM1,hM2] at hCoeff
    rcases hgCases with hOne|hTen
    · left; omega
    · right; omega

private theorem phase72_head_scalar
    (x c g q y : Nat) (hx : x≤18) (hc : c≤1) (hg : g≤18) (hq : q≤1)
    (hr : (x+c)/10=1)
    (hCoeff : g=x%10+(x+c)%10)
    (hOut : (g+1)%10+8+(g+q)/10=y)
    (hY : y=10 ∨ y=14) :
    (x=10 ∧ c=1 ∧ y=10) ∨
    (x=15 ∧ c=0 ∧ y=10) ∨
    (x=12 ∧ c=1 ∧ y=14) ∨
    (x=17 ∧ c=0 ∧ y=14) := by
  have hgCases : (g=1 ∧ y=10) ∨ (g=10 ∧ y=10) ∨
      (g=5 ∧ y=14) ∨ (g=14 ∧ y=14) := by
    by_cases hl : g≤8
    · have hMod : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
      have hDiv : (g+q)/10=0 := by omega
      rw [hMod,hDiv] at hOut
      rcases hY with hY|hY
      · exact Or.inl ⟨by omega,hY⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,hY⟩))
    · by_cases hNine : g=9
      · rw [hNine] at hOut
        change 8+(9+q)/10=y at hOut
        have hDiv : (9+q)/10≤1 := by omega
        omega
      · have hMod : (g+1)%10=g+1-10 := by omega
        have hDiv : (g+q)/10=1 := by omega
        rw [hMod,hDiv] at hOut
        rcases hY with hY|hY
        · exact Or.inr (Or.inl ⟨by omega,hY⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨by omega,hY⟩))
  have hx9 : 9≤x := by omega
  by_cases hNine : x=9
  · have hc1 : c=1 := by omega
    subst x
    subst c
    simp only [Nat.reduceAdd,Nat.reduceMod] at hCoeff
    omega
  · have hx10 : 10≤x := by omega
    have hM1 : x%10=x-10 := by omega
    have hM2 : (x+c)%10=x+c-10 := by omega
    rw [hM1,hM2] at hCoeff
    rcases hgCases with hOne|hTen|hFive|hFourteen
    · exact Or.inl ⟨by omega,by omega,hOne.2⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,hTen.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,hFive.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,hFourteen.2⟩))

private theorem phase70_head_scalar
    (x c g q y : Nat) (hx : x≤17) (hc : c≤1) (hg : g≤18) (hq : q≤1)
    (hr : (x+c)/10=1)
    (hCoeff : g=(x+1)%10+(x+c)%10)
    (hOut : (g+1)%10+5+(g+q)/10=y)
    (hY : y=10 ∨ y=12 ∨ y=15 ∨ y=17) :
    (x=11 ∧ c=1 ∧ y=10) ∨
    (x=12 ∧ c=1 ∧ y=12) ∨
    (x=16 ∧ c=0 ∧ y=10) ∨
    (x=17 ∧ c=0 ∧ y=12) := by
  have hx9 : 9≤x := by omega
  by_cases hNine : x=9
  · have hc1 : c=1 := by omega
    subst x
    subst c
    simp only [Nat.reduceAdd,Nat.reduceMod] at hCoeff
    have hG : g=0 := by omega
    rw [hG] at hOut
    have hDiv : (0+q)/10=0 := by omega
    rw [hDiv] at hOut
    simp only [Nat.reduceAdd,Nat.reduceMod] at hOut
    omega
  · have hx10 : 10≤x := by omega
    have hM1 : (x+1)%10=x+1-10 := by omega
    have hM2 : (x+c)%10=x+c-10 := by omega
    rw [hM1,hM2] at hCoeff
    have hg16 : g≤16 := by omega
    have hgCases : (g=4 ∧ y=10) ∨ (g=6 ∧ y=12) ∨
        (g=13 ∧ y=10) ∨ (g=15 ∧ y=12) := by
      by_cases hl : g≤8
      · have hMod : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
        have hDiv : (g+q)/10=0 := by omega
        rw [hMod,hDiv] at hOut
        rcases hY with hTen|hTwelve|hFifteen|hSeventeen
        · exact Or.inl ⟨by omega,hTen⟩
        · exact Or.inr (Or.inl ⟨by omega,hTwelve⟩)
        · omega
        · omega
      · by_cases hNine : g=9
        · rw [hNine] at hOut
          change 5+(9+q)/10=y at hOut
          have hDiv : (9+q)/10≤1 := by omega
          omega
        · have hMod : (g+1)%10=g+1-10 := by omega
          have hDiv : (g+q)/10=1 := by omega
          rw [hMod,hDiv] at hOut
          rcases hY with hTen|hTwelve|hFifteen|hSeventeen
          · exact Or.inr (Or.inr (Or.inl ⟨by omega,hTen⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega,hTwelve⟩))
          · omega
          · omega
    rcases hgCases with hFour|hSix|hThirteen|hFifteen
    · exact Or.inl ⟨by omega,by omega,hFour.2⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,hSix.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,hThirteen.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,hFifteen.2⟩))

private theorem phase68_head_scalar
    (x c g q y : Nat) (hx0 : 4≤x) (hx1 : x≤9)
    (hc : c≤1) (hg : g≤18) (hq : q≤1)
    (hr : (x+c)/10=0)
    (hCoeff : g=(x+1)%10+(x+c)%10)
    (hOut : g%10+7+(g+q)/10=y)
    (hY : y=11 ∨ y=12 ∨ y=16 ∨ y=17) :
    (x=4 ∧ c=0) ∨ x=6 ∨ (x=8 ∧ c=1) ∨ (x=9 ∧ c=0) := by
  have hxc : x+c<10 := by omega
  by_cases hNine : x=9
  · exact Or.inr (Or.inr (Or.inr ⟨hNine,by omega⟩))
  · have hx8 : x≤8 := by omega
    rw [Nat.mod_eq_of_lt (show x+1<10 by omega),
      Nat.mod_eq_of_lt hxc] at hCoeff
    by_cases hl : g<10
    · have hg9 : g=9 := by omega
      exact Or.inl ⟨by omega,by omega⟩
    · have hMod : g%10=g-10 := by omega
      have hDiv : (g+q)/10=1 := by omega
      rw [hMod,hDiv] at hOut
      rcases hY with hEleven|hTwelve|hSixteen|hSeventeen
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
      · omega


private theorem phase73_two_head_rows
    (Q : Nat → List Nat) (h : SixtyNineSeventySixData Q) :
    ((Q 73).headD 0=10 ∧ exitCarry (Q 73).tail.reverse 0=0) ∨
    ((Q 73).headD 0=14 ∧ exitCarry (Q 73).tail.reverse 0=1) := by
  obtain ⟨x,A,hWord⟩ := List.exists_cons_of_ne_nil h.nonempty73
  have hx : x≤18 := h.bounded73 x (by rw [hWord]; exact List.mem_cons_self)
  have hA : bounded A := fun y hy => h.bounded73 y
    (by rw [hWord]; exact List.mem_cons_of_mem x hy)
  let c := exitCarry A.reverse 0
  have hc : c≤1 := exit_bound A.reverse 0 (by decide)
    (fun y hy => hA y (List.mem_reverse.mp hy))
  have hr : (x+c)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,c] using h.reverse73
  let g := (x+1)%10+(x+c)%10
  let I := aligned A ((x+1)/10) 0
  have hImage : Q 74=g::I := by
    simpa only [hWord,aligned_cons,g,I,c] using h.full73
  have hg : g≤18 := h.bounded74 g
    (by rw [hImage]; exact List.mem_cons_self)
  have hI : bounded I := fun y hy => h.bounded74 y
    (by rw [hImage]; exact List.mem_cons_of_mem g hy)
  let q := exitCarry I.reverse 0
  have hq : q≤1 := exit_bound I.reverse 0 (by decide)
    (fun y hy => hI y (List.mem_reverse.mp hy))
  have hTargetHead : (Q 75++[16]).headD 0=6 := by
    have hh := congrArg (fun W : List Nat => (W++[16]).headD 0) h.word75
    simpa only [List.cons_append,List.headD_cons] using hh
  have hOut : g%10+5+(g+q)/10=6 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.full74
    change (paddedScan (Q 74) 0 0 (5+exitCarry (Q 74).reverse 0) 8).headD 0=
      (Q 75++[16]).headD 0 at hh
    rw [hImage,padded_scan_cons,hTargetHead] at hh
    simpa only [List.headD_cons,List.reverse_cons,exit_append,exitCarry,
      q,Nat.add_zero,Nat.add_assoc] using hh
  have hRows := phase74_head_scalar x c g q hx hc hg hq hr rfl hOut
  simpa only [hWord,List.headD_cons,List.tail_cons,c] using hRows

private theorem phase71_four_head_rows
    (Q : Nat → List Nat) (h : SixtyNineSeventySixData Q)
    (h73 : (Q 73).headD 0=10 ∨ (Q 73).headD 0=14) :
    ((Q 71).headD 0=10 ∧ exitCarry (Q 71).tail.reverse 1=1 ∧
      (Q 73).headD 0=10) ∨
    ((Q 71).headD 0=15 ∧ exitCarry (Q 71).tail.reverse 1=0 ∧
      (Q 73).headD 0=10) ∨
    ((Q 71).headD 0=12 ∧ exitCarry (Q 71).tail.reverse 1=1 ∧
      (Q 73).headD 0=14) ∨
    ((Q 71).headD 0=17 ∧ exitCarry (Q 71).tail.reverse 1=0 ∧
      (Q 73).headD 0=14) := by
  obtain ⟨x,A,hWord⟩ := List.exists_cons_of_ne_nil h.nonempty71
  have hx : x≤18 := h.bounded71 x (by rw [hWord]; exact List.mem_cons_self)
  have hA : bounded A := fun y hy => h.bounded71 y
    (by rw [hWord]; exact List.mem_cons_of_mem x hy)
  let c := exitCarry A.reverse 1
  have hc : c≤1 := exit_bound A.reverse 1 (by decide)
    (fun y hy => hA y (List.mem_reverse.mp hy))
  have hr : (x+c)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,c] using h.reverse71
  let g := x%10+(x+c)%10
  let I := aligned A (x/10) 1
  have hImage : Q 72=g::I := by
    simpa only [hWord,aligned_cons,Nat.add_zero,g,I,c] using h.full71
  have hg : g≤18 := h.bounded72 g
    (by rw [hImage]; exact List.mem_cons_self)
  have hI : bounded I := fun y hy => h.bounded72 y
    (by rw [hImage]; exact List.mem_cons_of_mem g hy)
  let q := exitCarry I.reverse 0
  have hq : q≤1 := exit_bound I.reverse 0 (by decide)
    (fun y hy => hI y (List.mem_reverse.mp hy))
  obtain ⟨y,B,hTarget⟩ := List.exists_cons_of_ne_nil h.nonempty73
  have hY : y=10 ∨ y=14 := by simpa only [hTarget,List.headD_cons] using h73
  have hOut : (g+1)%10+8+(g+q)/10=y := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.full72
    rw [hImage,padded_scan_cons] at hh
    simpa only [hTarget,List.cons_append,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,q,Nat.add_assoc] using hh
  have hRows := phase72_head_scalar x c g q y hx hc hg hq hr rfl hOut hY
  simpa only [hWord,hTarget,List.headD_cons,List.tail_cons,c] using hRows


structure SixtyNineStateSevenData (Q : Nat → List Nat) : Prop where
  following : SixtyNineSeventySixData Q
  state69 : Terminal16State (Q 69++[16]) 7
  rows73 :
    ((Q 73).headD 0=10 ∧ exitCarry (Q 73).tail.reverse 0=0) ∨
    ((Q 73).headD 0=14 ∧ exitCarry (Q 73).tail.reverse 0=1)
  rows71 :
    ((Q 71).headD 0=10 ∧ exitCarry (Q 71).tail.reverse 1=1 ∧
      (Q 73).headD 0=10) ∨
    ((Q 71).headD 0=15 ∧ exitCarry (Q 71).tail.reverse 1=0 ∧
      (Q 73).headD 0=10) ∨
    ((Q 71).headD 0=12 ∧ exitCarry (Q 71).tail.reverse 1=1 ∧
      (Q 73).headD 0=14) ∨
    ((Q 71).headD 0=17 ∧ exitCarry (Q 71).tail.reverse 1=0 ∧
      (Q 73).headD 0=14)
  rows69 :
    ((Q 69).headD 0=11 ∧ exitCarry (Q 69).tail.reverse 1=1 ∧
      (Q 71).headD 0=10) ∨
    ((Q 69).headD 0=12 ∧ exitCarry (Q 69).tail.reverse 1=1 ∧
      (Q 71).headD 0=12) ∨
    ((Q 69).headD 0=16 ∧ exitCarry (Q 69).tail.reverse 1=0 ∧
      (Q 71).headD 0=10) ∨
    ((Q 69).headD 0=17 ∧ exitCarry (Q 69).tail.reverse 1=0 ∧
      (Q 71).headD 0=12)

theorem phase69_state_seven_head_cases
    (Q : Nat → List Nat) (h : SixtyNineSeventySixData Q)
    (hState : Terminal16State (Q 69++[16]) 7) :
    SixtyNineStateSevenData Q := by
  have h73 := phase73_two_head_rows Q h
  have h73Head : (Q 73).headD 0=10 ∨ (Q 73).headD 0=14 := by
    rcases h73 with ha|hb
    · exact Or.inl ha.1
    · exact Or.inr hb.1
  have h71 := phase71_four_head_rows Q h h73Head
  have h71Head : (Q 71).headD 0=10 ∨ (Q 71).headD 0=12 ∨
      (Q 71).headD 0=15 ∨ (Q 71).headD 0=17 := by
    rcases h71 with ha|hb|hc|hd
    · exact Or.inl ha.1
    · exact Or.inr (Or.inr (Or.inl hb.1))
    · exact Or.inr (Or.inl hc.1)
    · exact Or.inr (Or.inr (Or.inr hd.1))
  obtain ⟨x,A,hWord⟩ := List.exists_cons_of_ne_nil h.nonempty69
  have hx : x≤17 := by
    have hh := (terminal16_head_bounds (Q 69++[16]) 7 hState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hA : bounded A := fun y hy => h.bounded69 y
    (by rw [hWord]; exact List.mem_cons_of_mem x hy)
  let c := exitCarry A.reverse 1
  have hc : c≤1 := exit_bound A.reverse 1 (by decide)
    (fun y hy => hA y (List.mem_reverse.mp hy))
  have hr : (x+c)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,c] using h.reverse69
  let g := (x+1)%10+(x+c)%10
  let I := aligned A ((x+1)/10) 1
  have hImage : Q 70=g::I := by
    simpa only [hWord,aligned_cons,g,I,c] using h.full69
  have hg : g≤18 := h.bounded70 g
    (by rw [hImage]; exact List.mem_cons_self)
  have hI : bounded I := fun y hy => h.bounded70 y
    (by rw [hImage]; exact List.mem_cons_of_mem g hy)
  let q := exitCarry I.reverse 1
  have hq : q≤1 := exit_bound I.reverse 1 (by decide)
    (fun y hy => hI y (List.mem_reverse.mp hy))
  obtain ⟨y,B,hTarget⟩ := List.exists_cons_of_ne_nil h.nonempty71
  have hY : y=10 ∨ y=12 ∨ y=15 ∨ y=17 := by
    simpa only [hTarget,List.headD_cons] using h71Head
  have hOut : (g+1)%10+5+(g+q)/10=y := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.full70
    rw [hImage,padded_scan_cons] at hh
    simpa only [hTarget,List.cons_append,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,q,Nat.add_assoc] using hh
  have hRows := phase70_head_scalar x c g q y hx hc hg hq hr rfl hOut hY
  refine ⟨h,hState,h73,h71,?_⟩
  simpa only [hWord,hTarget,List.headD_cons,List.tail_cons,c] using hRows


structure SixtySevenFutureTailData
    (Q : Nat → List Nat) (A B : List Nat) : Prop where
  earlier : SixtyFiveTwelveSixtyNineData Q A B
  following : SixtyNineStateSevenData Q
  tail67_rows :
    B.headD 0=6 ∨
    (B.headD 0=8 ∧ exitCarry B.tail.reverse 0=1) ∨
    (B.headD 0=9 ∧ exitCarry B.tail.reverse 0=0)

theorem phase65_phase75_tail_restriction
    (Q : Nat → List Nat) (A B : List Nat)
    (h : SixtyFiveTwelveSixtyNineData Q A B) :
    SixtySevenFutureTailData Q A B := by
  have hFuture := phase69_phase75_returning_trace Q h.returning
  have hHeads := phase69_state_seven_head_cases Q hFuture h.state69
  have h69 : (Q 69).headD 0=11 ∨ (Q 69).headD 0=12 ∨
      (Q 69).headD 0=16 ∨ (Q 69).headD 0=17 := by
    rcases hHeads.rows69 with h11|h12|h16|h17
    · exact Or.inl h11.1
    · exact Or.inr (Or.inl h12.1)
    · exact Or.inr (Or.inr (Or.inl h16.1))
    · exact Or.inr (Or.inr (Or.inr h17.1))
  obtain ⟨x,C,hWord⟩ := List.exists_cons_of_ne_nil h.nonempty67_tail
  have hC : bounded C := fun y hy => h.bounded67_tail y
    (by rw [hWord]; exact List.mem_cons_of_mem x hy)
  let c := exitCarry C.reverse 0
  have hc : c≤1 := exit_bound C.reverse 0 (by decide)
    (fun y hy => hC y (List.mem_reverse.mp hy))
  have hr : (x+c)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,c]
      using h.reverse67_tail
  have hx0 : 4≤x := by
    have hh := (terminal16_head_bounds (B++[4,10]) 5 h.state67_tail).1
    simp only [hWord,List.cons_append,List.headD_cons] at hh
    omega
  have hx1 : x≤9 := by omega
  let g := (x+1)%10+(x+c)%10
  let I := aligned C ((x+1)/10) 0
  have hImage : aligned B 1 0=g::I := by
    simp only [hWord,aligned_cons,g,I,c]
  have hg : g≤18 := h.bounded67_image g
    (by rw [hImage]; exact List.mem_cons_self)
  have hI : bounded I := fun y hy => h.bounded67_image y
    (by rw [hImage]; exact List.mem_cons_of_mem g hy)
  let q := exitCarry I.reverse 0
  have hq : q≤1 := exit_bound I.reverse 0 (by decide)
    (fun y hy => hI y (List.mem_reverse.mp hy))
  have hOut : g%10+7+(g+q)/10=(Q 69).headD 0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.residual68
    rw [hImage,padded_scan_cons] at hh
    simpa only [List.headD_cons,List.reverse_cons,exit_append,exitCarry,
      q,Nat.add_zero,Nat.add_assoc] using hh
  have hRows := phase68_head_scalar x c g q ((Q 69).headD 0)
    hx0 hx1 hc hg hq hr rfl hOut h69
  refine ⟨h,hHeads,?_⟩
  rcases hRows with hFour|hSix|hEight|hNine
  · have hState : Terminal16State (4::(C++[4,10])) 5 := by
      simpa only [hWord,hFour.1,List.cons_append] using h.state67_tail
    have hShift : exitCarry (C++[4,10]).reverse 1=
        exitCarry C.reverse 0 := by
      simp [List.reverse_append,exit_append,exitCarry]
    have hPort : exitCarry (C++[4,10]).reverse 1=0 :=
      hShift.trans hFour.2
    exact False.elim
      (terminal16_deficit_reverse_zero_impossible (C++[4,10]) 5
        (by decide) hState hPort)
  · left
    simpa only [hWord,List.headD_cons] using hSix
  · right; left
    simpa only [hWord,List.headD_cons,List.tail_cons,c] using hEight
  · right; right
    simpa only [hWord,List.headD_cons,List.tail_cons,c] using hNine

#print axioms phase69_phase75_returning_trace
#print axioms phase69_state_seven_head_cases
#print axioms phase65_phase75_tail_restriction

end PhaseSixtyNineSeventyFiveCollar
end UniformCapLeftTailDynamics
