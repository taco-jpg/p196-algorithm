import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyOneFortyFiveComplete

/-! Complete actual uniform left-cap maps from phase46 through phase50.
The same phase45 witness keeps its variable terminal13/14. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortySixFiftyComplete

def phase46Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
    ((6+exitCarry D.reverse 1)::(digits D.reverse 1).reverse)

def phase48Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
    ((1+exitCarry D.reverse 0)::(digits D.reverse 0).reverse)

def phase50Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 0++[8+exitCarry D 0])
    ((1+exitCarry D.reverse 0)::(digits D.reverse 0).reverse)

theorem phase46_fourteen_prefix (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 46) 1 5 10)
      (D++[14,14]) (Z++[10,10])) :
    phase46Prefix D=Z++[10] := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 1≤1 :=
    exit_bound D.reverse 1 (by decide) (by simpa [bounded] using hD)
  have hcq : (14+exitCarry D 1)/10=1 := by omega
  have hcm : (14+exitCarry D 1)%10=4+exitCarry D 1 := by omega
  have hlo : digits (D++[14,14]) 1=
      digits D 1++[4+exitCarry D 1,5] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (D++[14,14]).reverse 1).reverse=
      (digits D.reverse 1).reverse++[5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[14,14]).reverse 1=exitCarry D.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 46).lowIn=1 := rfl
  have hH0 : (tableFrame 46).highLeft0=[6] := rfl
  have hH1 : (tableFrame 46).highLeft1=[7] := rfl
  have hR : (tableFrame 46).highRight0=[] := rfl
  have hTL : (tableFrame 46).targetLeft=[] := rfl
  have hTR : (tableFrame 46).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[14,14]).reverse 1=0 then
        (tableFrame 46).highLeft0 else (tableFrame 46).highLeft1)=
      [6+exitCarry D.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 1=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 1=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[14,14]) 1 1 [5]
      [6+exitCarry D.reverse 1] []=Z++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[4+exitCarry D 1]).length=
      ((6+exitCarry D.reverse 1)::(digits D.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,5]) (l₂' := [5,5]) hlen
  have hraw : window (D++[14,14]) 1 1 [5]
      [6+exitCarry D.reverse 1] []=phase46Prefix D++[10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase46Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase46Prefix D++[10,10]=(Z++[10])++[10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

/-- Literal equality of the modified frames reuses the accepted phase41 map. -/
theorem phase47_ten_aligned (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 47) 1 1 2)
      (A++[10,10]) (Z++[2,2])) :
    exitCarry A 1=1 ∧ exitCarry A.reverse 1=1 ∧
      Z=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 := by
  have hf : leftFrame (tableFrame 47) 1 1 2=
      leftFrame (tableFrame 41) 1 1 2 := rfl
  exact phase41_ten_aligned A Z (by simpa only [hf] using h)

theorem phase48_two_prefix (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 48) 0 2 4)
      (D++[2,2]) (Z++[4,4])) :
    phase48Prefix D=Z++[4] := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 0≤1 :=
    exit_bound D.reverse 0 (by decide) (by simpa [bounded] using hD)
  have hcq : (2+exitCarry D 1)/10=0 := by omega
  have hcm : (2+exitCarry D 1)%10=2+exitCarry D 1 := by omega
  have hlo : digits (D++[2,2]) 1=digits D 1++[2+exitCarry D 1,2] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (D++[2,2]).reverse 0).reverse=
      (digits D.reverse 0).reverse++[2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[2,2]).reverse 0=exitCarry D.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 48).lowIn=1 := rfl
  have hH0 : (tableFrame 48).highLeft0=[1] := rfl
  have hH1 : (tableFrame 48).highLeft1=[2] := rfl
  have hR : (tableFrame 48).highRight0=[] := rfl
  have hTL : (tableFrame 48).targetLeft=[] := rfl
  have hTR : (tableFrame 48).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[2,2]).reverse 0=0 then
        (tableFrame 48).highLeft0 else (tableFrame 48).highLeft1)=
      [1+exitCarry D.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[2,2]) 1 0 [2]
      [1+exitCarry D.reverse 0] []=Z++[4,4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[2+exitCarry D 1]).length=
      ((1+exitCarry D.reverse 0)::(digits D.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2,2]) (l₂' := [2,2]) hlen
  have hraw : window (D++[2,2]) 1 0 [2]
      [1+exitCarry D.reverse 0] []=phase48Prefix D++[4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase48Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase48Prefix D++[4,4]=(Z++[4])++[4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

theorem phase49_four_aligned (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 49) 0 4 8)
      (A++[4,4]) (Z++[8,8])) :
    exitCarry A 1=0 ∧ exitCarry A.reverse 0=0 ∧
      Z=N152CarrySeparation.NeutralRunInverse.aligned A 1 0 := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
  have hcq : (4+exitCarry A 1)/10=0 := by omega
  have hcm : (4+exitCarry A 1)%10=4+exitCarry A 1 := by omega
  have hlo : digits (A++[4,4]) 1=digits A 1++[4+exitCarry A 1,4] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (A++[4,4]).reverse 0).reverse=
      (digits A.reverse 0).reverse++[4,4] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (A++[4,4]).reverse 0=exitCarry A.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 49).prefix0=true := rfl
  have hp1 : (tableFrame 49).prefix1=false := rfl
  have hg : (if exitCarry A.reverse 0=0 then true else false)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hr : exitCarry A.reverse 0=0 := by
    by_cases hz : exitCarry A.reverse 0=0
    · exact hz
    · simp [hz] at hg
  have hl : (tableFrame 49).lowIn=1 := rfl
  have hH0 : (tableFrame 49).highLeft0=[] := rfl
  have hH1 : (tableFrame 49).highLeft1=[] := rfl
  have hR : (tableFrame 49).highRight0.length=1 := rfl
  have hTL : (tableFrame 49).targetLeft=[] := rfl
  have hTR : (tableFrame 49).targetRight.length=1 := rfl
  have hwnd : window (A++[4,4]) 1 0 [4] [] [4]=Z++[8,8,8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 1).length=(digits A.reverse 0).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [4+exitCarry A 1,4,4]) (l₂' := [4,4,4]) hlen
  have hsum : 4+exitCarry A 1+4=8+exitCarry A 1 := by omega
  have hraw : window (A++[4,4]) 1 0 [4] [] [4]=
      N152CarrySeparation.NeutralRunInverse.aligned A 1 0++
        [8+exitCarry A 1,8,8] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil,
      List.zipWith_cons_cons,List.zipWith_nil_left,hsum,Nat.reduceAdd] using hj
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 0++[8+exitCarry A 1])++[8,8]=
      (Z++[8])++[8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hh := List.append_cancel_right he
  have hf : exitCarry A 1=0 := by
    have hlast := congrArg (fun X : List Nat => X.getLastD 0) hh
    simp only [List.getLastD_concat] at hlast
    omega
  have hw : N152CarrySeparation.NeutralRunInverse.aligned A 1 0++[8]=Z++[8] := by
    simpa only [hf,Nat.reduceAdd] using hh
  exact ⟨hf,hr,(List.append_cancel_right hw).symm⟩

theorem phase50_eight_prefix (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 50) 0 8 16)
      (D++[8,8]) (Z++[16,16])) :
    phase50Prefix D=Z++[16] := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry D 0≤1 := exit_bound D 0 (by decide) hD
  have hr : exitCarry D.reverse 0≤1 :=
    exit_bound D.reverse 0 (by decide) (by simpa [bounded] using hD)
  have hcq : (8+exitCarry D 0)/10=0 := by omega
  have hcm : (8+exitCarry D 0)%10=8+exitCarry D 0 := by omega
  have hlo : digits (D++[8,8]) 0=digits D 0++[8+exitCarry D 0,8] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (D++[8,8]).reverse 0).reverse=
      (digits D.reverse 0).reverse++[8,8] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[8,8]).reverse 0=exitCarry D.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 50).lowIn=0 := rfl
  have hH0 : (tableFrame 50).highLeft0=[1] := rfl
  have hH1 : (tableFrame 50).highLeft1=[2] := rfl
  have hR : (tableFrame 50).highRight0=[] := rfl
  have hTL : (tableFrame 50).targetLeft=[] := rfl
  have hTR : (tableFrame 50).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[8,8]).reverse 0=0 then
        (tableFrame 50).highLeft0 else (tableFrame 50).highLeft1)=
      [1+exitCarry D.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[8,8]) 0 0 [8]
      [1+exitCarry D.reverse 0] []=Z++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 0++[8+exitCarry D 0]).length=
      ((1+exitCarry D.reverse 0)::(digits D.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8,8]) (l₂' := [8,8]) hlen
  have hraw : window (D++[8,8]) 0 0 [8]
      [1+exitCarry D.reverse 0] []=phase50Prefix D++[16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase50Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase50Prefix D++[16,16]=(Z++[16])++[16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

abbrev ActualFortySixFiftyEdges (Q : Nat → List Nat) : Prop :=
  Accept (leftFrame (tableFrame 46) 1 5 10)
    (Q 46++[14,14]) (Q 47++[10,10]) ∧
  Accept (leftFrame (tableFrame 47) 1 1 2)
    (Q 47++[10,10]) (Q 48++[2,2]) ∧
  Accept (leftFrame (tableFrame 48) 0 2 4)
    (Q 48++[2,2]) (Q 49++[4,4]) ∧
  Accept (leftFrame (tableFrame 49) 0 4 8)
    (Q 49++[4,4]) (Q 50++[8,8]) ∧
  Accept (leftFrame (tableFrame 50) 0 8 16)
    (Q 50++[8,8]) (Q 51++[16,16])

abbrev FortySixFiftyTrace (Q : Nat → List Nat) : Prop :=
  ActualFortySixFiftyEdges Q ∧
  ∃ U : List Nat,
    Q 45=8::U ∧ bounded U ∧ U≠[] ∧
    exitCarry U.reverse 1=0 ∧ exitCarry (Q 45).reverse 1=0 ∧
    Q 46=N152CarrySeparation.NeutralRunInverse.aligned U 0 1++[13+exitCarry U 0] ∧
    bounded (Q 46) ∧ bounded (Q 47) ∧ bounded (Q 48) ∧
    bounded (Q 49) ∧ bounded (Q 50) ∧
    phase46Prefix (Q 46)=Q 47++[10] ∧
    exitCarry (Q 47) 1=1 ∧ exitCarry (Q 47).reverse 1=1 ∧
    Q 48=N152CarrySeparation.NeutralRunInverse.aligned (Q 47) 1 1 ∧
    phase48Prefix (Q 48)=Q 49++[4] ∧
    exitCarry (Q 49) 1=0 ∧ exitCarry (Q 49).reverse 0=0 ∧
    Q 50=N152CarrySeparation.NeutralRunInverse.aligned (Q 49) 1 0 ∧
    phase50Prefix (Q 50)=Q 51++[16]

theorem returning_phase46_fifty_complete
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q ∧ FortyHeadTrace Q ∧
      FortyOneFortyFiveTrace Q ∧ FortySixFiftyTrace Q := by
  have hprior := returning_phase41_fortyfive_complete Q h
  have h45saved := hprior.2.2.2
  obtain ⟨hOldEdges,U,h42,h43,h44,h45,h41f,h42word,h42map,
    h43f,h43r,h44word,h44map,h45map,h45word,hU,hUne,hUr,h45r,h46word⟩ := h45saved
  have he46 := h 46 (by decide)
  change Accept (leftFrame (tableFrame 46) 1 5 10)
    (Q 46++[14,14]) (Q 47++[10,10]) at he46
  have he47 := h 47 (by decide)
  change Accept (leftFrame (tableFrame 47) 1 1 2)
    (Q 47++[10,10]) (Q 48++[2,2]) at he47
  have he48 := h 48 (by decide)
  change Accept (leftFrame (tableFrame 48) 0 2 4)
    (Q 48++[2,2]) (Q 49++[4,4]) at he48
  have he49 := h 49 (by decide)
  change Accept (leftFrame (tableFrame 49) 0 4 8)
    (Q 49++[4,4]) (Q 50++[8,8]) at he49
  have he50 := h 50 (by decide)
  change Accept (leftFrame (tableFrame 50) 0 8 16)
    (Q 50++[8,8]) (Q 51++[16,16]) at he50
  have h46 : bounded (Q 46) := by
    intro x hx
    exact he46.1 x (List.mem_append_left _ hx)
  have h47 : bounded (Q 47) := by
    intro x hx
    exact he47.1 x (List.mem_append_left _ hx)
  have h48 : bounded (Q 48) := by
    intro x hx
    exact he48.1 x (List.mem_append_left _ hx)
  have h49 : bounded (Q 49) := by
    intro x hx
    exact he49.1 x (List.mem_append_left _ hx)
  have h50 : bounded (Q 50) := by
    intro x hx
    exact he50.1 x (List.mem_append_left _ hx)
  have h46map := phase46_fourteen_prefix (Q 46) (Q 47) he46
  have h47map := phase47_ten_aligned (Q 47) (Q 48) he47
  have h48map := phase48_two_prefix (Q 48) (Q 49) he48
  have h49map := phase49_four_aligned (Q 49) (Q 50) he49
  have h50map := phase50_eight_prefix (Q 50) (Q 51) he50
  have hnew : FortySixFiftyTrace Q := by
    exact ⟨⟨he46,he47,he48,he49,he50⟩,U,
      h45word,hU,hUne,hUr,h45r,h46word,h46,h47,h48,h49,h50,
      h46map,h47map.1,h47map.2.1,h47map.2.2,h48map,
      h49map.1,h49map.2.1,h49map.2.2,h50map⟩
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2,hnew⟩

#print axioms phase46_fourteen_prefix
#print axioms phase47_ten_aligned
#print axioms phase48_two_prefix
#print axioms phase49_four_aligned
#print axioms phase50_eight_prefix
#print axioms returning_phase46_fifty_complete
end PhaseFortySixFiftyComplete
end UniformCapLeftTailDynamics
