import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseEightSixteenPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTenFourteenPhysical

/-! Complete phase8/9 collar identities on the original cap words.
The phase8 terminal16 and both true phase9 inlet1 exits are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseEightSixteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseEightNineComplete

private theorem phase8_complete
    (W Z : List Nat)
    (h : Accept (leftFrame (tableFrame 8) 0 8 16)
      (W++[8,8]) (Z++[16,16])) :
    phase8Prefix W 8=Z++[16] := by
  have hW : bounded W := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry W 1≤1 := exit_bound W 1 (by decide) hW
  have hr : exitCarry W.reverse 0≤1 :=
    exit_bound W.reverse 0 (by decide)
      (fun x hx => hW x (List.mem_reverse.mp hx))
  have hq : (8+exitCarry W 1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (8+exitCarry W 1)%10=8+exitCarry W 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : digits (W++[8,8]) 1=digits W 1++[8+exitCarry W 1,8] := by
    simp [digits_append,digits,hq,hm]
  have hhi : (digits (W++[8,8]).reverse 0).reverse=
      (digits W.reverse 0).reverse++[8,8] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (W++[8,8]).reverse 0=exitCarry W.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 8).lowIn=1 := rfl
  have hH0 : (tableFrame 8).highLeft0=[7] := rfl
  have hH1 : (tableFrame 8).highLeft1=[8] := rfl
  have hR : (tableFrame 8).highRight0=[] := rfl
  have hTL : (tableFrame 8).targetLeft=[] := rfl
  have hTR : (tableFrame 8).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (W++[8,8]).reverse 0=0 then
        (tableFrame 8).highLeft0 else (tableFrame 8).highLeft1)=
      [7+exitCarry W.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry W.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry W.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (W++[8,8]) 1 0 [8]
      [7+exitCarry W.reverse 0] []=Z++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits W 1++[8+exitCarry W 1]).length=
      ((7+exitCarry W.reverse 0)::(digits W.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8,8]) (l₂' := [8,8]) hlen
  have hraw : window (W++[8,8]) 1 0 [8]
      [7+exitCarry W.reverse 0] []=phase8Prefix W 8++[16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase8Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase8Prefix W 8++[16,16]=(Z++[16])++[16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

private theorem phase9_complete
    (L Z : List Nat)
    (h : Accept (leftFrame (tableFrame 9) 1 7 14)
      (L++[16,16]) (Z++[14,14])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned L 1 1 ∧
      exitCarry L 1=1 ∧ exitCarry L.reverse 1=1 := by
  have hL : bounded L := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry L 1≤1 := exit_bound L 1 (by decide) hL
  have hr : exitCarry L.reverse 1≤1 :=
    exit_bound L.reverse 1 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
  have hq : (16+exitCarry L 1)/10=1 := by omega
  have hm : (16+exitCarry L 1)%10=6+exitCarry L 1 := by omega
  have hs : (16+exitCarry L 1)%10+7=13+exitCarry L 1 := by
    rw [hm]
    omega
  have hl : (tableFrame 9).lowIn=1 := rfl
  have hH0 : (tableFrame 9).highLeft0=[] := rfl
  have hH1 : (tableFrame 9).highLeft1=[] := rfl
  have hR : (tableFrame 9).highRight0.length=1 := rfl
  have hTL : (tableFrame 9).targetLeft=[] := rfl
  have hTR : (tableFrame 9).targetRight.length=1 := rfl
  have hp0 : (tableFrame 9).prefix0=false := rfl
  have hp1 : (tableFrame 9).prefix1=true := rfl
  have hex : exitCarry (L++[16,16]).reverse 1=exitCarry L.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hwnd : window (L++[16,16]) 1 1 [7] [] [7]=Z++[14,14,14] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (L++[16,16]) 1 1 [7] [] [7]=
      N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
        [13+exitCarry L 1,14,14] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,
      hq,hs,List.append_assoc]
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
        [13+exitCarry L 1])++[14,14]=(Z++[14])++[14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have htrim := List.append_cancel_right he
  have hf : exitCarry L 1=1 := by
    have ht := congrArg (fun A : List Nat => A.getLastD 0) htrim
    simp only [List.getLastD_concat] at ht
    omega
  have hrow : Z=N152CarrySeparation.NeutralRunInverse.aligned L 1 1 := by
    have hcanc :
        N152CarrySeparation.NeutralRunInverse.aligned L 1 1++[14]=Z++[14] := by
      simpa only [hf,Nat.reduceAdd] using htrim
    exact (List.append_cancel_right hcanc).symm
  have hrev : exitCarry L.reverse 1=1 := by
    have hg : (if exitCarry L.reverse 1=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    have hn : exitCarry L.reverse 1≠0 := by
      intro hz
      simp [hz] at hg
    omega
  exact ⟨hrow,hf,hrev⟩

end PhaseEightNineComplete

/-- Complete rows8/9 belong to the original Q, without a chosen tail
suffix or an independently asserted reverse carry. -/
theorem returning_phase8_nine_complete_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    bounded (Q 8) ∧ bounded (Q 9) ∧
      phase8Prefix (Q 8) 8=Q 9++[16] ∧
      Q 10=N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1 ∧
      exitCarry (Q 9) 1=1 ∧ exitCarry (Q 9).reverse 1=1 := by
  have h8 := h 8 (by decide)
  change Accept (leftFrame (tableFrame 8) 0 8 16)
    (Q 8++[8,8]) (Q 9++[16,16]) at h8
  have h9 := h 9 (by decide)
  change Accept (leftFrame (tableFrame 9) 1 7 14)
    (Q 9++[16,16]) (Q 10++[14,14]) at h9
  have hQ8 : bounded (Q 8) := by
    intro x hx
    exact h8.1 x (List.mem_append_left _ hx)
  have hQ9 : bounded (Q 9) := by
    intro x hx
    exact h9.1 x (List.mem_append_left _ hx)
  have hnext := PhaseEightNineComplete.phase9_complete (Q 9) (Q 10) h9
  exact ⟨hQ8,hQ9,PhaseEightNineComplete.phase8_complete (Q 8) (Q 9) h8,
    hnext.1,hnext.2.1,hnext.2.2⟩

#print axioms returning_phase8_nine_complete_prefix
end UniformCapLeftTailDynamics
