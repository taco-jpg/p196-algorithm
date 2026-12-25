import P196.UniformCapLeftTailDynamics.RootEightPhaseEightNineComplete

/-! The original synthetic phase7/8 collars force a complete moving cut.
This adapts the physical boundary, retaining the exact cropped output17. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseEightSixteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseSevenEightComplete

private theorem phase7_complete
    (L Z : List Nat)
    (h : Accept (leftFrame (tableFrame 7) 0 4 8)
      (L++[4,4]) (Z++[8,8])) :
    ∃ A, L=8::A ∧ bounded A ∧ exitCarry A.reverse 0=1 ∧
      Z=N152CarrySeparation.NeutralRunInverse.aligned A 0 0++[8+exitCarry A 0] := by
  have hL : bounded L := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry L 0≤1 := exit_bound L 0 (by decide) hL
  have hr : exitCarry L.reverse 0≤1 :=
    exit_bound L.reverse 0 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
  have hq : (4+exitCarry L 0)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+exitCarry L 0)%10=4+exitCarry L 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : (tableFrame 7).lowIn=0 := rfl
  have hh0 : (tableFrame 7).highLeft0=[] := rfl
  have hh1 : (tableFrame 7).highLeft1=[] := rfl
  have hend : (tableFrame 7).highRight0.length=1 := rfl
  have htl : (tableFrame 7).targetLeft=[17] := rfl
  have htr : (tableFrame 7).targetRight.length=0 := rfl
  have hp0 : (tableFrame 7).prefix0=true := rfl
  have hp1 : (tableFrame 7).prefix1=false := rfl
  have hex : exitCarry (L++[4,4]).reverse 0=exitCarry L.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hguard : exitCarry L.reverse 0=0 := by
    have hg : (if exitCarry L.reverse 0=0 then true else false)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    by_cases hz : exitCarry L.reverse 0=0
    · exact hz
    · simp [hz] at hg
  have hwnd : window (L++[4,4]) 0 0 [4] [] [4]=
      (17::Z)++[8,8] := by
    simpa only [frameWindow,leftFrame,hlo,hh0,hh1,hend,htl,htr,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (L++[4,4]) 0 0 [4] [] [4]=
      N152CarrySeparation.NeutralRunInverse.aligned L 0 0++
        [8+exitCarry L 0,8,8] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,
      hq,hm,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    constructor <;> omega
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned L 0 0++
        [8+exitCarry L 0])++[8,8]=(17::Z)++[8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have htrim := List.append_cancel_right he
  cases L with
  | nil =>
    have ht := congrArg (fun U : List Nat => U.headD 0) htrim
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] at ht
  | cons a A =>
    have ha : a≤18 := hL a List.mem_cons_self
    have hA : bounded A := by
      intro x hx
      exact hL x (List.mem_cons_of_mem a hx)
    let c := exitCarry A.reverse 0
    have hc : c≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hcarry : (a+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hguard
    have hcell : (a+0)%10+(a+c)%10=17 := by
      have ht := congrArg (fun U : List Nat => U.headD 0) htrim
      simpa only [aligned_cons,List.cons_append,List.headD_cons,c] using ht
    obtain ⟨ha8,hc1⟩ := nonnine_cell_unique a 8 0 c 1
      ha (by decide) (by decide) hc (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hcarry)
      (by simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hcell)
      (by simpa only [hcell] using (by decide : (17:Nat)≠9))
    subst a
    have hAr : exitCarry A.reverse 0=1 := hc1
    have hrow : Z=N152CarrySeparation.NeutralRunInverse.aligned A 0 0++
        [8+exitCarry A 0] := by
      have ht := congrArg List.tail htrim
      simpa only [aligned_cons,hAr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv,List.cons_append,List.tail_cons,exitCarry] using ht.symm
    exact ⟨A,rfl,hA,hAr,hrow⟩

private theorem phase8_last_eight_plus
    (M : List Nat) (e : Nat) (he : e≤1) :
    (phase8Prefix (M++[8+e]) 8).getLastD 0=
      16+e+exitCarry (M++[8+e]) 1 := by
  have hq : (8+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (8+e)%10=8+e := Nat.mod_eq_of_lt (by omega)
  have hlo : digits (M++[8+e]) 1=
      digits M 1++[(8+e+exitCarry M 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (M++[8+e]).reverse 0).reverse=
      (digits M.reverse 0).reverse++[8+e] := by
    simp [List.reverse_append,digits,hq,hm]
  have hex : exitCarry (M++[8+e]).reverse 0=exitCarry M.reverse 0 := by
    simp [List.reverse_append,exitCarry,hq]
  let C := List.zipWith (fun a b : Nat => a+b)
    (digits M 1++[(8+e+exitCarry M 1)%10])
    ((7+exitCarry M.reverse 0)::(digits M.reverse 0).reverse)
  have hlen : (digits M 1++[(8+e+exitCarry M 1)%10]).length=
      ((7+exitCarry M.reverse 0)::(digits M.reverse 0).reverse).length := by
    simp [digits_length]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8+exitCarry (M++[8+e]) 1]) (l₂' := [8+e]) hlen
  have hraw : phase8Prefix (M++[8+e]) 8=
      C++[(8+exitCarry (M++[8+e]) 1)+(8+e)] := by
    unfold phase8Prefix
    rw [hlo,hhi,hex]
    simpa only [C,List.append_assoc,List.cons_append,List.nil_append,
      List.zipWith_cons_cons,List.zipWith_nil_left] using hz
  rw [hraw]
  simp only [List.getLastD_concat]
  omega

end PhaseSevenEightComplete

/-- The complete synthetic cut belongs to the original returning family.
The full phase8 terminal16 forces the actual phase7 residual outlet0. -/
theorem returning_phase7_eight_complete_cut
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ A, Q 7=8::A ∧ bounded A ∧ A≠[] ∧
      exitCarry A.reverse 0=1 ∧ exitCarry A 0=0 ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned A 0 0++[8] ∧
      exitCarry (Q 8) 1=0 := by
  have h7 := h 7 (by decide)
  change Accept (leftFrame (tableFrame 7) 0 4 8)
    (Q 7++[4,4]) (Q 8++[8,8]) at h7
  obtain ⟨A,h7word,hA,hAr,h8word⟩ :=
    PhaseSevenEightComplete.phase7_complete (Q 7) (Q 8) h7
  have hf : exitCarry A 0≤1 := exit_bound A 0 (by decide) hA
  have hmap := (returning_phase8_nine_complete_prefix Q h).2.2.1
  have hlast : (phase8Prefix (Q 8) 8).getLastD 0=
      16+exitCarry A 0+exitCarry (Q 8) 1 := by
    simpa only [h8word] using PhaseSevenEightComplete.phase8_last_eight_plus
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) (exitCarry A 0) hf
  have he := congrArg (fun U : List Nat => U.getLastD 0) hmap
  dsimp only at he
  rw [hlast] at he
  simp only [List.getLastD_concat] at he
  have hAf : exitCarry A 0=0 := by omega
  have h8f : exitCarry (Q 8) 1=0 := by omega
  have hAne : A≠[] := by
    intro hnil
    simp [hnil,exitCarry] at hAr
  refine ⟨A,h7word,hA,hAne,hAr,hAf,?_,h8f⟩
  simpa only [hAf,Nat.add_zero] using h8word

#print axioms returning_phase7_eight_complete_cut
end UniformCapLeftTailDynamics
