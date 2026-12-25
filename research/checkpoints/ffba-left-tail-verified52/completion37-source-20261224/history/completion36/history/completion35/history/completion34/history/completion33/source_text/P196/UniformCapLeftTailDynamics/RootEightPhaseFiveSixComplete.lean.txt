import P196.UniformCapLeftTailDynamics.RootEightPhaseSixSevenComplete

/-! The original synthetic phase5 collar fixes both exits of Q5 and its
entire aligned image Q6. The actual phase6 heads then give the original
phase5 heads and the same residual word, without a new return witness. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFiveSixComplete

/-- The retained terminal2 forces the actual forward inlet1 exit to be1.
The original frame independently forces the reverse inlet1 exit to be0. -/
theorem phase5_complete_alignment
    (L Z : List Nat)
    (h : Accept (leftFrame (tableFrame 5) 1 1 2)
      (L++[10,10]) (Z++[2,2])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned L 1 1 ∧
      exitCarry L 1=1 ∧ exitCarry L.reverse 1=0 := by
  have hL : bounded L := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry L 1≤1 := exit_bound L 1 (by decide) hL
  have hq : (10+exitCarry L 1)/10=1 := by omega
  have hm : (10+exitCarry L 1)%10=exitCarry L 1 := by omega
  have hl : (tableFrame 5).lowIn=1 := rfl
  have hH0 : (tableFrame 5).highLeft0=[] := rfl
  have hH1 : (tableFrame 5).highLeft1=[] := rfl
  have hR : (tableFrame 5).highRight0.length=1 := rfl
  have hTL : (tableFrame 5).targetLeft=[] := rfl
  have hTR : (tableFrame 5).targetRight.length=1 := rfl
  have hp0 : (tableFrame 5).prefix0=true := rfl
  have hp1 : (tableFrame 5).prefix1=false := rfl
  have hex : exitCarry (L++[10,10]).reverse 1=exitCarry L.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hwnd : window (L++[10,10]) 1 1 [1] [] [1]=Z++[2,2,2] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (L++[10,10]) 1 1 [1] [] [1]=
      N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
        [exitCarry L 1+1,2,2] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hq,hm]
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
        [exitCarry L 1+1])++[2,2]=(Z++[2])++[2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have htrim := List.append_cancel_right he
  have hlast := congrArg (fun W : List Nat => W.getLastD 0) htrim
  simp only [List.getLastD_concat] at hlast
  have hf1 : exitCarry L 1=1 := by omega
  have halign : Z=N152CarrySeparation.NeutralRunInverse.aligned L 1 1 := by
    rw [hf1] at htrim
    exact (List.append_cancel_right htrim).symm
  have hr0 : exitCarry L.reverse 1=0 := by
    have hg : (if exitCarry L.reverse 1=0 then true else false)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    by_cases hz : exitCarry L.reverse 1=0
    · exact hz
    · simp [hz] at hg
  exact ⟨halign,hf1,hr0⟩

/-- The phase6 head and the reverse exit of the same phase5 source select
3 with reverse-tail0 or7 with reverse-tail1. The full tail image is retained. -/
theorem phase5_seven_sixteen_predecessor
    (L A : List Nat) (a : Nat) (hL : bounded L)
    (hf : exitCarry L 1=1) (hr : exitCarry L.reverse 1=0)
    (ha : a=7 ∨ a=16)
    (hmap : N152CarrySeparation.NeutralRunInverse.aligned L 1 1=a::A) :
    ∃ b B, bounded B ∧ B≠[] ∧ L=b::B ∧
      ((a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0) ∨
       (a=16 ∧ b=7 ∧ exitCarry B.reverse 1=1)) ∧
      exitCarry B 0=1 ∧
      A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 := by
  cases L with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits] at hmap
  | cons b B =>
    have hb : b≤18 := hL b List.mem_cons_self
    have hB : bounded B := by
      intro x hx
      exact hL x (List.mem_cons_of_mem b hx)
    let c := exitCarry B.reverse 1
    have hc : c≤1 := exit_bound B.reverse 1 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
    have hout : (b+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hr
    have hcell : (b+1)%10+(b+c)%10=a := by
      have he := congrArg (fun W : List Nat => W.headD 0) hmap
      simpa only [aligned_cons,List.headD_cons,c] using he
    have hfront :
        (a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0) ∨
        (a=16 ∧ b=7 ∧ exitCarry B.reverse 1=1) := by
      rcases ha with rfl|rfl
      · obtain ⟨hb3,hc0⟩ := nonnine_cell_unique b 3 1 c 0
          hb (by decide) (by decide) hc (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
          (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
          (by omega)
        exact Or.inl ⟨rfl,hb3,hc0⟩
      · obtain ⟨hb7,hc1⟩ := nonnine_cell_unique b 7 1 c 1
          hb (by decide) (by decide) hc (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
          (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
          (by omega)
        exact Or.inr ⟨rfl,hb7,hc1⟩
    have hbin : (b+1)/10=0 := by
      rcases hfront with h|h <;> omega
    have hBf : exitCarry B 0=1 := by
      simpa only [exitCarry,hbin] using hf
    have hBne : B≠[] := by
      intro hnil
      simp [hnil,exitCarry] at hBf
    have hrest : A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 := by
      have he := congrArg List.tail hmap
      simpa only [aligned_cons,hbin,List.tail_cons] using he.symm
    exact ⟨b,B,hB,hBne,rfl,hfront,hBf,hrest⟩

end PhaseFiveSixComplete

/-- Every phase5/6/7/8 word and both earlier inlet1 exits belong to the
original returning Q. The residual A from phase6 is the same image of B. -/
theorem returning_phase5_six_seven_complete_cut
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ U a A b B, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
      exitCarry (Q 8) 1=0 ∧
      bounded A ∧ A≠[] ∧ Q 6=a::A ∧ (a=7 ∨ a=16) ∧
      PhaseSixSevenComplete.phase6Prefix (Q 6)=Q 7++[4] ∧
      PhaseSixSevenComplete.phase6Residual A a=U++[4] ∧
      exitCarry (Q 6) 0=exitCarry A (a/10) ∧
      exitCarry (Q 6).reverse 0=(a+exitCarry A.reverse 0)/10 ∧
      Q 6=N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1 ∧
      exitCarry (Q 5) 1=1 ∧ exitCarry (Q 5).reverse 1=0 ∧
      bounded B ∧ B≠[] ∧ Q 5=b::B ∧
      ((a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0) ∨
       (a=16 ∧ b=7 ∧ exitCarry B.reverse 1=1)) ∧
      exitCarry B 0=1 ∧
      A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 := by
  obtain ⟨U,a,A,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,
      h6word,hfront,hmap6,hfull6,h6f,h6r⟩ := returning_phase6_seven_complete_cut Q h
  have h5 := h 5 (by decide)
  change Accept (leftFrame (tableFrame 5) 1 1 2)
    (Q 5++[10,10]) (Q 6++[2,2]) at h5
  have hQ5 : bounded (Q 5) := by
    intro x hx
    exact h5.1 x (List.mem_append_left _ hx)
  obtain ⟨hmap5,h5f,h5r⟩ :=
    PhaseFiveSixComplete.phase5_complete_alignment (Q 5) (Q 6) h5
  have himage : N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1=a::A :=
    hmap5.symm.trans h6word
  obtain ⟨b,B,hB,hBne,h5word,hfront5,hBf,hrest⟩ :=
    PhaseFiveSixComplete.phase5_seven_sixteen_predecessor
      (Q 5) A a hQ5 h5f h5r hfront himage
  exact ⟨U,a,A,b,B,hU,hUne,h7,hUr,hUf,h8,h8f,
    hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
    hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest⟩

#print axioms PhaseFiveSixComplete.phase5_complete_alignment
#print axioms PhaseFiveSixComplete.phase5_seven_sixteen_predecessor
#print axioms returning_phase5_six_seven_complete_cut
end UniformCapLeftTailDynamics
