import P196.UniformCapLeftTailDynamics.RootEightPhaseFourFiveComplete

/-! The complete physical phase3 edge fixes both inlet-one exits and
the whole aligned phase4 word. Its actual leading states pull back through
the same source tail, retaining every earlier complete-word witness. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThreeFourComplete

/-- The full terminal14 fixes the forward exit. The original phase3
prefix guard fixes the reverse exit of the same source at inlet one.
The empty source is allowed in this raw identity. -/
theorem phase3_complete_alignment
    (L Z : List Nat)
    (h : Accept (leftFrame (tableFrame 3) 1 7 14)
      (L++[16,16]) (Z++[14,14])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned L 1 1 ∧
      exitCarry L 1=1 ∧ exitCarry L.reverse 1=1 := by
  have hL : bounded L := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry L 1≤1 := exit_bound L 1 (by decide) hL
  have hr : exitCarry L.reverse 1≤1 := exit_bound L.reverse 1 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  have hq : (16+exitCarry L 1)/10=1 := by omega
  have hm : (16+exitCarry L 1)%10=6+exitCarry L 1 := by omega
  have hl : (tableFrame 3).lowIn=1 := rfl
  have hH0 : (tableFrame 3).highLeft0=[] := rfl
  have hH1 : (tableFrame 3).highLeft1=[] := rfl
  have hR : (tableFrame 3).highRight0.length=1 := rfl
  have hTL : (tableFrame 3).targetLeft=[] := rfl
  have hTR : (tableFrame 3).targetRight.length=1 := rfl
  have hp0 : (tableFrame 3).prefix0=false := rfl
  have hp1 : (tableFrame 3).prefix1=true := rfl
  have hex : exitCarry (L++[16,16]).reverse 1=exitCarry L.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hwnd : window (L++[16,16]) 1 1 [7] [] [7]=Z++[14,14,14] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (L++[16,16]) 1 1 [7] [] [7]=
      N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
        [6+exitCarry L 1+7,14,14] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hq,hm]
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
        [6+exitCarry L 1+7])++[14,14]=(Z++[14])++[14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have htrim := List.append_cancel_right he
  have hlast := congrArg (fun W : List Nat => W.getLastD 0) htrim
  simp only [List.getLastD_concat] at hlast
  have hf1 : exitCarry L 1=1 := by omega
  have halign : Z=N152CarrySeparation.NeutralRunInverse.aligned L 1 1 := by
    rw [hf1] at htrim
    exact (List.append_cancel_right htrim).symm
  have hr1 : exitCarry L.reverse 1=1 := by
    have hg : (if exitCarry L.reverse 1=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    have hn : exitCarry L.reverse 1≠0 := by
      intro hz
      simp [hz] at hg
    exact Nat.le_antisymm hr (Nat.pos_of_ne_zero hn)
  exact ⟨halign,hf1,hr1⟩

/-- The actual phase4 head and the true phase3 reverse outlet select
four correlated source-head/tail-carry states. The complete same tail
image is retained; its nonemptiness comes from the actual phase4 tail. -/
theorem phase3_two_eleven_six_fifteen_predecessor
    (L C : List Nat) (v : Nat) (hL : bounded L) (hCne : C≠[])
    (hf : exitCarry L 1=1) (hr : exitCarry L.reverse 1=1)
    (hv : v=2 ∨ v=11 ∨ v=6 ∨ v=15)
    (hmap : N152CarrySeparation.NeutralRunInverse.aligned L 1 1=v::C) :
    ∃ u D, bounded D ∧ D≠[] ∧ L=u::D ∧
      ((v=2 ∧ u=10 ∧ exitCarry D.reverse 1=1) ∨
       (v=11 ∧ u=15 ∧ exitCarry D.reverse 1=0) ∨
       (v=6 ∧ u=12 ∧ exitCarry D.reverse 1=1) ∨
       (v=15 ∧ u=17 ∧ exitCarry D.reverse 1=0)) ∧
      exitCarry D 1=1 ∧
      C=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 := by
  cases L with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits] at hmap
  | cons u D =>
    have hu : u≤18 := hL u List.mem_cons_self
    have hD : bounded D := by
      intro x hx
      exact hL x (List.mem_cons_of_mem u hx)
    let c := exitCarry D.reverse 1
    have hc : c≤1 := exit_bound D.reverse 1 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
    have hout : (u+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hr
    have hcell : (u+1)%10+(u+c)%10=v := by
      have he := congrArg (fun W : List Nat => W.headD 0) hmap
      simpa only [aligned_cons,List.headD_cons,c] using he
    have hfront :
        (v=2 ∧ u=10 ∧ exitCarry D.reverse 1=1) ∨
        (v=11 ∧ u=15 ∧ exitCarry D.reverse 1=0) ∨
        (v=6 ∧ u=12 ∧ exitCarry D.reverse 1=1) ∨
        (v=15 ∧ u=17 ∧ exitCarry D.reverse 1=0) := by
      rcases hv with rfl|rfl|rfl|rfl
      · obtain ⟨hu10,hc1⟩ := nonnine_cell_unique u 10 1 c 1
          hu (by decide) (by decide) hc (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
          (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
          (by omega)
        exact Or.inl ⟨rfl,hu10,hc1⟩
      · obtain ⟨hu15,hc0⟩ := nonnine_cell_unique u 15 1 c 0
          hu (by decide) (by decide) hc (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
          (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
          (by omega)
        exact Or.inr (Or.inl ⟨rfl,hu15,hc0⟩)
      · obtain ⟨hu12,hc1⟩ := nonnine_cell_unique u 12 1 c 1
          hu (by decide) (by decide) hc (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
          (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
          (by omega)
        exact Or.inr (Or.inr (Or.inl ⟨rfl,hu12,hc1⟩))
      · obtain ⟨hu17,hc0⟩ := nonnine_cell_unique u 17 1 c 0
          hu (by decide) (by decide) hc (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
          (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
          (by omega)
        exact Or.inr (Or.inr (Or.inr ⟨rfl,hu17,hc0⟩))
    have hin : (u+1)/10=1 := by
      rcases hfront with h|h|h|h <;> omega
    have hDf : exitCarry D 1=1 := by
      simpa only [exitCarry,hin] using hf
    have hrest : C=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 := by
      have he := congrArg List.tail hmap
      simpa only [aligned_cons,hin,List.tail_cons] using he.symm
    have hDne : D≠[] := by
      intro hnil
      have hCnil : C=[] := by
        simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,
          digits,List.reverse_nil,List.zipWith_nil_left] using hrest
      exact hCne hCnil
    exact ⟨u,D,hD,hDne,rfl,hfront,hDf,hrest⟩

end PhaseThreeFourComplete

/-- The entire phase3 predecessor and its residual belong to the same
original returning family and the same prior U,A,B,C witnesses. -/
theorem returning_phase3_four_five_six_seven_complete_cut
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ U a A b B v C u D, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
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
      A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
      bounded C ∧ C≠[] ∧ Q 4=v::C ∧
      ((b=3 ∧ (v=2 ∨ v=11)) ∨ (b=7 ∧ (v=6 ∨ v=15))) ∧
      PhaseFourFiveComplete.phase4Prefix (Q 4)=Q 5++[10] ∧
      PhaseFourFiveComplete.phase4Residual C v=B++[10] ∧
      exitCarry (Q 4) 0=exitCarry C (v/10) ∧
      exitCarry (Q 4).reverse 1=(v+exitCarry C.reverse 1)/10 ∧
      Q 4=N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1 ∧
      exitCarry (Q 3) 1=1 ∧ exitCarry (Q 3).reverse 1=1 ∧
      bounded D ∧ D≠[] ∧ Q 3=u::D ∧
      ((v=2 ∧ u=10 ∧ exitCarry D.reverse 1=1) ∨
       (v=11 ∧ u=15 ∧ exitCarry D.reverse 1=0) ∨
       (v=6 ∧ u=12 ∧ exitCarry D.reverse 1=1) ∨
       (v=15 ∧ u=17 ∧ exitCarry D.reverse 1=0)) ∧
      exitCarry D 1=1 ∧
      C=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 := by
  obtain ⟨U,a,A,b,B,v,C,hU,hUne,h7,hUr,hUf,h8,h8f,
      hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
      hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,
      hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r⟩ :=
    returning_phase4_five_six_seven_complete_cut Q h
  have h3 := h 3 (by decide)
  change Accept (leftFrame (tableFrame 3) 1 7 14)
    (Q 3++[16,16]) (Q 4++[14,14]) at h3
  have hQ3 : bounded (Q 3) := by
    intro x hx
    exact h3.1 x (List.mem_append_left _ hx)
  obtain ⟨hmap3,h3f,h3r⟩ :=
    PhaseThreeFourComplete.phase3_complete_alignment (Q 3) (Q 4) h3
  have hv : v=2 ∨ v=11 ∨ v=6 ∨ v=15 := by
    rcases hfront4 with hb3|hb7
    · rcases hb3.2 with hv2|hv11
      · exact Or.inl hv2
      · exact Or.inr (Or.inl hv11)
    · rcases hb7.2 with hv6|hv15
      · exact Or.inr (Or.inr (Or.inl hv6))
      · exact Or.inr (Or.inr (Or.inr hv15))
  have hmap3' : N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1=v::C :=
    hmap3.symm.trans h4word
  obtain ⟨u,D,hD,hDne,h3word,hfront3,hDf,hrest3⟩ :=
    PhaseThreeFourComplete.phase3_two_eleven_six_fifteen_predecessor
      (Q 3) C v hQ3 hCne h3f h3r hv hmap3'
  exact ⟨U,a,A,b,B,v,C,u,D,hU,hUne,h7,hUr,hUf,h8,h8f,
    hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
    hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,
    hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,
    hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3⟩

#print axioms PhaseThreeFourComplete.phase3_complete_alignment
#print axioms PhaseThreeFourComplete.phase3_two_eleven_six_fifteen_predecessor
#print axioms returning_phase3_four_five_six_seven_complete_cut
end UniformCapLeftTailDynamics
