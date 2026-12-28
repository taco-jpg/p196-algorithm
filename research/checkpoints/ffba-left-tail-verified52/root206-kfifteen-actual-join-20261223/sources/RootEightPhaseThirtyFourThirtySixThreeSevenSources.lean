import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFourCellSources

/-! The next actual phase36 output3/7 below the complete four-cell opening.
All source and target suffixes remain the same words. Empty tails are
excluded by the literal terminal4 equation, not by a reverse inlet1. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyFourThirtySixFourCellSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "three_seven_existing_scan_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_head_upper))

namespace PhaseThirtyFourThirtySixThreeSevenSources

private theorem three_seven_scan_cell
    (g s d : Nat) (hg : g≤18) (hs : s≤1)
    (hd : d=3 ∨ d=7)
    (hhead : g%10+3+(g+s)/10=d) :
    (d=3 ∧ g=0) ∨ (d=7 ∧ g=4) ∨ (d=7 ∧ g=13) := by
  by_cases hlow : g<10
  · have hm : g%10=g := Nat.mod_eq_of_lt hlow
    have hq : (g+s)/10≤1 := by omega
    have hcases : (g+s)/10=0 ∨ (g+s)/10=1 := by omega
    rw [hm] at hhead
    rcases hcases with hz | ho
    · rw [hz,Nat.add_zero] at hhead
      rcases hd with h3 | h7
      · exact Or.inl ⟨h3,by omega⟩
      · exact Or.inr (Or.inl ⟨h7,by omega⟩)
    · have hsum : 10≤g+s := by omega
      rw [ho] at hhead
      rcases hd with h3 | h7 <;> omega
  · have hg10 : 10≤g := by omega
    have hm : g%10=g-10 := by omega
    have hq : (g+s)/10=1 := by omega
    rw [hm,hq] at hhead
    rcases hd with h3 | h7
    · omega
    · exact Or.inr (Or.inr ⟨h7,by omega⟩)

private theorem aligned_high_zero_four_thirteen
    (a r g : Nat) (ha : a≤18) (hr : r≤1)
    (hreverse : (a+r)/10=1)
    (hword : g=(a+1)%10+(a+r)%10)
    (hg : g=0 ∨ g=4 ∨ g=13) :
    (a=9 ∧ r=1 ∧ g=0) ∨
      (a=11 ∧ r=1 ∧ g=4) ∨
      (a=16 ∧ r=0 ∧ g=13) := by
  by_cases hlow : a<10
  · have ha9 : a=9 := by omega
    have hr1 : r=1 := by omega
    subst a
    subst r
    have hg0 : g=0 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hword
    exact Or.inl ⟨rfl,rfl,hg0⟩
  · have ha10 : 10≤a := by omega
    have hm1 : (a+1)%10=a+1-10 := by omega
    have hm2 : (a+r)%10=a+r-10 := by omega
    rw [hm1,hm2] at hword
    rcases hg with hg0 | hg4 | hg13
    · omega
    · exact Or.inr (Or.inl ⟨by omega,by omega,hg4⟩)
    · exact Or.inr (Or.inr ⟨by omega,by omega,hg13⟩)

abbrev ThreeSevenSourceRows (d a r g : Nat) : Prop :=
  (d=3 ∧ a=9 ∧ r=1 ∧ g=0) ∨
    (d=7 ∧ a=11 ∧ r=1 ∧ g=4) ∨
    (d=7 ∧ a=16 ∧ r=0 ∧ g=13)

theorem phase36_aligned_three_seven_sources
    (A G T : List Nat) (d : Nat)
    (hA : bounded A) (hAne : A≠[]) (hG : bounded G)
    (hAf : exitCarry A 1=1) (hAr : exitCarry A.reverse 1=1)
    (hGword : G=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (hd : d=3 ∨ d=7)
    (hcut : (d::T)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0)) :
    ∃ a B g H,
      A=a::B ∧ G=g::H ∧ bounded B ∧ B≠[] ∧ bounded H ∧ H≠[] ∧
      H=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 ∧
      exitCarry B 1=1 ∧
      ThreeSevenSourceRows d a (exitCarry B.reverse 1) g ∧
      T++[4]=phase36Scan H (g/10) ((g+exitCarry H.reverse 0)%10) := by
  cases A with
  | nil => exact False.elim (hAne rfl)
  | cons a B =>
    have ha : a≤18 := hA a List.mem_cons_self
    have hB : bounded B := fun x hx => hA x (List.mem_cons_of_mem a hx)
    have hr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
    have hreverse : (a+exitCarry B.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hAr
    have hi : (a+1)/10=1 := by omega
    let g := (a+1)%10+(a+exitCarry B.reverse 1)%10
    let H := N152CarrySeparation.NeutralRunInverse.aligned B 1 1
    have hGshape : G=g::H := by
      simpa only [aligned_cons,hi] using hGword
    have hg : g≤18 := hG g (by rw [hGshape]; exact List.mem_cons_self)
    have hH : bounded H := by
      intro x hx
      apply hG x
      rw [hGshape]
      exact List.mem_cons_of_mem g hx
    have hs : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
    have hhead : g%10+3+(g+exitCarry H.reverse 0)/10=d := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hcut
      simpa only [List.cons_append,hGshape,phase36_scan_cons,List.headD_cons,
        Nat.add_zero,List.reverse_cons,exit_append,exitCarry,Nat.add_assoc]
        using hh.symm
    have hScanRows := three_seven_scan_cell g (exitCarry H.reverse 0) d
      hg hs hd hhead
    have hgSet : g=0 ∨ g=4 ∨ g=13 := by
      rcases hScanRows with ⟨_,h0⟩ | ⟨_,h4⟩ | ⟨_,h13⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h4)
      · exact Or.inr (Or.inr h13)
    have hSourceRows := aligned_high_zero_four_thirteen a (exitCarry B.reverse 1) g
      ha hr hreverse rfl hgSet
    have hRows : ThreeSevenSourceRows d a (exitCarry B.reverse 1) g := by
      rcases hSourceRows with ⟨ha9,hr1,hg0⟩ | ⟨ha11,hr1,hg4⟩ | ⟨ha16,hr0,hg13⟩
      · have hd3 : d=3 := by
          rcases hScanRows with ⟨h3,_⟩ | ⟨_,h4⟩ | ⟨_,h13⟩ <;> omega
        exact Or.inl ⟨hd3,ha9,hr1,hg0⟩
      · have hd7 : d=7 := by
          rcases hScanRows with ⟨_,h0⟩ | ⟨h7,_⟩ | ⟨h7,_⟩ <;> omega
        exact Or.inr (Or.inl ⟨hd7,ha11,hr1,hg4⟩)
      · have hd7 : d=7 := by
          rcases hScanRows with ⟨_,h0⟩ | ⟨h7,_⟩ | ⟨h7,_⟩ <;> omega
        exact Or.inr (Or.inr ⟨hd7,ha16,hr0,hg13⟩)
    have hCells :
        d::(T++[4])=
          (g%10+(3+exitCarry (g::H).reverse 0))::
            phase36Scan H (g/10) ((g+exitCarry H.reverse 0)%10) := by
      simpa only [List.cons_append,hGshape,phase36_scan_cons,Nat.add_zero] using hcut
    have hTail : T++[4]=phase36Scan H (g/10) ((g+exitCarry H.reverse 0)%10) :=
      (List.cons.inj hCells).2
    have hHne : H≠[] := by
      intro hn
      have hlast : (4:Nat)=(2+g/10)+(g+0)%10 := by
        simpa only [hn,phase36Scan,digits,exitCarry,List.reverse_append,
          List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
          List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons]
          using congrArg (fun X : List Nat => X.reverse.headD 0) hTail
      rcases hgSet with hg0 | hg4 | hg13
      · rw [hg0] at hlast
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hlast <;> omega
      · rw [hg4] at hlast
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hlast <;> omega
      · rw [hg13] at hlast
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hlast <;> omega
    have hBne : B≠[] := by
      intro hn
      have hnil : H=[] := by
        simp only [H,hn,N152CarrySeparation.NeutralRunInverse.aligned,
          digits,List.reverse_nil,List.zipWith_nil_left]
      exact hHne hnil
    have hBf : exitCarry B 1=1 := by
      simpa only [exitCarry,hi] using hAf
    exact ⟨a,B,g,H,rfl,hGshape,hB,hBne,hH,hHne,rfl,hBf,hRows,hTail⟩

theorem phase36_seven_following_upper
    (G T : List Nat) (hG : bounded G)
    (hcut : (7::T)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0)) :
    (T++[4]).headD 0≤14 := by
  have hstart : phase36Scan G 0 (3+exitCarry G.reverse 0)=7::(T++[4]) := by
    simpa only [List.cons_append] using hcut.symm
  obtain ⟨g,H,hGword,hH,hi,hTail,hState⟩ :=
    prefix36_normal_step G (T++[4]) 0 (3+exitCarry G.reverse 0) 3 7
      hG (by decide) (four36_append_four_ne_nil T)
      (by simp only [Nat.add_zero]) (by decide) (by decide) hstart
  have hUpper := three_seven_existing_scan_upper H ((g+0)/10)
    ((g+exitCarry H.reverse 0)%10) 4 hH hState
  simpa only [←hTail,Nat.reduceAdd] using hUpper

end PhaseThirtyFourThirtySixThreeSevenSources

#print axioms PhaseThirtyFourThirtySixThreeSevenSources.phase36_aligned_three_seven_sources
#print axioms PhaseThirtyFourThirtySixThreeSevenSources.phase36_seven_following_upper

end UniformCapLeftTailDynamics
