import P196.UniformCapLeftTailDynamics.RootEightPhaseEightNineComplete

/-! Recover two non-neutral source cells from the same aligned phase9
word, retaining the complete residual image and both actual carry exits. -/
namespace UniformCapLeftTailDynamics.PhaseNineTwoCellSource
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem two_non_nine_preimage
    (L K : List Nat) (a b c d : Nat)
    (hL : bounded L)
    (hforward : exitCarry L 1=1) (hreverse : exitCarry L.reverse 1=1)
    (ha : a≤18) (hb : b≤18) (hc : c≤1) (hd : d≤1)
    (houtA : (a+c)/10=1) (houtB : (b+d)/10=c)
    (hlowA : (a+1)/10=1)
    (hneA : (a+1)%10+(a+c)%10≠9)
    (hneB : (b+1)%10+(b+d)%10≠9)
    (himage : N152CarrySeparation.NeutralRunInverse.aligned L 1 1=
      ((a+1)%10+(a+c)%10)::((b+1)%10+(b+d)%10)::K) :
    ∃ D, bounded D ∧ L=a::b::D ∧
      exitCarry D.reverse 1=d ∧ exitCarry D ((b+1)/10)=1 ∧
      K=N152CarrySeparation.NeutralRunInverse.aligned D ((b+1)/10) 1 := by
  cases L with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits] at himage
  | cons x C =>
    have hx : x≤18 := hL x List.mem_cons_self
    have hC : bounded C := by
      intro y hy
      exact hL y (List.mem_cons_of_mem x hy)
    let q := exitCarry C.reverse 1
    have hq : q≤1 := exit_bound C.reverse 1 (by decide)
      (fun y hy => hC y (List.mem_reverse.mp hy))
    have hqout : (x+q)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hreverse
    have hcell : (x+1)%10+(x+q)%10=(a+1)%10+(a+c)%10 := by
      have he := congrArg (fun W : List Nat => W.headD 0) himage
      simpa only [aligned_cons,List.headD_cons,q] using he
    obtain ⟨hxa,hqc⟩ := nonnine_cell_unique x a 1 q c
      hx ha (by decide) hq hc
      (hqout.trans houtA.symm) hcell (by simpa only [hcell] using hneA)
    subst x
    cases C with
    | nil =>
      have he := congrArg (fun W : List Nat => W.tail) himage
      simp [aligned_cons,N152CarrySeparation.NeutralRunInverse.aligned,digits] at he
    | cons y D =>
      have hy : y≤18 := hC y List.mem_cons_self
      have hD : bounded D := by
        intro v hv
        exact hC v (List.mem_cons_of_mem y hv)
      let e := exitCarry D.reverse 1
      have he : e≤1 := exit_bound D.reverse 1 (by decide)
        (fun v hv => hD v (List.mem_reverse.mp hv))
      have heout : (y+e)/10=c := by
        simpa only [q,List.reverse_cons,exit_append,exitCarry,e] using hqc
      have hcellB : (y+1)%10+(y+e)%10=(b+1)%10+(b+d)%10 := by
        have ht := congrArg (fun W : List Nat => W.tail.headD 0) himage
        simpa only [aligned_cons,List.tail_cons,List.headD_cons,hlowA,e] using ht
      obtain ⟨hyb,hed⟩ := nonnine_cell_unique y b 1 e d
        hy hb (by decide) he hd
        (heout.trans houtB.symm) hcellB (by simpa only [hcellB] using hneB)
      subst y
      have hDf : exitCarry D ((b+1)/10)=1 := by
        simpa only [exitCarry,hlowA] using hforward
      have hrest : K=N152CarrySeparation.NeutralRunInverse.aligned D ((b+1)/10) 1 := by
        have ht := congrArg (fun W : List Nat => W.tail.tail) himage
        have heq :
            N152CarrySeparation.NeutralRunInverse.aligned D ((b+1)/10) 1=K := by
          simpa only [aligned_cons,List.tail_cons,hlowA] using ht
        exact heq.symm
      exact ⟨D,hD,rfl,hed,hDf,hrest⟩

abbrev PhaseNineThreeSourceFronts
    (L K D : List Nat) (r s : Nat) : Prop :=
  (r=3 ∧ s=8 ∧ L=11::3::D ∧
    exitCarry D 0=1 ∧ exitCarry D.reverse 1=1 ∧
    K=N152CarrySeparation.NeutralRunInverse.aligned D 0 1) ∨
  (r=3 ∧ s=17 ∧ L=11::8::D ∧
    exitCarry D 0=1 ∧ exitCarry D.reverse 1=0 ∧
    K=N152CarrySeparation.NeutralRunInverse.aligned D 0 1) ∨
  (r=12 ∧ s=8 ∧ L=15::13::D ∧
    exitCarry D 1=1 ∧ exitCarry D.reverse 1=1 ∧
    K=N152CarrySeparation.NeutralRunInverse.aligned D 1 1)

/-- The three target fronts pull back to three correlated source fronts.
The residual K is the entire aligned image of the same D. -/
theorem aligned_three_fronts_preimage
    (L K : List Nat) (r s : Nat) (hL : bounded L)
    (hforward : exitCarry L 1=1) (hreverse : exitCarry L.reverse 1=1)
    (himage : N152CarrySeparation.NeutralRunInverse.aligned L 1 1=r::s::K)
    (hfront : (r=3 ∧ s=8) ∨ (r=3 ∧ s=17) ∨ (r=12 ∧ s=8)) :
    ∃ D, bounded D ∧ D=L.tail.tail ∧ PhaseNineThreeSourceFronts L K D r s := by
  rcases hfront with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨D,hD,hword,hDr,hDf,hrest⟩ :=
      two_non_nine_preimage L K 11 3 0 1 hL hforward hreverse
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceMod] using himage)
    have hid : D=L.tail.tail := by simp only [hword,List.tail_cons]
    refine ⟨D,hD,hid,Or.inl ?_⟩
    exact ⟨rfl,rfl,hword,by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hDf,
      hDr,by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hrest⟩
  · obtain ⟨D,hD,hword,hDr,hDf,hrest⟩ :=
      two_non_nine_preimage L K 11 8 0 0 hL hforward hreverse
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceMod] using himage)
    have hid : D=L.tail.tail := by simp only [hword,List.tail_cons]
    refine ⟨D,hD,hid,Or.inr (Or.inl ?_)⟩
    exact ⟨rfl,rfl,hword,by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hDf,
      hDr,by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hrest⟩
  · obtain ⟨D,hD,hword,hDr,hDf,hrest⟩ :=
      two_non_nine_preimage L K 15 13 1 1 hL hforward hreverse
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceMod] using himage)
    have hid : D=L.tail.tail := by simp only [hword,List.tail_cons]
    refine ⟨D,hD,hid,Or.inr (Or.inr ?_)⟩
    exact ⟨rfl,rfl,hword,by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hDf,
      hDr,by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hrest⟩

#print axioms aligned_three_fronts_preimage
end UniformCapLeftTailDynamics.PhaseNineTwoCellSource
