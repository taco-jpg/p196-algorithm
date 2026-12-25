import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoSevenPhaseEight
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenEightComplete

/-! Exact same-word phase7 predecessor of the complete B10 phase8 front. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTenTwoSevenSource

private theorem phase7_first_source (r c a : Nat)
    (hr : r≤18) (hc : c≤1) (ha : a=3 ∨ a=12)
    (hout : (r+c)/10=1)
    (hcell : (r+0)%10+(r+c)%10=a) :
    (a=3 ∧ r=11 ∧ c=1) ∨ (a=12 ∧ r=16 ∧ c=0) := by
  rcases ha with rfl|rfl
  · obtain ⟨hr11,hc1⟩ := nonnine_cell_unique r 11 0 c 1
      hr (by decide) (by decide) hc (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
      (by omega)
    exact Or.inl ⟨rfl,hr11,hc1⟩
  · obtain ⟨hr16,hc0⟩ := nonnine_cell_unique r 16 0 c 0
      hr (by decide) (by decide) hc (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
      (by omega)
    exact Or.inr ⟨rfl,hr16,hc0⟩

abbrev Phase7SecondSource (x s d c : Nat) : Prop :=
  (x=1 ∧ s=10*c ∧ d=0) ∨
  (x=10 ∧ s=4+10*c ∧ d=1) ∨
  (x=6 ∧ s=2+10*c ∧ d=1) ∨
  (x=15 ∧ s=7+10*c ∧ d=0)

private theorem phase7_second_source (s d x c : Nat)
    (hs : s≤18) (hd : d≤1) (hc : c≤1)
    (hx : x=1 ∨ x=10 ∨ x=6 ∨ x=15)
    (hout : (s+d)/10=c)
    (hcell : (s+1)%10+(s+d)%10=x) :
    Phase7SecondSource x s d c := by
  have hc01 : c=0 ∨ c=1 := by omega
  unfold Phase7SecondSource
  rcases hc01 with rfl|rfl <;> rcases hx with rfl|rfl|rfl|rfl
  · obtain ⟨hs0,hd0⟩ := nonnine_cell_unique s 0 1 d 0
      hs (by decide) (by decide) hd (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
      (by omega)
    exact Or.inl ⟨rfl,by omega,hd0⟩
  · obtain ⟨hs0,hd0⟩ := nonnine_cell_unique s 4 1 d 1
      hs (by decide) (by decide) hd (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
      (by omega)
    exact Or.inr (Or.inl ⟨rfl,by omega,hd0⟩)
  · obtain ⟨hs0,hd0⟩ := nonnine_cell_unique s 2 1 d 1
      hs (by decide) (by decide) hd (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
      (by omega)
    exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega,hd0⟩))
  · obtain ⟨hs0,hd0⟩ := nonnine_cell_unique s 7 1 d 0
      hs (by decide) (by decide) hd (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
      (by omega)
    exact Or.inr (Or.inr (Or.inr ⟨rfl,by omega,hd0⟩))
  · obtain ⟨hs0,hd0⟩ := nonnine_cell_unique s 10 1 d 0
      hs (by decide) (by decide) hd (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
      (by omega)
    exact Or.inl ⟨rfl,by omega,hd0⟩
  · obtain ⟨hs0,hd0⟩ := nonnine_cell_unique s 14 1 d 1
      hs (by decide) (by decide) hd (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
      (by omega)
    exact Or.inr (Or.inl ⟨rfl,by omega,hd0⟩)
  · obtain ⟨hs0,hd0⟩ := nonnine_cell_unique s 12 1 d 1
      hs (by decide) (by decide) hd (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
      (by omega)
    exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega,hd0⟩))
  · obtain ⟨hs0,hd0⟩ := nonnine_cell_unique s 17 1 d 0
      hs (by decide) (by decide) hd (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
      (by omega)
    exact Or.inr (Or.inr (Or.inr ⟨rfl,by omega,hd0⟩))

/-- The two original source coefficients are recovered from the full neutral
image. F may be empty; its true inlet and both actual exits are retained. -/
theorem phase7_two_seven_complete_source
    (U E : List Nat) (a x : Nat)
    (hU : bounded U) (hUr : exitCarry U.reverse 0=1)
    (hUf : exitCarry U 0=0) (hEne : E≠[])
    (ha : a=3 ∨ a=12) (hx : x=1 ∨ x=10 ∨ x=6 ∨ x=15)
    (hmap : N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8]=a::x::E) :
    ∃ r s F, U=r::s::F ∧ bounded F ∧
      ((a=3 ∧ r=11 ∧ exitCarry (s::F).reverse 0=1) ∨
       (a=12 ∧ r=16 ∧ exitCarry (s::F).reverse 0=0)) ∧
      Phase7SecondSource x s (exitCarry F.reverse 0)
        (exitCarry (s::F).reverse 0) ∧
      (s+1)/10=exitCarry (s::F).reverse 0 ∧
      exitCarry F (exitCarry (s::F).reverse 0)=0 ∧
      E=N152CarrySeparation.NeutralRunInverse.aligned F
        (exitCarry (s::F).reverse 0) 0++[8] := by
  cases U with
  | nil => simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] at hUr
  | cons r C =>
    have hr : r≤18 := hU r List.mem_cons_self
    have hC : bounded C := fun t ht => hU t (List.mem_cons_of_mem r ht)
    let c := exitCarry C.reverse 0
    have hc : c≤1 := exit_bound C.reverse 0 (by decide)
      (fun t ht => hC t (List.mem_reverse.mp ht))
    have hcarry : (r+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hUr
    have hfirst : (r+0)%10+(r+c)%10=a := by
      have he := congrArg (fun L : List Nat => L.headD 0) hmap
      simpa only [aligned_cons,List.cons_append,List.headD_cons,c] using he
    have hf := phase7_first_source r c a hr hc ha hcarry hfirst
    have hrq : (r+0)/10=1 := by
      rcases hf with ⟨_,hr11,_⟩|⟨_,hr16,_⟩ <;> omega
    have hCmap : N152CarrySeparation.NeutralRunInverse.aligned C 1 0++[8]=x::E := by
      have he := congrArg List.tail hmap
      simpa only [aligned_cons,List.cons_append,List.tail_cons,hrq] using he
    cases C with
    | nil =>
      have he := congrArg List.length hCmap
      have hlen : E.length=0 := by
        simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] using he.symm
      exact False.elim (hEne (List.length_eq_zero_iff.mp hlen))
    | cons s F =>
      have hs : s≤18 := hC s List.mem_cons_self
      have hF : bounded F := fun t ht => hC t (List.mem_cons_of_mem s ht)
      let d := exitCarry F.reverse 0
      have hd : d≤1 := exit_bound F.reverse 0 (by decide)
        (fun t ht => hF t (List.mem_reverse.mp ht))
      have hscarry : (s+d)/10=c := by
        simp only [c,d,List.reverse_cons,exit_append,exitCarry]
      have hsecond : (s+1)%10+(s+d)%10=x := by
        have he := congrArg (fun L : List Nat => L.headD 0) hCmap
        simpa only [aligned_cons,List.cons_append,List.headD_cons,d] using he
      have hsource := phase7_second_source s d x c hs hd hc hx hscarry hsecond
      have hq : (s+1)/10=c := by
        have hc01 : c=0 ∨ c=1 := by omega
        rcases hsource with h1|h10|h6|h15 <;>
          rcases hc01 with hc0|hc1 <;> omega
      have hFf : exitCarry F c=0 := by
        have he := hUf
        simpa only [exitCarry,hrq,hq] using he
      have hE : E=N152CarrySeparation.NeutralRunInverse.aligned F c 0++[8] := by
        have he := congrArg List.tail hCmap
        simpa only [aligned_cons,List.cons_append,List.tail_cons,hq] using he.symm
      exact ⟨r,s,F,rfl,hF,hf,hsource,hq,hFf,hE⟩

end PhaseTenTwoSevenSource

/-- The physical B10 trace fixes the complete phase7 source on the same Q.
No existence claim for a returning cap or arbitrary carry witness is added. -/
theorem returning_phase10_two_seven_phase7_source
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R A T : List Nat) (z : Nat)
    (hrow10 : Q 10=R++[z,14])
    (htrace : PhaseTenTwoSevenCompleteSourceTrace Q R z A T) :
    PhaseTenTwoSevenCompleteSourceTrace Q R z A T ∧
      ∃ b D a x E U r s F, bounded D ∧ D≠[] ∧ Q 9=11::b::D ∧
        (b=4 ∨ b=9) ∧ exitCarry D.reverse 1=0 ∧
        exitCarry D ((b+1)/10)=1 ∧
        A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D ((b+1)/10) 1 ∧
        bounded E ∧ E≠[] ∧ Q 8=a::x::E ∧ (a=3 ∨ a=12) ∧
        PhaseTenTwoSevenSource.Phase8TwoSevenFront b x (exitCarry (x::E).reverse 0) ∧
        (x+(a+1)/10)/10=x/10 ∧
        PhaseTenTwoSevenSource.phase8Residual E x=D++[16] ∧
        Q 7=8::U ∧ bounded U ∧ U≠[] ∧ exitCarry U.reverse 0=1 ∧
        exitCarry U 0=0 ∧
        Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
        exitCarry (Q 8) 1=0 ∧ U=r::s::F ∧ bounded F ∧ F≠[] ∧
        ((a=3 ∧ r=11 ∧ exitCarry (s::F).reverse 0=1) ∨
         (a=12 ∧ r=16 ∧ exitCarry (s::F).reverse 0=0)) ∧
        PhaseTenTwoSevenSource.Phase7SecondSource x s (exitCarry F.reverse 0)
          (exitCarry (s::F).reverse 0) ∧
        (s+1)/10=exitCarry (s::F).reverse 0 ∧
        exitCarry F (exitCarry (s::F).reverse 0)=0 ∧
        E=N152CarrySeparation.NeutralRunInverse.aligned F
          (exitCarry (s::F).reverse 0) 0++[8] := by
  obtain ⟨hold,b,D,a,x,E,hD,hDne,h9word,hb,hDr,hDf,hAimage,
      hE,hEne,h8word,ha,hfront,hq8,hresidual⟩ :=
    returning_phase10_two_seven_phase8_source Q h R A T z hrow10 htrace
  obtain ⟨U,h7word,hU,hUne,hUr,hUf,h8image,h8f⟩ :=
    returning_phase7_eight_complete_cut Q h
  have hx : x=1 ∨ x=10 ∨ x=6 ∨ x=15 := by
    rcases hfront with h1|h10|h6|h15
    · exact Or.inl h1.2.1
    · exact Or.inr (Or.inl h10.2.1)
    · exact Or.inr (Or.inr (Or.inl h6.2.1))
    · exact Or.inr (Or.inr (Or.inr h15.2.1))
  have hmap : N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8]=a::x::E :=
    h8image.symm.trans h8word
  obtain ⟨r,s,F,hUword,hF,hfirst,hsecond,hq,hFf,hEimage⟩ :=
    PhaseTenTwoSevenSource.phase7_two_seven_complete_source U E a x
      hU hUr hUf hEne ha hx hmap
  have hFne : F≠[] := by
    intro hnil
    have hE8 : E=[8] := by
      simpa [hnil,N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] using hEimage
    have hDcase : D=[9] ∨ D=[14] := by
      have he := hresidual
      rw [hE8] at he
      rcases hx with rfl|rfl|rfl|rfl
      · have he' : [9]++[16]=D++[16] := by
          simpa [PhaseTenTwoSevenSource.phase8Residual,digits,exitCarry] using he
        exact Or.inl (List.append_cancel_right he').symm
      · have he' : [9]++[16]=D++[16] := by
          simpa [PhaseTenTwoSevenSource.phase8Residual,digits,exitCarry] using he
        exact Or.inl (List.append_cancel_right he').symm
      · have he' : [14]++[16]=D++[16] := by
          simpa [PhaseTenTwoSevenSource.phase8Residual,digits,exitCarry] using he
        exact Or.inr (List.append_cancel_right he').symm
      · have he' : [14]++[16]=D++[16] := by
          simpa [PhaseTenTwoSevenSource.phase8Residual,digits,exitCarry] using he
        exact Or.inr (List.append_cancel_right he').symm
    rcases hDcase with rfl|rfl <;> simp [exitCarry] at hDr
  exact ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
    hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
    h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage⟩

#print axioms PhaseTenTwoSevenSource.phase7_two_seven_complete_source
#print axioms returning_phase10_two_seven_phase7_source
end UniformCapLeftTailDynamics
