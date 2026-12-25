import P196.UniformCapLeftTailDynamics.RootEightPhaseEightNineComplete
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOneTwoFourSource
import Lean.PrivateName

/-! The actual phase8 image cannot produce phase10 initial cells12,17.
The phase9 reverse guard and accepted non-neutral inverse retain the
same two predecessor cells; the full phase8 terminal remains present. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseEightSixteenPrefix PhaseTenNineElevenSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseEightNineComplete

macro "ffba_phase8_fifteen_digit_pair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
    `UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair))

private theorem phase8_fifteen_second_bound
    (W : List Nat) (hW : bounded W)
    (hh : (phase8Prefix W 8).headD 0=15) :
    (phase8Prefix W 8).tail.headD 0≤17 := by
  cases W with
  | nil =>
    simp [phase8Prefix,digits,exitCarry] at hh
  | cons a C =>
    have ha : a≤18 := hW a List.mem_cons_self
    have hC : bounded C := by
      intro x hx
      exact hW x (List.mem_cons_of_mem a hx)
    let c := exitCarry C.reverse 0
    have hc : c≤1 := exit_bound C.reverse 0 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hfirst : (a+1)%10+7+(a+c)/10=15 := by
      have he := hh
      simp only [phase8Prefix,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,List.reverse_cons,exit_append,exitCarry] at he
      change (a+1)%10+(7+(a+c)/10)=15 at he
      omega
    have hapair : a=7 ∨ a=16 := by
      exact ffba_phase8_fifteen_digit_pair a c 7 ha hc (by decide)
        (Or.inr (by omega))
    cases C with
    | nil =>
      rcases hapair with rfl|rfl <;>
        simp [phase8Prefix,digits,exitCarry]
    | cons b D =>
      have hhi : (digits (a::b::D).reverse 0).reverse=
          (a+exitCarry (b::D).reverse 0)%10::
            (digits (b::D).reverse 0).reverse := by
        simp only [List.reverse_cons,digits_append,digits,
          List.reverse_append,List.reverse_nil,List.nil_append,
          List.singleton_append]
      have hsecond : (phase8Prefix (a::b::D) 8).tail.headD 0=
          (b+(a+1)/10)%10+(a+c)%10 := by
        simp only [phase8Prefix,hhi,digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons,c]
      have hhigh : (a+c)%10≤8 := by
        rcases hapair with rfl|rfl <;> omega
      have hlow := Nat.mod_lt (b+(a+1)/10) (by decide : 0<10)
      omega

private theorem phase8_aligned_twelve_seventeen_rejected
    (W L : List Nat) (hW : bounded W) (hL : bounded L)
    (hmap : phase8Prefix W 8=L++[16])
    (hrev : exitCarry L.reverse 1=1)
    (hh : (N152CarrySeparation.NeutralRunInverse.aligned L 1 1).headD 0=12)
    (hs : (N152CarrySeparation.NeutralRunInverse.aligned L 1 1).tail.headD 0=17) :
    False := by
  cases L with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits] at hh
  | cons a C =>
    have ha : a≤18 := hL a List.mem_cons_self
    have hC : bounded C := by
      intro x hx
      exact hL x (List.mem_cons_of_mem a hx)
    let c := exitCarry C.reverse 1
    have hc : c≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hcarry : (a+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hrev
    have hcell : (a+1)%10+(a+c)%10=12 := by
      simpa only [aligned_cons,List.headD_cons,c] using hh
    obtain ⟨ha15,hc1⟩ := nonnine_cell_unique a 15 1 c 1
      ha (by decide) (by decide) hc (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hcarry)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell)
      (by simpa only [hcell] using (by decide : (12:Nat)≠9))
    subst a
    cases C with
    | nil =>
      simp [N152CarrySeparation.NeutralRunInverse.aligned,digits] at hs
    | cons b D =>
      have hb : b≤18 := hC b List.mem_cons_self
      have hD : bounded D := by
        intro x hx
        exact hC x (List.mem_cons_of_mem b hx)
      let d := exitCarry D.reverse 1
      have hd : d≤1 := exit_bound D.reverse 1 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx))
      have hcarryB : (b+d)/10=1 := by
        simpa only [c,List.reverse_cons,exit_append,exitCarry,d] using hc1
      have hcellB : (b+1)%10+(b+d)%10=17 := by
        simpa only [aligned_cons,List.tail_cons,List.headD_cons,
          Nat.reduceAdd,Nat.reduceDiv,d] using hs
      obtain ⟨hb18,hd0⟩ := nonnine_cell_unique b 18 1 d 0
        hb (by decide) (by decide) hd (by decide)
        (by simpa only [Nat.add_zero,Nat.reduceDiv] using hcarryB)
        (by simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hcellB)
        (by simpa only [hcellB] using (by decide : (17:Nat)≠9))
      subst b
      have hheadW : (phase8Prefix W 8).headD 0=15 := by
        simp only [hmap,List.cons_append,List.headD_cons]
      have hsecondW : (phase8Prefix W 8).tail.headD 0=18 := by
        simp only [hmap,List.cons_append,List.tail_cons,List.headD_cons]
      have hbound := phase8_fifteen_second_bound W hW hheadW
      omega

end PhaseEightNineComplete

/-- The whole phase8/9 maps exclude the source prefix12,17 directly on Q. -/
theorem returning_phase10_twelve_seventeen_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hh : (Q 10).headD 0=12) (hs : (Q 10).tail.headD 0=17) :
    False := by
  obtain ⟨h8,h9,hmap,hrow,_,hrev⟩ := returning_phase8_nine_complete_prefix Q h
  exact PhaseEightNineComplete.phase8_aligned_twelve_seventeen_rejected
    (Q 8) (Q 9) h8 h9 hmap hrev
    (by simpa only [hrow] using hh) (by simpa only [hrow] using hs)

/-- The B12 two-four trace keeps its original witnesses and all four
third-cell rows. Its phase10 prefix has only three correlated alternatives. -/
theorem returning_phase10_twelve_one_two_four_source_fronts
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B) :
    PhaseTenTwelveOneTwoFourTrace Q V B ∧
      ∃ r s A T, bounded A ∧ A≠[] ∧ R=r::s::A ∧
        ((r=3 ∧ s=8) ∨ (r=3 ∧ s=17) ∨ (r=12 ∧ s=8)) ∧
        bounded T ∧ T≠[] ∧ exitCarry T 1=1 ∧
        exitCarry T.reverse 1=1 ∧ T=residualImage A s z ∧
        Q 11=(9::11::T)++[10] ∧
        Q 12=(0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2] ∧
        HeadTwoFourThirdState ((Q 13).tail.tail.headD 0)
          (exitCarry (Q 13).tail.tail.tail.reverse 0)
          ((Q 14).tail.tail.headD 0)
          (exitCarry (Q 14).tail.tail.reverse 0) (B.tail.headD 0) := by
  obtain ⟨hold,r,s,A,T,hA,hAne,hRword,hr,hs,hT,hTne,
      hTf,hTr,hTimage,h11,h12,hstates⟩ :=
    returning_phase10_twelve_one_two_four_source Q h R z hz hrow10 V B htrace
  have hfront : (r=3 ∧ s=8) ∨ (r=3 ∧ s=17) ∨ (r=12 ∧ s=8) := by
    rcases hr with hr3|hr12
    · rcases hs with hs8|hs17
      · exact Or.inl ⟨hr3,hs8⟩
      · exact Or.inr (Or.inl ⟨hr3,hs17⟩)
    · rcases hs with hs8|hs17
      · exact Or.inr (Or.inr ⟨hr12,hs8⟩)
      · have hh10 : (Q 10).headD 0=12 := by
          simp only [hrow10,hRword,hr12,hs17,List.cons_append,List.headD_cons]
        have hs10 : (Q 10).tail.headD 0=17 := by
          simp only [hrow10,hRword,hr12,hs17,List.cons_append,
            List.tail_cons,List.headD_cons]
        exact False.elim (returning_phase10_twelve_seventeen_rejected
          Q h hh10 hs10)
  exact ⟨hold,r,s,A,T,hA,hAne,hRword,hfront,hT,hTne,
    hTf,hTr,hTimage,h11,h12,hstates⟩

#print axioms returning_phase10_twelve_seventeen_rejected
#print axioms returning_phase10_twelve_one_two_four_source_fronts
end UniformCapLeftTailDynamics
