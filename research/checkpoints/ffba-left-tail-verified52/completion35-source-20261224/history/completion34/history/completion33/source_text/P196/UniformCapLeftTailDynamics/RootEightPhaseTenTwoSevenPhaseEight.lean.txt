import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoSevenPhaseNine
import P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
import Lean.PrivateName

/-! Exact phase8 source of the B10 neutral alternatives, with full residuals. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseEightSixteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace PhaseTenTwoSevenSource

macro "ffba_two7_phase8_preimage_pair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
    `UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair))

def phase8Residual (E : List Nat) (x : Nat) : List Nat :=
  List.zipWith (·+·)
    (digits E (x/10)++[8+exitCarry E (x/10)])
    ((x+exitCarry E.reverse 0)%10::(digits E.reverse 0).reverse)

abbrev Phase8TwoSevenFront (b x c : Nat) : Prop :=
  (b=4 ∧ x=1 ∧ c=0) ∨ (b=4 ∧ x=10 ∧ c=1) ∨
    (b=9 ∧ x=6 ∧ c=0) ∨ (b=9 ∧ x=15 ∧ c=1)

/-- The second original phase9 coefficient selects correlated phase8
source fronts. The full residual retains terminal16 and the true carry. -/
theorem phase8_eleven_neutral_complete_source
    (W D : List Nat) (b : Nat) (hW : bounded W) (hDne : D≠[])
    (hb : b=4 ∨ b=9)
    (hmap : phase8Prefix W 8=(11::b::D)++[16]) :
    ∃ a x E, bounded E ∧ E≠[] ∧ W=a::x::E ∧
      (a=3 ∨ a=12) ∧
      Phase8TwoSevenFront b x (exitCarry (x::E).reverse 0) ∧
      (x+(a+1)/10)/10=x/10 ∧
      phase8Residual E x=D++[16] := by
  have hh : (phase8Prefix W 8).headD 0=11 := by
    simp only [hmap,List.cons_append,List.headD_cons]
  have hs : (phase8Prefix W 8).tail.headD 0=b := by
    simp only [hmap,List.cons_append,List.tail_cons,List.headD_cons]
  cases W with
  | nil =>
    simp [phase8Prefix,digits,exitCarry] at hh
  | cons a C =>
    have ha : a≤18 := hW a List.mem_cons_self
    have hC : bounded C := by
      intro t ht
      exact hW t (List.mem_cons_of_mem a ht)
    let c := exitCarry C.reverse 0
    have hc : c≤1 := exit_bound C.reverse 0 (by decide)
      (fun t ht => hC t (List.mem_reverse.mp ht))
    have hfirst : (a+1)%10+(7+(a+c)/10)=11 := by
      have he := hh
      simp only [phase8Prefix,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,List.reverse_cons,exit_append,exitCarry] at he
      exact he
    have hapair : a=3 ∨ a=12 :=
      ffba_two7_phase8_preimage_pair a c 3 ha hc (by decide)
        (Or.inr (by omega))
    cases C with
    | nil =>
      have hf := hs
      rcases hapair with rfl|rfl <;>
        simp [phase8Prefix,digits,exitCarry] at hf <;>
        rcases hb with rfl|rfl <;> omega
    | cons x E =>
      have hx : x≤18 := hC x List.mem_cons_self
      have hE : bounded E := by
        intro t ht
        exact hC t (List.mem_cons_of_mem x ht)
      let d := exitCarry E.reverse 0
      have hd : d≤1 := exit_bound E.reverse 0 (by decide)
        (fun t ht => hE t (List.mem_reverse.mp ht))
      have hcarry : (x+d)/10=c := by
        simp only [c,d,List.reverse_cons,exit_append,exitCarry]
      have hhi : (digits (a::x::E).reverse 0).reverse=
          (a+c)%10::(x+d)%10::(digits E.reverse 0).reverse := by
        simp only [List.reverse_cons,digits_append,digits,
          List.reverse_append,List.reverse_nil,List.nil_append,
          List.singleton_append,c,d]
      have hsecond : (x+(a+1)/10)%10+(a+c)%10=b := by
        have he := hs
        simp only [phase8Prefix,hhi,digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons] at he
        exact he
      have hfront : Phase8TwoSevenFront b x c := by
        have hc2 : c=0 ∨ c=1 := by omega
        unfold Phase8TwoSevenFront
        rcases hapair with ha3|ha12 <;>
          rcases hb with hb4|hb9 <;> rcases hc2 with hc0|hc1 <;> omega
      have hxrows : x=1 ∨ x=10 ∨ x=6 ∨ x=15 := by
        rcases hfront with h1|h10|h6|h15
        · exact Or.inl h1.2.1
        · exact Or.inr (Or.inl h10.2.1)
        · exact Or.inr (Or.inr (Or.inl h6.2.1))
        · exact Or.inr (Or.inr (Or.inr h15.2.1))
      have hq : (x+(a+1)/10)/10=x/10 := by
        rcases hapair with rfl|rfl <;>
          rcases hxrows with rfl|rfl|rfl|rfl <;> decide
      have hrev : exitCarry (a::x::E).reverse 0=(a+c)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,c]
      have hraw : phase8Prefix (a::x::E) 8=
          ((a+1)%10+(7+(a+c)/10))::
            ((x+(a+1)/10)%10+(a+c)%10)::phase8Residual E x := by
        simp only [phase8Prefix,hhi,hrev,digits,exitCarry,
          List.cons_append,List.zipWith_cons_cons,hq,phase8Residual,d]
      have hfactor : phase8Prefix (a::x::E) 8=
          11::b::phase8Residual E x := by
        simpa only [hfirst,hsecond] using hraw
      have hfull : phase8Residual E x=D++[16] := by
        have he := hmap
        rw [hfactor] at he
        have he' : 11::b::phase8Residual E x=11::b::(D++[16]) := by
          simpa only [List.cons_append] using he
        exact (List.cons.inj (List.cons.inj he').2).2
      have hEne : E≠[] := by
        intro hnil
        have hlen := congrArg List.length hfull
        rw [hnil] at hlen
        simp [phase8Residual,digits,exitCarry] at hlen
        exact hDne (List.length_eq_zero_iff.mp (by omega))
      exact ⟨a,x,E,hE,hEne,rfl,hapair,hfront,hq,hfull⟩

end PhaseTenTwoSevenSource

/-- The same A,T,D witnesses now carry the complete phase8 source. -/
theorem returning_phase10_two_seven_phase8_source
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R A T : List Nat) (z : Nat)
    (hrow10 : Q 10=R++[z,14])
    (htrace : PhaseTenTwoSevenCompleteSourceTrace Q R z A T) :
    PhaseTenTwoSevenCompleteSourceTrace Q R z A T ∧
      ∃ b D a x E, bounded D ∧ D≠[] ∧ Q 9=11::b::D ∧
        (b=4 ∨ b=9) ∧ exitCarry D.reverse 1=0 ∧
        exitCarry D ((b+1)/10)=1 ∧
        A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D ((b+1)/10) 1 ∧
        bounded E ∧ E≠[] ∧ Q 8=a::x::E ∧ (a=3 ∨ a=12) ∧
        PhaseTenTwoSevenSource.Phase8TwoSevenFront b x (exitCarry (x::E).reverse 0) ∧
        (x+(a+1)/10)/10=x/10 ∧
        PhaseTenTwoSevenSource.phase8Residual E x=D++[16] := by
  obtain ⟨hold,b,D,hD,hDne,h9word,hb,hDr,hDf,hAimage,hmap⟩ :=
    returning_phase10_two_seven_phase9_source Q h R A T z hrow10 htrace
  have h8 := (returning_phase8_nine_complete_prefix Q h).1
  obtain ⟨a,x,E,hE,hEne,h8word,ha,hfront,hq,hresidual⟩ :=
    PhaseTenTwoSevenSource.phase8_eleven_neutral_complete_source
      (Q 8) D b h8 hDne hb hmap
  exact ⟨hold,b,D,a,x,E,hD,hDne,h9word,hb,hDr,hDf,hAimage,
    hE,hEne,h8word,ha,hfront,hq,hresidual⟩

#print axioms PhaseTenTwoSevenSource.phase8_eleven_neutral_complete_source
#print axioms returning_phase10_two_seven_phase8_source
end UniformCapLeftTailDynamics
