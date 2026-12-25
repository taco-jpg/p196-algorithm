import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenEightComplete
import P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
import Lean.PrivateName

/-! The complete synthetic phase6 edge exposes the actual shifted word,
including its reverse-selected left pad and full terminal4.
The phase7 leading8 then pulls back through the same whole source. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseSixSevenComplete

macro "ffba_phase6_digit_preimage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
    `UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair))

def phase6Prefix (L : List Nat) : List Nat :=
  List.zipWith (·+·) (digits L 0++[2+exitCarry L 0])
    ((1+exitCarry L.reverse 0)::(digits L.reverse 0).reverse)

def phase6Residual (A : List Nat) (a : Nat) : List Nat :=
  List.zipWith (·+·) (digits A (a/10)++[2+exitCarry A (a/10)])
    ((a+exitCarry A.reverse 0)%10::(digits A.reverse 0).reverse)

/-- The full physical target collar is cancelled only after the actual
carry-selected left pad and both source collar coefficients are retained. -/
theorem phase6_four_complete_prefix
    (L Z : List Nat)
    (h : Accept (leftFrame (tableFrame 6) 0 2 4)
      (L++[2,2]) (Z++[4,4])) :
    phase6Prefix L=Z++[4] := by
  have hL : bounded L := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry L 0≤1 := exit_bound L 0 (by decide) hL
  have hr : exitCarry L.reverse 0≤1 :=
    exit_bound L.reverse 0 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
  have hq : (2+exitCarry L 0)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+exitCarry L 0)%10=2+exitCarry L 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : digits (L++[2,2]) 0=
      digits L 0++[2+exitCarry L 0,2] := by
    simp [digits_append,digits,hq,hm]
  have hhi : (digits (L++[2,2]).reverse 0).reverse=
      (digits L.reverse 0).reverse++[2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (L++[2,2]).reverse 0=exitCarry L.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 6).lowIn=0 := rfl
  have hH0 : (tableFrame 6).highLeft0=[1] := rfl
  have hH1 : (tableFrame 6).highLeft1=[2] := rfl
  have hR : (tableFrame 6).highRight0=[] := rfl
  have hTL : (tableFrame 6).targetLeft=[] := rfl
  have hTR : (tableFrame 6).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (L++[2,2]).reverse 0=0 then
        (tableFrame 6).highLeft0 else (tableFrame 6).highLeft1)=
      [1+exitCarry L.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry L.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry L.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (L++[2,2]) 0 0 [2]
      [1+exitCarry L.reverse 0] []=Z++[4,4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits L 0++[2+exitCarry L 0]).length=
      ((1+exitCarry L.reverse 0)::(digits L.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2,2]) (l₂' := [2,2]) hlen
  have hraw : window (L++[2,2]) 0 0 [2]
      [1+exitCarry L.reverse 0] []=phase6Prefix L++[4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase6Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase6Prefix L++[4,4]=(Z++[4])++[4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

/-- The existing digit-preimage theorem supplies7 or16. The residual is
the whole original A and retains the terminal4, with its actual inlet a/10. -/
theorem phase6_eight_complete_predecessor
    (L U : List Nat) (hL : bounded L) (hUne : U≠[])
    (hmap : phase6Prefix L=(8::U)++[4]) :
    ∃ a A, bounded A ∧ A≠[] ∧ L=a::A ∧ (a=7 ∨ a=16) ∧
      phase6Residual A a=U++[4] ∧
      exitCarry L 0=exitCarry A (a/10) ∧
      exitCarry L.reverse 0=(a+exitCarry A.reverse 0)/10 := by
  cases L with
  | nil =>
    have he := congrArg (fun W : List Nat => W.headD 0) hmap
    simp [phase6Prefix,digits,exitCarry] at he
  | cons a A =>
    have ha : a≤18 := hL a List.mem_cons_self
    have hA : bounded A := by
      intro x hx
      exact hL x (List.mem_cons_of_mem a hx)
    let c := exitCarry A.reverse 0
    have hc : c≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hrev : exitCarry (a::A).reverse 0=(a+c)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,c]
    have hhi : (digits (a::A).reverse 0).reverse=
        (a+c)%10::(digits A.reverse 0).reverse := by
      simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
        List.reverse_nil,List.nil_append,List.singleton_append,c]
    have hraw : phase6Prefix (a::A)=
        (a%10+(1+(a+c)/10))::phase6Residual A a := by
      simp only [phase6Prefix,hrev,hhi,digits,exitCarry,List.cons_append,
        List.zipWith_cons_cons,phase6Residual,c,Nat.add_zero]
    have hfirst : a%10+(1+(a+c)/10)=8 := by
      have he := congrArg (fun W : List Nat => W.headD 0) hmap
      simpa only [hraw,List.cons_append,List.headD_cons] using he
    have hfront : a=7 ∨ a=16 :=
      ffba_phase6_digit_preimage a c 7 ha hc (by decide) (Or.inl (by omega))
    have hfull : phase6Residual A a=U++[4] := by
      have he := hmap
      rw [hraw,hfirst] at he
      have he' : 8::phase6Residual A a=8::(U++[4]) := by
        simpa only [List.cons_append] using he
      exact (List.cons.inj he').2
    have hAne : A≠[] := by
      intro hnil
      have he := congrArg List.length hfull
      rw [hnil] at he
      simp only [phase6Residual,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.length_cons,List.length_nil,List.length_append,Nat.zero_add] at he
      exact hUne (List.length_eq_zero_iff.mp (by omega))
    exact ⟨a,A,hA,hAne,rfl,hfront,hfull,
      by simp only [exitCarry,Nat.add_zero],hrev⟩

end PhaseSixSevenComplete

/-- The complete phase6 predecessor and phase7/8 moving cut belong to
the same original returning Q. No separate return or border is selected. -/
theorem returning_phase6_seven_complete_cut
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ U a A, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
      exitCarry (Q 8) 1=0 ∧
      bounded A ∧ A≠[] ∧ Q 6=a::A ∧ (a=7 ∨ a=16) ∧
      PhaseSixSevenComplete.phase6Prefix (Q 6)=Q 7++[4] ∧
      PhaseSixSevenComplete.phase6Residual A a=U++[4] ∧
      exitCarry (Q 6) 0=exitCarry A (a/10) ∧
      exitCarry (Q 6).reverse 0=(a+exitCarry A.reverse 0)/10 := by
  obtain ⟨U,h7,hU,hUne,hUr,hUf,h8,h8f⟩ := returning_phase7_eight_complete_cut Q h
  have h6 := h 6 (by decide)
  change Accept (leftFrame (tableFrame 6) 0 2 4)
    (Q 6++[2,2]) (Q 7++[4,4]) at h6
  have hQ6 : bounded (Q 6) := by
    intro x hx
    exact h6.1 x (List.mem_append_left _ hx)
  have hmap := PhaseSixSevenComplete.phase6_four_complete_prefix (Q 6) (Q 7) h6
  have hmap' : PhaseSixSevenComplete.phase6Prefix (Q 6)=(8::U)++[4] := by
    simpa only [h7] using hmap
  obtain ⟨a,A,hA,hAne,h6word,hfront,hfull,hf,hr⟩ :=
    PhaseSixSevenComplete.phase6_eight_complete_predecessor
      (Q 6) U hQ6 hUne hmap'
  exact ⟨U,a,A,hU,hUne,h7,hUr,hUf,h8,h8f,
    hA,hAne,h6word,hfront,hmap,hfull,hf,hr⟩

#print axioms PhaseSixSevenComplete.phase6_four_complete_prefix
#print axioms PhaseSixSevenComplete.phase6_eight_complete_predecessor
#print axioms returning_phase6_seven_complete_cut
end UniformCapLeftTailDynamics
