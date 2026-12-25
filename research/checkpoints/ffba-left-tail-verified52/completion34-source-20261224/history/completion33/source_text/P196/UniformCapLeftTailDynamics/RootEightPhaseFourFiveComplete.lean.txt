import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveSixComplete
import P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
import Lean.PrivateName

/-! The complete phase4 shifted word retains its actual reverse inlet1,
carry-selected left pad, both14 collars and terminal10. The phase5
leading3-or7 is pulled back through the same original word. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFourFiveComplete

macro "ffba_phase4_digit_preimage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
    `UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair))

def phase4Prefix (L : List Nat) : List Nat :=
  List.zipWith (·+·) (digits L 0++[4+exitCarry L 0])
    ((1+exitCarry L.reverse 1)::(digits L.reverse 1).reverse)

def phase4Residual (A : List Nat) (a : Nat) : List Nat :=
  List.zipWith (·+·) (digits A (a/10)++[4+exitCarry A (a/10)])
    ((a+exitCarry A.reverse 1)%10::(digits A.reverse 1).reverse)

/-- The full physical target collar is cancelled only after the actual
carry-selected left pad and both source collar coefficients are retained. -/
theorem phase4_ten_complete_prefix
    (L Z : List Nat)
    (h : Accept (leftFrame (tableFrame 4) 1 5 10)
      (L++[14,14]) (Z++[10,10])) :
    phase4Prefix L=Z++[10] := by
  have hL : bounded L := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry L 0≤1 := exit_bound L 0 (by decide) hL
  have hr : exitCarry L.reverse 1≤1 :=
    exit_bound L.reverse 1 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
  have hq : (14+exitCarry L 0)/10=1 := by omega
  have hm : (14+exitCarry L 0)%10=4+exitCarry L 0 := by omega
  have hlo : digits (L++[14,14]) 0=
      digits L 0++[4+exitCarry L 0,5] := by
    simp [digits_append,digits,hq,hm]
  have hhi : (digits (L++[14,14]).reverse 1).reverse=
      (digits L.reverse 1).reverse++[5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (L++[14,14]).reverse 1=exitCarry L.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 4).lowIn=0 := rfl
  have hH0 : (tableFrame 4).highLeft0=[1] := rfl
  have hH1 : (tableFrame 4).highLeft1=[2] := rfl
  have hR : (tableFrame 4).highRight0=[] := rfl
  have hTL : (tableFrame 4).targetLeft=[] := rfl
  have hTR : (tableFrame 4).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (L++[14,14]).reverse 1=0 then
        (tableFrame 4).highLeft0 else (tableFrame 4).highLeft1)=
      [1+exitCarry L.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry L.reverse 1=0
    · simp [hz,hH0]
    · have he : exitCarry L.reverse 1=1 := by omega
      simp [he,hH1]
  have hwnd : window (L++[14,14]) 0 1 [5]
      [1+exitCarry L.reverse 1] []=Z++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits L 0++[4+exitCarry L 0]).length=
      ((1+exitCarry L.reverse 1)::(digits L.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,5]) (l₂' := [5,5]) hlen
  have hraw : window (L++[14,14]) 0 1 [5]
      [1+exitCarry L.reverse 1] []=phase4Prefix L++[10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase4Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase4Prefix L++[10,10]=(Z++[10])++[10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

/-- The same physical leading3 or7 has respectively the two source values
2/11 or6/15. The actual remaining word and both exits are retained. -/
theorem phase4_three_seven_complete_predecessor
    (L B : List Nat) (b : Nat) (hL : bounded L) (hBne : B≠[])
    (hb : b=3 ∨ b=7)
    (hmap : phase4Prefix L=(b::B)++[10]) :
    ∃ v C, bounded C ∧ C≠[] ∧ L=v::C ∧
      ((b=3 ∧ (v=2 ∨ v=11)) ∨ (b=7 ∧ (v=6 ∨ v=15))) ∧
      phase4Residual C v=B++[10] ∧
      exitCarry L 0=exitCarry C (v/10) ∧
      exitCarry L.reverse 1=(v+exitCarry C.reverse 1)/10 := by
  cases L with
  | nil =>
    have he := congrArg (fun W : List Nat => W.headD 0) hmap
    simp only [phase4Prefix,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.cons_append,List.headD_cons,Nat.reduceAdd] at he
    rcases hb with rfl|rfl <;> omega
  | cons v C =>
    have hv : v≤18 := hL v List.mem_cons_self
    have hC : bounded C := by
      intro x hx
      exact hL x (List.mem_cons_of_mem v hx)
    let c := exitCarry C.reverse 1
    have hc : c≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hrev : exitCarry (v::C).reverse 1=(v+c)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,c]
    have hhi : (digits (v::C).reverse 1).reverse=
        (v+c)%10::(digits C.reverse 1).reverse := by
      simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
        List.reverse_nil,List.nil_append,List.singleton_append,c]
    have hraw : phase4Prefix (v::C)=
        (v%10+(1+(v+c)/10))::phase4Residual C v := by
      simp only [phase4Prefix,hrev,hhi,digits,exitCarry,List.cons_append,
        List.zipWith_cons_cons,phase4Residual,c,Nat.add_zero]
    have hfirst : v%10+(1+(v+c)/10)=b := by
      have he := congrArg (fun W : List Nat => W.headD 0) hmap
      simpa only [hraw,List.cons_append,List.headD_cons] using he
    have hfront :
        (b=3 ∧ (v=2 ∨ v=11)) ∨ (b=7 ∧ (v=6 ∨ v=15)) := by
      rcases hb with rfl|rfl
      · have hv2 : v=2 ∨ v=11 :=
          ffba_phase4_digit_preimage v c 2 hv hc (by decide)
            (Or.inl (by omega))
        exact Or.inl ⟨rfl,hv2⟩
      · have hv6 : v=6 ∨ v=15 :=
          ffba_phase4_digit_preimage v c 6 hv hc (by decide)
            (Or.inl (by omega))
        exact Or.inr ⟨rfl,hv6⟩
    have hfull : phase4Residual C v=B++[10] := by
      have he := hmap
      rw [hraw,hfirst] at he
      have he' : b::phase4Residual C v=b::(B++[10]) := by
        simpa only [List.cons_append] using he
      exact (List.cons.inj he').2
    have hCne : C≠[] := by
      intro hnil
      have he := congrArg List.length hfull
      rw [hnil] at he
      simp only [phase4Residual,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.length_cons,List.length_nil,List.length_append,Nat.zero_add] at he
      exact hBne (List.length_eq_zero_iff.mp (by omega))
    exact ⟨v,C,hC,hCne,rfl,hfront,hfull,
      by simp only [exitCarry,Nat.add_zero],hrev⟩

end PhaseFourFiveComplete

/-- The complete early words stay on the original Q with the same U,A,B.
The new C is the actual remaining word of Q4. -/
theorem returning_phase4_five_six_seven_complete_cut
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ U a A b B v C, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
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
      exitCarry (Q 4).reverse 1=(v+exitCarry C.reverse 1)/10 := by
  obtain ⟨U,a,A,b,B,hU,hUne,h7,hUr,hUf,h8,h8f,
      hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
      hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest⟩ :=
    returning_phase5_six_seven_complete_cut Q h
  have h4 := h 4 (by decide)
  change Accept (leftFrame (tableFrame 4) 1 5 10)
    (Q 4++[14,14]) (Q 5++[10,10]) at h4
  have hQ4 : bounded (Q 4) := by
    intro x hx
    exact h4.1 x (List.mem_append_left _ hx)
  have hmap4 := PhaseFourFiveComplete.phase4_ten_complete_prefix (Q 4) (Q 5) h4
  have hb : b=3 ∨ b=7 := by
    rcases hfront5 with he|he
    · exact Or.inl he.2.1
    · exact Or.inr he.2.1
  have hmap4' : PhaseFourFiveComplete.phase4Prefix (Q 4)=(b::B)++[10] := by
    simpa only [h5word] using hmap4
  obtain ⟨v,C,hC,hCne,h4word,hfront4,hfull4,h4f,h4r⟩ :=
    PhaseFourFiveComplete.phase4_three_seven_complete_predecessor
      (Q 4) B b hQ4 hBne hb hmap4'
  exact ⟨U,a,A,b,B,v,C,hU,hUne,h7,hUr,hUf,h8,h8f,
    hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
    hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,
    hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r⟩

#print axioms PhaseFourFiveComplete.phase4_ten_complete_prefix
#print axioms PhaseFourFiveComplete.phase4_three_seven_complete_predecessor
#print axioms returning_phase4_five_six_seven_complete_cut
end UniformCapLeftTailDynamics
