import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOnePhaseNineSource
import P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
import Lean.PrivateName

/-! Complete B12 phase8 and phase7 predecessors.
The neutral second coefficient9 retains forward inlet1 after source12.
All residual images retain their terminal coefficient. -/
namespace UniformCapLeftTailDynamics.PhaseSevenTwelveOneSource
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseEightSixteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_b12_phase8_digit_preimage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
    `UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair))

def phase8Residual (E : List Nat) (k x : Nat) : List Nat :=
  List.zipWith (·+·) (digits E k++[8+exitCarry E k])
    ((x+exitCarry E.reverse 0)%10::(digits E.reverse 0).reverse)

abbrev PhaseEightTwelveOneFront (p b a x k c : Nat) : Prop :=
  (p=11 ∧ b=3 ∧
    ((a=3 ∧ x=0 ∧ k=0 ∧ c=0) ∨
     (a=12 ∧ x=0 ∧ k=0 ∧ c=0) ∨
     (a=12 ∧ x=9 ∧ k=1 ∧ c=1))) ∨
  (p=11 ∧ b=8 ∧ (a=3 ∨ a=12) ∧
    ((x=5 ∧ k=0 ∧ c=0) ∨ (x=14 ∧ k=1 ∧ c=1))) ∨
  (p=15 ∧ b=13 ∧ (a=7 ∨ a=16) ∧
    ((x=6 ∧ k=0 ∧ c=0) ∨ (x=15 ∧ k=1 ∧ c=1)))

abbrev FirstAlignedCell (a u c : Nat) : Prop :=
  (a=3 ∧ u=11 ∧ c=1) ∨ (a=12 ∧ u=16 ∧ c=0) ∨
  (a=7 ∧ u=13 ∧ c=1) ∨ (a=16 ∧ u=18 ∧ c=0)

abbrev SecondAlignedCell (x c v d l : Nat) : Prop :=
  (x=0 ∧ c=1 ∧ v=9 ∧ d=1 ∧ l=1) ∨
  (x=9 ∧ d=0 ∧
    ((c=0 ∧ v=4 ∧ l=0) ∨ (c=0 ∧ v=9 ∧ l=1) ∨
     (c=1 ∧ v=14 ∧ l=1))) ∨
  (x=5 ∧ v=2+10*c ∧ d=0 ∧ l=c) ∨
  (x=14 ∧ v=6+10*c ∧ d=1 ∧ l=c) ∨
  (x=6 ∧ v=2+10*c ∧ d=1 ∧ l=c) ∨
  (x=15 ∧ v=7+10*c ∧ d=0 ∧ l=c)

private theorem phase8_second_front
    (p b a x c d : Nat) (hx : x≤18) (hc : c≤1) (hd : d≤1)
    (hpb : (p=11 ∧ b=3) ∨ (p=11 ∧ b=8) ∨ (p=15 ∧ b=13))
    (ha : (p=11 ∧ (a=3 ∨ a=12)) ∨ (p=15 ∧ (a=7 ∨ a=16)))
    (hcarry : (x+d)/10=c)
    (hsecond : (x+(a+1)/10)%10+(a+c)%10=b) :
    PhaseEightTwelveOneFront p b a x ((x+(a+1)/10)/10) c := by
  have hc2 : c=0 ∨ c=1 := by omega
  rcases hpb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have ha2 : a=3 ∨ a=12 := by
      rcases ha with h|h
      · exact h.2
      · omega
    rcases ha2 with rfl|rfl <;> rcases hc2 with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Nat.add_zero,Nat.zero_add] at hsecond
    · have hx0 : x=0 := by omega
      subst x
      decide
    · omega
    · have hx0 : x=0 := by omega
      subst x
      decide
    · have hx9 : x=9 := by omega
      subst x
      decide
  · have ha2 : a=3 ∨ a=12 := by
      rcases ha with h|h
      · exact h.2
      · omega
    rcases ha2 with rfl|rfl <;> rcases hc2 with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Nat.add_zero,Nat.zero_add] at hsecond
    · have hx5 : x=5 := by omega
      subst x
      decide
    · have hx14 : x=14 := by omega
      subst x
      decide
    · have hx5 : x=5 := by omega
      subst x
      decide
    · have hx14 : x=14 := by omega
      subst x
      decide
  · have ha2 : a=7 ∨ a=16 := by
      rcases ha with h|h
      · omega
      · exact h.2
    rcases ha2 with rfl|rfl <;> rcases hc2 with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Nat.add_zero,Nat.zero_add] at hsecond
    · have hx6 : x=6 := by omega
      subst x
      decide
    · have hx15 : x=15 := by omega
      subst x
      decide
    · have hx6 : x=6 := by omega
      subst x
      decide
    · have hx15 : x=15 := by omega
      subst x
      decide

/-- The true phase8 low inlet is explicit, including the12,9 wrap. -/
theorem phase8_three_fronts_complete_source
    (W D : List Nat) (p b : Nat) (hW : bounded W) (hDne : D≠[])
    (hpb : (p=11 ∧ b=3) ∨ (p=11 ∧ b=8) ∨ (p=15 ∧ b=13))
    (hmap : phase8Prefix W 8=(p::b::D)++[16]) :
    ∃ a x E k, bounded E ∧ E≠[] ∧ W=a::x::E ∧
      k=(x+(a+1)/10)/10 ∧
      PhaseEightTwelveOneFront p b a x k (exitCarry (x::E).reverse 0) ∧
      phase8Residual E k x=D++[16] ∧
      (x=9 → exitCarry E.reverse 0=1) := by
  have hh : (phase8Prefix W 8).headD 0=p := by
    simp only [hmap,List.cons_append,List.headD_cons]
  have hs : (phase8Prefix W 8).tail.headD 0=b := by
    simp only [hmap,List.cons_append,List.tail_cons,List.headD_cons]
  cases W with
  | nil =>
    have hlen := congrArg List.length hmap
    simp [phase8Prefix,digits,exitCarry] at hlen <;> omega
  | cons a C =>
    have ha : a≤18 := hW a List.mem_cons_self
    have hC : bounded C := by
      intro y hy
      exact hW y (List.mem_cons_of_mem a hy)
    let c := exitCarry C.reverse 0
    have hc : c≤1 := exit_bound C.reverse 0 (by decide)
      (fun y hy => hC y (List.mem_reverse.mp hy))
    have hfirst : (a+1)%10+(7+(a+c)/10)=p := by
      have he := hh
      simp only [phase8Prefix,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,List.reverse_cons,exit_append,exitCarry,c] at he
      exact he
    have hapair : (p=11 ∧ (a=3 ∨ a=12)) ∨ (p=15 ∧ (a=7 ∨ a=16)) := by
      have hp : p=11 ∨ p=15 := by
        rcases hpb with h|h|h <;> omega
      rcases hp with hp|hp
      · refine Or.inl ⟨hp,?_⟩
        exact ffba_b12_phase8_digit_preimage a c 3 ha hc (by decide)
          (Or.inr (by omega))
      · refine Or.inr ⟨hp,?_⟩
        exact ffba_b12_phase8_digit_preimage a c 7 ha hc (by decide)
          (Or.inr (by omega))
    cases C with
    | nil =>
      have hlen := congrArg List.length hmap
      simp [phase8Prefix,digits,exitCarry] at hlen <;> omega
    | cons x E =>
      have hx : x≤18 := hC x List.mem_cons_self
      have hE : bounded E := by
        intro y hy
        exact hC y (List.mem_cons_of_mem x hy)
      let d := exitCarry E.reverse 0
      have hd : d≤1 := exit_bound E.reverse 0 (by decide)
        (fun y hy => hE y (List.mem_reverse.mp hy))
      have hcarry : (x+d)/10=c := by
        simp only [c,d,List.reverse_cons,exit_append,exitCarry]
      have hhi : (digits (a::x::E).reverse 0).reverse=
          (a+c)%10::(x+d)%10::(digits E.reverse 0).reverse := by
        simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
          List.reverse_nil,List.nil_append,List.singleton_append,c,d]
      have hsecond : (x+(a+1)/10)%10+(a+c)%10=b := by
        have he := hs
        simp only [phase8Prefix,hhi,digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons] at he
        exact he
      let k := (x+(a+1)/10)/10
      have hfront : PhaseEightTwelveOneFront p b a x k c :=
        phase8_second_front p b a x c d hx hc hd hpb hapair hcarry hsecond
      have hrev : exitCarry (a::x::E).reverse 0=(a+c)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,c]
      have hraw : phase8Prefix (a::x::E) 8=
          ((a+1)%10+(7+(a+c)/10))::
            ((x+(a+1)/10)%10+(a+c)%10)::phase8Residual E k x := by
        simp only [phase8Prefix,hhi,hrev,digits,exitCarry,List.cons_append,
          List.zipWith_cons_cons,phase8Residual,k,d]
      have hfactor : phase8Prefix (a::x::E) 8=p::b::phase8Residual E k x := by
        simpa only [hfirst,hsecond] using hraw
      have hfull : phase8Residual E k x=D++[16] := by
        have he := hmap
        rw [hfactor] at he
        have he' : p::b::phase8Residual E k x=p::b::(D++[16]) := by
          simpa only [List.cons_append] using he
        exact (List.cons.inj (List.cons.inj he').2).2
      have hEne : E≠[] := by
        intro hnil
        have hlen := congrArg List.length hfull
        rw [hnil] at hlen
        simp only [phase8Residual,digits,exitCarry,List.nil_append,List.reverse_nil,
          List.zipWith_cons_cons,List.zipWith_nil_left,List.length_cons,
          List.length_nil,List.length_append,Nat.zero_add] at hlen
        exact hDne (List.length_eq_zero_iff.mp (by omega))
      have hneutral : x=9 → exitCarry E.reverse 0=1 := by
        intro hx9
        have hc1 : c=1 := by
          rcases hfront with h|h|h
          · rcases h.2.2 with h|h|h <;> omega
          · rcases h.2.2.2 with h|h <;> omega
          · rcases h.2.2.2 with h|h <;> omega
        have hd1 : d=1 := by omega
        exact hd1
      exact ⟨a,x,E,k,hE,hEne,rfl,rfl,hfront,hfull,hneutral⟩

private theorem first_aligned_cell
    (a u c : Nat) (hu : u≤18) (hc : c≤1)
    (ha : a=3 ∨ a=12 ∨ a=7 ∨ a=16)
    (hout : (u+c)/10=1)
    (hcell : (u+0)%10+(u+c)%10=a) :
    FirstAlignedCell a u c := by
  rcases ha with rfl|rfl|rfl|rfl
  · obtain ⟨huEq,hcEq⟩ := nonnine_cell_unique u 11 0 c 1
      hu (by decide) (by decide) hc (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell) (by omega)
    exact Or.inl ⟨rfl,huEq,hcEq⟩
  · obtain ⟨huEq,hcEq⟩ := nonnine_cell_unique u 16 0 c 0
      hu (by decide) (by decide) hc (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell) (by omega)
    exact Or.inr (Or.inl ⟨rfl,huEq,hcEq⟩)
  · obtain ⟨huEq,hcEq⟩ := nonnine_cell_unique u 13 0 c 1
      hu (by decide) (by decide) hc (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell) (by omega)
    exact Or.inr (Or.inr (Or.inl ⟨rfl,huEq,hcEq⟩))
  · obtain ⟨huEq,hcEq⟩ := nonnine_cell_unique u 18 0 c 0
      hu (by decide) (by decide) hc (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcell) (by omega)
    exact Or.inr (Or.inr (Or.inr ⟨rfl,huEq,hcEq⟩))

private theorem second_aligned_cell
    (x c v d : Nat) (hv : v≤18) (hc : c≤1) (hd : d≤1)
    (hx : x=0 ∨ x=9 ∨ x=5 ∨ x=14 ∨ x=6 ∨ x=15)
    (hout : (v+d)/10=c)
    (hcell : (v+1)%10+(v+d)%10=x) :
    SecondAlignedCell x c v d ((v+1)/10) := by
  have hc2 : c=0 ∨ c=1 := by omega
  have hd2 : d=0 ∨ d=1 := by omega
  by_cases hvnine : v=9
  · subst v
    rcases hd2 with hd0|hd1
    · have hc0 : c=0 := by
        simpa only [hd0,Nat.reduceAdd,Nat.reduceDiv] using hout.symm
      have hx9 : x=9 := by
        simpa only [hd0,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hcell.symm
      rw [hx9,hc0,hd0]
      decide
    · have hc1 : c=1 := by
        simpa only [hd1,Nat.reduceAdd,Nat.reduceDiv] using hout.symm
      have hx0 : x=0 := by
        simpa only [hd1,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hcell.symm
      rw [hx0,hc1,hd1]
      decide
  · have hq : (v+1)/10=c := by
      by_cases hlo : v<9
      · have hq1 : (v+1)/10=0 := Nat.div_eq_of_lt (by omega)
        have hq2 : (v+d)/10=0 := Nat.div_eq_of_lt (by omega)
        omega
      · have hvl : 10≤v := by omega
        omega
    have hm1 := Nat.mod_add_div (v+1) 10
    have hm2 := Nat.mod_add_div (v+d) 10
    rw [hq] at hm1
    rw [hout] at hm2
    have hlinear : 2*v+1+d=x+20*c := by omega
    rcases hx with hx0|hx9|hx5|hx14|hx6|hx15
    · have hv9 : v=9 := by omega
      exact False.elim (hvnine hv9)
    · have hd0 : d=0 := by omega
      have hvform : v=4+10*c := by omega
      rcases hc2 with hc0|hc1
      · have hv4 : v=4 := by omega
        exact Or.inr (Or.inl ⟨hx9,hd0,Or.inl ⟨hc0,hv4,hq.trans hc0⟩⟩)
      · have hv14 : v=14 := by omega
        exact Or.inr (Or.inl ⟨hx9,hd0,Or.inr (Or.inr ⟨hc1,hv14,hq.trans hc1⟩)⟩)
    · have hvform : v=2+10*c := by omega
      have hd0 : d=0 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hx5,hvform,hd0,hq⟩))
    · have hvform : v=6+10*c := by omega
      have hd1 : d=1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx14,hvform,hd1,hq⟩)))
    · have hvform : v=2+10*c := by omega
      have hd1 : d=1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx6,hvform,hd1,hq⟩))))
    · have hvform : v=7+10*c := by omega
      have hd0 : d=0 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx15,hvform,hd0,hq⟩))))


/-- Two actual phase7 cells, sharing the same reverse-tail carry.
The neutral9 case keeps its distinct forward inlet after source4 or9. -/
theorem aligned_phase7_two_fronts
    (U E : List Nat) (a x : Nat)
    (hU : bounded U) (hUr : exitCarry U.reverse 0=1)
    (hUf : exitCarry U 0=0) (hEne : E≠[])
    (ha : a=3 ∨ a=12 ∨ a=7 ∨ a=16)
    (hx : x=0 ∨ x=9 ∨ x=5 ∨ x=14 ∨ x=6 ∨ x=15)
    (himage : N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8]=
      a::x::E) :
    ∃ u v F l, bounded F ∧ U=u::v::F ∧ l=(v+1)/10 ∧
      FirstAlignedCell a u (exitCarry (v::F).reverse 0) ∧
      SecondAlignedCell x (exitCarry (v::F).reverse 0) v
        (exitCarry F.reverse 0) l ∧
      exitCarry F l=0 ∧
      E=N152CarrySeparation.NeutralRunInverse.aligned F l 0++[8] := by
  cases U with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits] at himage
  | cons u C =>
    have hu : u≤18 := hU u List.mem_cons_self
    have hC : bounded C := by
      intro y hy
      exact hU y (List.mem_cons_of_mem u hy)
    let c := exitCarry C.reverse 0
    have hc : c≤1 := exit_bound C.reverse 0 (by decide)
      (fun y hy => hC y (List.mem_reverse.mp hy))
    have hout : (u+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hUr
    have hcell : (u+0)%10+(u+c)%10=a := by
      have he := congrArg (fun W : List Nat => W.headD 0) himage
      simpa only [aligned_cons,List.cons_append,List.headD_cons,c] using he
    have hfirst := first_aligned_cell a u c hu hc ha hout hcell
    have huq : (u+0)/10=1 := by
      rcases hfirst with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> decide
    cases C with
    | nil =>
      have he := congrArg (fun W : List Nat => W.tail.tail) himage
      have hnil : ([] : List Nat)=E := by
        simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits] using he
      exact (hEne hnil.symm).elim
    | cons v F =>
      have hv : v≤18 := hC v List.mem_cons_self
      have hF : bounded F := by
        intro y hy
        exact hC y (List.mem_cons_of_mem v hy)
      let d := exitCarry F.reverse 0
      have hd : d≤1 := exit_bound F.reverse 0 (by decide)
        (fun y hy => hF y (List.mem_reverse.mp hy))
      have hcarry : (v+d)/10=c := by
        simp only [c,d,List.reverse_cons,exit_append,exitCarry]
      have hsecond : (v+1)%10+(v+d)%10=x := by
        have he := congrArg (fun W : List Nat => W.tail.headD 0) himage
        simpa only [aligned_cons,huq,List.cons_append,List.tail_cons,
          List.headD_cons,d] using he
      have hsecondState := second_aligned_cell x c v d hv hc hd hx hcarry hsecond
      have hFf : exitCarry F ((v+1)/10)=0 := by
        simpa only [exitCarry,huq] using hUf
      have hrest :
          E=N152CarrySeparation.NeutralRunInverse.aligned F ((v+1)/10) 0++[8] := by
        have he := congrArg (fun W : List Nat => W.tail.tail) himage
        have he' :
            N152CarrySeparation.NeutralRunInverse.aligned F ((v+1)/10) 0++[8]=E := by
          simpa only [aligned_cons,huq,List.cons_append,List.tail_cons] using he
        exact he'.symm
      exact ⟨u,v,F,(v+1)/10,hF,rfl,rfl,hfirst,hsecondState,hFf,hrest⟩

#print axioms phase8_three_fronts_complete_source
#print axioms aligned_phase7_two_fronts
end UniformCapLeftTailDynamics.PhaseSevenTwelveOneSource
