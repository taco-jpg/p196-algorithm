import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyHeadExclusion

/-! Complete uniform phase51--53 maps.  The phase53 consumed coefficient
is the actual eighteen; the phase45 consumed-head rule is not imported. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseThirtyThreeTwelveCoupledTrace PhaseFiftyHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFiftyOneFiftyThreeComplete

def phase52Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
    ((2+exitCarry D.reverse 1)::(digits D.reverse 1).reverse)

/-- The actual unshifted phase51 frame fixes the forward outlet using
the complete 13/14 boundary coefficient, with no nonempty premise. -/
theorem phase51_sixteen_aligned (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 51) 1 7 14)
      (A++[16,16]) (Z++[14,14])) :
    exitCarry A 0=1 ∧ exitCarry A.reverse 1=0 ∧
      Z=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry A 0≤1 := exit_bound A 0 (by decide) hA
  have hcq : (16+exitCarry A 0)/10=1 := by omega
  have hcm : (16+exitCarry A 0)%10=6+exitCarry A 0 := by omega
  have hlo : digits (A++[16,16]) 0=digits A 0++[6+exitCarry A 0,7] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (A++[16,16]).reverse 1).reverse=
      (digits A.reverse 1).reverse++[7,7] := by
    simp [List.reverse_append,digits]
  have hr := phase51_sixteen_reverse_guard A Z h
  have hl : (tableFrame 51).lowIn=0 := rfl
  have hH0 : (tableFrame 51).highLeft0=[] := rfl
  have hH1 : (tableFrame 51).highLeft1=[] := rfl
  have hR : (tableFrame 51).highRight0.length=1 := rfl
  have hTL : (tableFrame 51).targetLeft=[] := rfl
  have hTR : (tableFrame 51).targetRight.length=1 := rfl
  have hwnd : window (A++[16,16]) 0 1 [7] [] [7]=Z++[14,14,14] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 0).length=(digits A.reverse 1).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [6+exitCarry A 0,7,7]) (l₂' := [7,7,7]) hlen
  have hsum : 6+exitCarry A 0+7=13+exitCarry A 0 := by omega
  have hraw : window (A++[16,16]) 0 1 [7] [] [7]=
      N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
        [13+exitCarry A 0,14,14] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil,
      List.zipWith_cons_cons,List.zipWith_nil_left,hsum,Nat.reduceAdd] using hj
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
        [13+exitCarry A 0])++[14,14]=(Z++[14])++[14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hh := List.append_cancel_right he
  have hf : exitCarry A 0=1 := by
    have hlast := congrArg (fun X : List Nat => X.getLastD 0) hh
    simp only [List.getLastD_concat] at hlast
    omega
  have hw : N152CarrySeparation.NeutralRunInverse.aligned A 0 1++[14]=
      Z++[14] := by
    simpa only [hf,Nat.reduceAdd] using hh
  exact ⟨hf,hr,(List.append_cancel_right hw).symm⟩

/-- The complete phase52 shifted map keeps the actual reverse inlet1
and its terminal10; no short input or output word is discarded. -/
theorem phase52_fourteen_prefix (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 52) 1 5 10)
      (D++[14,14]) (Z++[10,10])) :
    phase52Prefix D=Z++[10] := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 1≤1 :=
    exit_bound D.reverse 1 (by decide) (by simpa [bounded] using hD)
  have hcq : (14+exitCarry D 1)/10=1 := by omega
  have hcm : (14+exitCarry D 1)%10=4+exitCarry D 1 := by omega
  have hlo : digits (D++[14,14]) 1=
      digits D 1++[4+exitCarry D 1,5] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (D++[14,14]).reverse 1).reverse=
      (digits D.reverse 1).reverse++[5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[14,14]).reverse 1=exitCarry D.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 52).lowIn=1 := rfl
  have hH0 : (tableFrame 52).highLeft0=[2] := rfl
  have hH1 : (tableFrame 52).highLeft1=[3] := rfl
  have hR : (tableFrame 52).highRight0=[] := rfl
  have hTL : (tableFrame 52).targetLeft=[] := rfl
  have hTR : (tableFrame 52).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[14,14]).reverse 1=0 then
        (tableFrame 52).highLeft0 else (tableFrame 52).highLeft1)=
      [2+exitCarry D.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 1=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 1=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[14,14]) 1 1 [5]
      [2+exitCarry D.reverse 1] []=Z++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[4+exitCarry D 1]).length=
      ((2+exitCarry D.reverse 1)::(digits D.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,5]) (l₂' := [5,5]) hlen
  have hraw : window (D++[14,14]) 1 1 [5]
      [2+exitCarry D.reverse 1] []=phase52Prefix D++[10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase52Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase52Prefix D++[10,10]=(Z++[10])++[10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

/-- The actual phase53 frame consumes eighteen.  The full word forces
a leading nine and retains the genuine variable terminal1/2. -/
theorem phase53_ten_nine_source (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 53) 1 1 2)
      (A++[10,10]) (Z++[2,2])) :
    N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
      [1+exitCarry A 0]=18::Z ∧
    exitCarry A.reverse 1=0 ∧
    ∃ S : List Nat, A=9::S ∧ bounded S ∧ S≠[] ∧
      exitCarry S.reverse 1=0 ∧
      Z=N152CarrySeparation.NeutralRunInverse.aligned S 0 1++
        [1+exitCarry S 0] := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry A 0≤1 := exit_bound A 0 (by decide) hA
  have hcq : (10+exitCarry A 0)/10=1 := by omega
  have hcm : (10+exitCarry A 0)%10=exitCarry A 0 := by omega
  have hlo : digits (A++[10,10]) 0=digits A 0++[exitCarry A 0,1] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (A++[10,10]).reverse 1).reverse=
      (digits A.reverse 1).reverse++[1,1] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (A++[10,10]).reverse 1=exitCarry A.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 53).prefix0=true := rfl
  have hp1 : (tableFrame 53).prefix1=false := rfl
  have hg : (if exitCarry A.reverse 1=0 then true else false)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hAr : exitCarry A.reverse 1=0 := by
    by_cases hz : exitCarry A.reverse 1=0
    · exact hz
    · simp [hz] at hg
  have hl : (tableFrame 53).lowIn=0 := rfl
  have hH0 : (tableFrame 53).highLeft0=[] := rfl
  have hH1 : (tableFrame 53).highLeft1=[] := rfl
  have hR : (tableFrame 53).highRight0.length=1 := rfl
  have hTL : (tableFrame 53).targetLeft=[18] := rfl
  have hTR : (tableFrame 53).targetRight.length=0 := rfl
  have hwnd : window (A++[10,10]) 0 1 [1] [] [1]=
      (18::Z)++[2,2] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 0).length=(digits A.reverse 1).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [exitCarry A 0,1,1]) (l₂' := [1,1,1]) hlen
  have hsum : exitCarry A 0+1=1+exitCarry A 0 := by omega
  have hraw : window (A++[10,10]) 0 1 [1] [] [1]=
      N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
        [1+exitCarry A 0,2,2] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil,
      List.zipWith_cons_cons,List.zipWith_nil_left,hsum,Nat.reduceAdd] using hj
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
        [1+exitCarry A 0])++[2,2]=(18::Z)++[2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hmap := List.append_cancel_right he
  refine ⟨hmap,hAr,?_⟩
  cases A with
  | nil =>
    have hbad : (1:Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hAr
    exact False.elim (by omega)
  | cons a S =>
    have hS : bounded S := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    have hs : exitCarry S.reverse 1≤1 := exit_bound S.reverse 1 (by decide)
      (fun x hx => hS x (List.mem_reverse.mp hx))
    have hq : (a+exitCarry S.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hAr
    have hsumlt : a+exitCarry S.reverse 1<10 := by omega
    have ham : a%10=a := Nat.mod_eq_of_lt (by omega)
    have hsm : (a+exitCarry S.reverse 1)%10=a+exitCarry S.reverse 1 :=
      Nat.mod_eq_of_lt hsumlt
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    have hhead : a+(a+exitCarry S.reverse 1)=18 := by
      simpa only [aligned_cons,Nat.add_zero,ham,hsm,
        List.cons_append,List.headD_cons] using hh
    have ha9 : a=9 := by omega
    have hs0 : exitCarry S.reverse 1=0 := by omega
    have hSne : S≠[] := by
      intro hnil
      have hbad : (1:Nat)=0 := by
        simpa only [hnil,List.reverse_nil,exitCarry] using hs0
      omega
    have hclean :
        18::(N152CarrySeparation.NeutralRunInverse.aligned S 0 1++
          [1+exitCarry S 0])=18::Z := by
      simpa only [ha9,aligned_cons,hs0,exitCarry,Nat.add_zero,
        Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd,List.cons_append] using hmap
    exact ⟨S,congrArg (fun n : Nat => n::S) ha9,hS,hSne,hs0,
      ((List.cons.inj hclean).2).symm⟩

private theorem phase52_nine_scalar (d r : Nat)
    (hd : d≤18) (hr : r≤1)
    (he : 9=(d+1)%10+2+(d+r)/10) : d=6 ∨ d=15 := by
  by_cases hsmall : d<10
  · by_cases hnine : d=9
    · have hh : 9=2+(9+r)/10 := by
        simpa only [hnine,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using he
      exact False.elim (by omega)
    · have hd8 : d≤8 := by omega
      have hm : (d+1)%10=d+1 := Nat.mod_eq_of_lt (by omega)
      have hq : (d+r)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hm,hq] at he
      exact Or.inl (by omega)
  · have hlarge : 10≤d := by omega
    have hm : (d+1)%10=d-9 := by omega
    have hq : (d+r)/10=1 := by omega
    rw [hm,hq] at he
    exact Or.inr (by omega)

private theorem phase52_nine_source_heads (D S : List Nat)
    (hD : bounded D) (hmap : phase52Prefix D=(9::S)++[10]) :
    D.headD 0=6 ∨ D.headD 0=15 := by
  cases D with
  | nil =>
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    have hbad : (8:Nat)=9 := by
      simpa only [phase52Prefix,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.headD_cons,List.cons_append,Nat.reduceAdd] using hh
    exact False.elim (by omega)
  | cons d R =>
    have hd : d≤18 := hD d (by simp)
    have hR : bounded R := by
      intro x hx
      exact hD x (List.mem_cons_of_mem d hx)
    have hr : exitCarry R.reverse 1≤1 := exit_bound R.reverse 1 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    have he : 9=(d+1)%10+2+(d+exitCarry R.reverse 1)/10 := by
      simpa only [phase52Prefix,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,Nat.add_assoc] using hh.symm
    exact phase52_nine_scalar d (exitCarry R.reverse 1) hd hr he

def FiftyOneHeadRows (a c d : Nat) : Prop :=
  (a=3 ∧ c=0 ∧ d=6) ∨ (a=7 ∧ c=1 ∧ d=15)

private theorem aligned_six_fifteen_inverse (A D : List Nat)
    (hA : bounded A) (hAr : exitCarry A.reverse 1=0)
    (hword : D=N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
    (hD : D.headD 0=6 ∨ D.headD 0=15) :
    FiftyOneHeadRows (A.headD 0) (exitCarry A.tail.reverse 1) (D.headD 0) := by
  cases A with
  | nil =>
    have hDnil : D=[] := hword
    have hbad : (0:Nat)=6 ∨ 0=15 := by
      simpa only [hDnil] using hD
    exact False.elim (by omega)
  | cons a S =>
    have hS : bounded S := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    have hs : exitCarry S.reverse 1≤1 := exit_bound S.reverse 1 (by decide)
      (fun x hx => hS x (List.mem_reverse.mp hx))
    have hq : (a+exitCarry S.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hAr
    have hsumlt : a+exitCarry S.reverse 1<10 := by omega
    have ham : a%10=a := Nat.mod_eq_of_lt (by omega)
    have hsm : (a+exitCarry S.reverse 1)%10=a+exitCarry S.reverse 1 :=
      Nat.mod_eq_of_lt hsumlt
    have hh := congrArg (fun X : List Nat => X.headD 0)
      (hword.trans (aligned_cons a S 0 1))
    have hhead : D.headD 0=a+(a+exitCarry S.reverse 1) := by
      simpa only [Nat.add_zero,ham,hsm,List.headD_cons] using hh
    have hrows :
        (a=3 ∧ exitCarry S.reverse 1=0 ∧ D.headD 0=6) ∨
        (a=7 ∧ exitCarry S.reverse 1=1 ∧ D.headD 0=15) := by
      rcases hD with hd6 | hd15
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    simpa only [FiftyOneHeadRows,List.headD_cons,List.tail_cons] using hrows

abbrev ActualFiftyOneFiftyThreeEdges (Q : Nat → List Nat) : Prop :=
  Accept (leftFrame (tableFrame 51) 1 7 14)
    (Q 51++[16,16]) (Q 52++[14,14]) ∧
  Accept (leftFrame (tableFrame 52) 1 5 10)
    (Q 52++[14,14]) (Q 53++[10,10]) ∧
  Accept (leftFrame (tableFrame 53) 1 1 2)
    (Q 53++[10,10]) (Q 54++[2,2])

/-- All actual frame equations, both phase51 outlets, the whole phase52
terminal10 map, and the phase53 consumed18 boundary remain available. -/
abbrev FiftyOneFiftyThreeTrace (Q : Nat → List Nat) : Prop :=
  ActualFiftyOneFiftyThreeEdges Q ∧
  bounded (Q 51) ∧ bounded (Q 52) ∧ bounded (Q 53) ∧
  exitCarry (Q 51) 0=1 ∧ exitCarry (Q 51).reverse 1=0 ∧
  Q 52=N152CarrySeparation.NeutralRunInverse.aligned (Q 51) 0 1 ∧
  phase52Prefix (Q 52)=Q 53++[10] ∧
  N152CarrySeparation.NeutralRunInverse.aligned (Q 53) 0 1++
    [1+exitCarry (Q 53) 0]=18::Q 54 ∧
  exitCarry (Q 53).reverse 1=0 ∧
  FiftyOneHeadRows ((Q 51).headD 0)
    (exitCarry (Q 51).tail.reverse 1) ((Q 52).headD 0) ∧
  ∃ S : List Nat, Q 53=9::S ∧ bounded S ∧ S≠[] ∧
    exitCarry S.reverse 1=0 ∧
    Q 54=N152CarrySeparation.NeutralRunInverse.aligned S 0 1++
      [1+exitCarry S 0]

/-- The earlier complete trace is retained literally.  Every new word is
a word of the original Q; the only suffix witness is the actual Q53 tail. -/
theorem returning_phase51_fiftythree_complete
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FiftyOneFiftyThreeTrace Q := by
  have hkeep := returning_phase50_head_exclusions Q h
  have he51 := hkeep.2.1
  have he52 := h 52 (by decide)
  change Accept (leftFrame (tableFrame 52) 1 5 10)
    (Q 52++[14,14]) (Q 53++[10,10]) at he52
  have he53 := h 53 (by decide)
  change Accept (leftFrame (tableFrame 53) 1 1 2)
    (Q 53++[10,10]) (Q 54++[2,2]) at he53
  have h51 : bounded (Q 51) := by
    intro x hx
    exact he51.1 x (List.mem_append_left _ hx)
  have h52 : bounded (Q 52) := by
    intro x hx
    exact he52.1 x (List.mem_append_left _ hx)
  have h53 : bounded (Q 53) := by
    intro x hx
    exact he53.1 x (List.mem_append_left _ hx)
  have h51map := phase51_sixteen_aligned (Q 51) (Q 52) he51
  have h52map := phase52_fourteen_prefix (Q 52) (Q 53) he52
  obtain ⟨h53map,h53r,S,hSword,hS,hSne,hSr,h54word⟩ :=
    phase53_ten_nine_source (Q 53) (Q 54) he53
  have h52heads := phase52_nine_source_heads (Q 52) S h52
    (by simpa only [hSword] using h52map)
  have hrows := aligned_six_fifteen_inverse (Q 51) (Q 52)
    h51 h51map.2.1 h51map.2.2 h52heads
  refine ⟨hkeep.1,hkeep.2,?_⟩
  exact ⟨⟨he51,he52,he53⟩,h51,h52,h53,h51map.1,h51map.2.1,
    h51map.2.2,h52map,h53map,h53r,hrows,S,hSword,hS,hSne,hSr,h54word⟩

#print axioms phase51_sixteen_aligned
#print axioms phase52_fourteen_prefix
#print axioms phase53_ten_nine_source
#print axioms returning_phase51_fiftythree_complete
end PhaseFiftyOneFiftyThreeComplete
end UniformCapLeftTailDynamics
