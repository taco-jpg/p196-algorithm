import P196.UniformCapGluing.RightPhaseSeventyOneFourthOneTripleOneFifth

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original71 low projection removes the retained fifth72=18
alternative of the triple-one strip. It forces fifth71=9 or14,
actual drop-five exit71=1, fifth72=9 and drop-five exit72=0.
The complete original71/72 residual words and the original71 forward
terminal are retained. No full fourth-one exclusion is claimed.
Seven exact supports receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSeventyOneFourthOneTripleOnePredecessor
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightLowJointProjection N76RightLowPairProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem actual_low_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    lowJointValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=
      (coeff Z n,coeff Z (n+1)) := by
  obtain ⟨hu,hv⟩ := accepted_aligned_pair f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at hu
  apply Prod.ext
  · exact hu
  · exact hv

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem padded_five_bound
    (u : Nat) (V : List Nat) (hw : 5≤V.length) :
    6<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem fifth_exit (V : List Nat) (hv : 5≤V.length) (hi : Nat) :
    exitCarry (V.drop 4).reverse hi=
      (coeff V 4+exitCarry (V.drop 5).reverse hi)/10 := by
  have tail : V.drop 4=coeff V 4::V.drop 5 := by
    rw [split_five V hv]
    rfl
  rw [tail,reverse_exit]

private theorem snoc_prefix_eq (A B : List Nat) (a b : Nat)
    (h : A++[a]=B++[b]) : A=B := by
  have hr : a::A.reverse=b::B.reverse := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append] using congrArg List.reverse h
  have ht := congrArg List.reverse (List.cons.inj hr).2
  simpa only [List.reverse_reverse] using ht

private theorem fifth_predecessor_cases (f g y : Nat)
    (bf : f≤18) (bg : g≤1)
    (carry : (f+g)/10=1)
    (output : f%10+(f+g)%10=y)
    (selected : y=9 ∨ y=18) :
    (f=9 ∨ f=14) ∧ g=1 ∧ y=9 := by
  have first_balance := Nat.mod_add_div f 10
  have second_balance := Nat.mod_add_div (f+g) 10
  have quotient : f/10=0 ∨ f/10=1 := by omega
  rcases quotient with hq|hq
  all_goals
    simp only [hq,carry,Nat.mul_zero,Nat.mul_one,Nat.add_zero,
      Nat.zero_add] at first_balance second_balance
  all_goals rcases selected with hy|hy <;> omega

private theorem snoc_last_eq (A B : List Nat) (a b : Nat)
    (h : A++[a]=B++[b]) : a=b := by
  have hr : a::A.reverse=b::B.reverse := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append] using congrArg List.reverse h
  exact (List.cons.inj hr).1

private theorem phase72_drop_seven (B : List Nat) (L b : Nat)
    (hB : exitCarry B.reverse 1=0) :
    (window (2::2::2::6::15::4::9::B) 0 1 [L] [b] []).drop 7=
      window B 0 1 [L] [9] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hB]

theorem right228_phase71_fourth_one_triple_one_complete_predecessor
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a71 : coeff (R 71) 0=10) (b71 : coeff (R 71) 1=12)
    (c71 : coeff (R 71) 2=17) (d71 : coeff (R 71) 3=1)
    (oneE71 : exitCarry ((R 71).drop 4).reverse (tableFrame 71).highIn=1)
    (oneE73 : exitCarry ((R 73).drop 4).reverse (tableFrame 73).highIn=1)
    (oneE75 : exitCarry ((R 75).drop 4).reverse (tableFrame 75).highIn=1) :
    let f := coeff (R 71) 4
    let A := (R 71).drop 5
    let B := (R 72).drop 5
    let C := (R 73).drop 5
    (∀ p : Fin 228,5≤(R p).length) ∧
      (f=9 ∨ f=14) ∧ exitCarry A.reverse 0=1 ∧
      coeff (R 72) 4=9 ∧ exitCarry B.reverse 1=0 ∧
      exitCarry ((R 72).drop 4).reverse (tableFrame 72).highIn=0 ∧
      B=aligned A (f/10) 0 ∧ exitCarry A (f/10)=0 ∧
      window B 0 1 [if exitCarry B 0=0 then 0 else 1] [9] []=
        C++[5] := by
  let F := fun t : Nat => coeff (R t) 4
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let A : List Nat := (R 71).drop 5
  let B : List Nat := (R 72).drop 5
  let C : List Nat := (R 73).drop 5
  change E 71=1 at oneE71
  obtain ⟨hw5,_,_,_,_,_,pullback,_⟩ :=
    N76RightPhaseSeventyOneFourthOneTripleOneFifth.right228_phase71_fourth_one_triple_one_fifth_refinement
      R h hw a71 b71 c71 d71 oneE71 oneE73 oneE75
  change (F 72=9 ∧ G 72=0 ∧ E 72=0) ∨ (F 72=18 ∧ E 72=1) at pullback
  have selected : F 72=9 ∨ F 72=18 := by
    rcases pullback with nine|eighteen
    · exact Or.inl nine.1
    · exact Or.inr eighteen.1
  have row71 := split_five (R 71) (hw5 (71 : Fin 228))
  rw [a71,b71,c71,d71] at row71
  change R 71=10::12::17::1::F 71::A at row71
  have member71 : F 71∈R 71 := by rw [row71]; simp
  have bound71 : F 71≤18 := (h 71 (by decide)).1 (F 71) (by simp [member71])
  have carry71 : E 71=(F 71+G 71)/10 :=
    fifth_exit (R 71) (hw5 (71 : Fin 228)) (tableFrame 71).highIn
  have actual_carry : (F 71+G 71)/10=1 := carry71.symm.trans oneE71
  have g71bound : G 71≤1 := actual_suffix_bound R h (71 : Fin 228) 5
  have edge71 := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71
  rw [row71] at edge71
  have fifth72 := congrArg Prod.snd
    (actual_low_value (tableFrame 71) [10,10,10,12,17]
      A ([2,2]++R 72) 1 (F 71) 1 1 2 5 rfl rfl
      (padded_five_bound 2 (R 72) (hw5 (72 : Fin 228))) edge71)
  change F 71%10+(F 71+G 71)%10=F 72 at fifth72
  obtain ⟨f71cases,g71one,f72nine⟩ :=
    fifth_predecessor_cases (F 71) (G 71) (F 72)
      bound71 g71bound actual_carry fifth72 selected
  have zeros72 : G 72=0 ∧ E 72=0 := by
    rcases pullback with nine|eighteen
    · exact nine.2
    · have incompatible : F 72=18 := eighteen.1
      omega
  have source_exit : exitCarry A.reverse 0=1 := g71one
  have target_exit : exitCarry B.reverse 1=0 := zeros72.1
  let L71 : Nat :=
    if exitCarry (10::10::10::12::17::1::F 71::A) 1=0 then 5 else 6
  have whole71 :
      window (10::10::10::12::17::1::F 71::A) 1 0 [L71] [] [5]=
        ([2,2]++R 72)++[10] := by
    have whole := edge71.2.2.1
    change window (10::10::10::12::17::1::F 71::A) 1 0
      (if exitCarry (10::10::10::12::17::1::F 71::A) 1=0 then [5] else [6])
      (if exitCarry (10::10::10::12::17::1::F 71::A).reverse 0=0 then [] else [])
      (if exitCarry (10::10::10::12::17::1::F 71::A) 1=0 then [5] else [5])=
        []++([2,2]++R 72)++[10] at whole
    by_cases hl : exitCarry (10::10::10::12::17::1::F 71::A) 1=0 <;>
      by_cases hg : exitCarry (10::10::10::12::17::1::F 71::A).reverse 0=0
    all_goals simpa only [L71,hl,hg,if_pos,if_neg,List.nil_append] using whole
  rw [odd_window] at whole71
  change aligned ([10,10,10,12,17,1,F 71]++A) 1 0++[L71+5]=
    ([2,2]++R 72)++[10] at whole71
  rw [aligned_append,source_exit] at whole71
  have left_prefix :
      aligned [10,10,10,12,17,1,F 71] 1 1=[2,2,2,6,15,4,9] := by
    rcases f71cases with nine|fourteen
    · rw [nine]
      rfl
    · rw [fourteen]
      rfl
  rw [left_prefix] at whole71
  change ([2,2,2,6,15,4,9]++aligned A (F 71/10) 0)++[L71+5]=
    ([2,2]++R 72)++[10] at whole71
  have first72 := snoc_prefix_eq
    ([2,2,2,6,15,4,9]++aligned A (F 71/10) 0) ([2,2]++R 72)
    (L71+5) 10 whole71
  have last71 := snoc_last_eq
    ([2,2,2,6,15,4,9]++aligned A (F 71/10) 0) ([2,2]++R 72)
    (L71+5) 10 whole71
  have row72 : R 72=2::6::15::4::9::aligned A (F 71/10) 0 :=
    ((List.cons.inj (List.cons.inj first72).2).2).symm
  have B_eq : B=aligned A (F 71/10) 0 := by
    simp only [B,row72,List.drop_succ_cons,List.drop_zero]
  have forwardA : exitCarry A (F 71/10)=0 := by
    have forward : exitCarry (10::10::10::12::17::1::F 71::A) 1=0 := by
      by_cases hf : exitCarry (10::10::10::12::17::1::F 71::A) 1=0
      · exact hf
      · have selected_head : L71=6 := by simp only [L71,hf,if_neg]
        omega
    change exitCarry A (F 71/10)=0 at forward
    exact forward
  have row72_B : R 72=2::6::15::4::9::B := by
    simpa only [B_eq] using row72
  have row73 : R 73=coeff (R 73) 0::coeff (R 73) 1::coeff (R 73) 2::
      coeff (R 73) 3::coeff (R 73) 4::C :=
    split_five (R 73) (hw5 (73 : Fin 228))
  have edge72 := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72
  rw [row72_B] at edge72
  let L72 : Nat :=
    if exitCarry (2::2::2::6::15::4::9::B) 0=0 then 0 else 1
  have whole72 :
      window (2::2::2::6::15::4::9::B) 0 1 [L72] [2] []=
        ([4,4]++R 73)++[5] := by
    have whole := edge72.2.2.1
    change window (2::2::2::6::15::4::9::B) 0 1
      (if exitCarry (2::2::2::6::15::4::9::B) 0=0 then [0] else [1])
      (if exitCarry (2::2::2::6::15::4::9::B).reverse 1=0 then [2] else [2])
      (if exitCarry (2::2::2::6::15::4::9::B) 0=0 then [] else [])=
        []++([4,4]++R 73)++[5] at whole
    by_cases hl : exitCarry (2::2::2::6::15::4::9::B) 0=0 <;>
      by_cases hg : exitCarry (2::2::2::6::15::4::9::B).reverse 1=0
    all_goals simpa only [L72,hl,hg,if_pos,if_neg,List.nil_append] using whole
  have tail72 := congrArg (fun W : List Nat => W.drop 7) whole72
  change (window (2::2::2::6::15::4::9::B) 0 1 [L72] [2] []).drop 7=
    (([4,4]++R 73)++[5]).drop 7 at tail72
  rw [phase72_drop_seven B L72 2 target_exit,row73] at tail72
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at tail72
  change window B 0 1 [if exitCarry B 0=0 then 0 else 1] [9] []=
    C++[5] at tail72
  exact ⟨hw5,f71cases,source_exit,f72nine,target_exit,zeros72.2,
    B_eq,forwardA,tail72⟩

#print axioms right228_phase71_fourth_one_triple_one_complete_predecessor
end N76RightPhaseSeventyOneFourthOneTripleOnePredecessor
