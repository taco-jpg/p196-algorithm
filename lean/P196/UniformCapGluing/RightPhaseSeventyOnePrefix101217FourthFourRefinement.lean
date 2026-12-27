import P196.UniformCapGluing.RightPhaseSeventyOnePrefix101217FourthFourCut

/-!
SOURCE ONLY, UNCOMPILED.
Actual original71[10,12,17,4] forces original76[14,5] with third
coefficient9 or at least13. The fourth-suffix exit1 at71 is already
excluded by the retained predecessor theorem; its proof is reused.
All suffix exits refer to the same original rows. Independent widths4
are explicit. Eleven exact support declarations and the retained
first-three coefficient flow receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSeventyOnePrefix101217FourthFourRefinement
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection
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

private theorem actual_high_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=1)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    highPairValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=coeff Z n := by
  have he := accepted_shifted_coefficient f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at he
  exact he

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

private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

private theorem padded_three_bound
    (u : Nat) (V : List Nat) (hw : 3≤V.length) :
    4<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem high_three
    (f : CapFrame) (u a b c l d v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=1) (hm : f.targetLeft.length=0)
    (hz : 3≤Z.length)
    (he : Accept (rightFrame f l d v)
      (u::u::a::b::c::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    highPairValue u a (exitCarry [u] l) ((b+(c+k)/10)/10)=coeff Z 0 ∧
    highPairValue a b (exitCarry [u,u] l) ((c+k)/10)=coeff Z 1 ∧
    highPairValue b c (exitCarry [u,u,a] l) k=coeff Z 2 := by
  have bound : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_high_value f [u] (b::c::T) ([v,v]++Z)
    u a l d v 2 hh
    (by simpa only [hm] using (show ([u] : List Nat).length+1=0+2 from rfl))
    (by omega) he
  have h1 := actual_high_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 3 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length+1=0+3 from rfl))
    (by omega) he
  have h2 := actual_high_value f [u,u,a] T ([v,v]++Z)
    b c l d v 4 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length+1=0+4 from rfl))
    bound he
  rw [reverse_exit,reverse_exit] at h0
  rw [reverse_exit] at h1
  exact ⟨h0,h1,h2⟩

private theorem low_three
    (f : CapFrame) (u a b c l d v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=0) (hm : f.targetLeft.length=0)
    (hz : 3≤Z.length)
    (he : Accept (rightFrame f l d v)
      (u::u::a::b::c::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    lowJointValue a b (exitCarry [u,u] l) ((c+k)/10)=
      (coeff Z 0,coeff Z 1) ∧
    lowJointValue b c (exitCarry [u,u,a] l) k=
      (coeff Z 1,coeff Z 2) := by
  have bound : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_low_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 2 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length=0+2 from rfl))
    (by omega) he
  have h1 := actual_low_value f [u,u,a] T ([v,v]++Z)
    b c l d v 3 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length=0+3 from rfl))
    bound he
  rw [reverse_exit] at h0
  exact ⟨h0,h1⟩

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem padded_four_bound
    (u : Nat) (V : List Nat) (hw : 4≤V.length) :
    5<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem fourth_exit (V : List Nat) (hw : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  match V with
  | a::b::c::d::T => exact reverse_exit d T i
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

theorem right228_phase71_prefix101217_fourth_four_refinement
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a71 : coeff (R 71) 0=10) (b71 : coeff (R 71) 1=12)
    (c71 : coeff (R 71) 2=17) (d71 : coeff (R 71) 3=4) :
    let D := fun t : Nat => coeff (R t) 3
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
    E 71=0 ∧ D 72=9 ∧ K 72=E 72 ∧
      D 73=5+E 72 ∧ D 74=11+2*E 72+E 73 ∧
      D 75=6+2*E 72+E 73 ∧ K 73=0 ∧ K 74=1 ∧ K 75=0 ∧
      coeff (R 76) 0=14 ∧ coeff (R 76) 1=5 ∧
      (coeff (R 76) 2=9 ∨ 13≤coeff (R 76) 2) ∧
      E 72+E 73+E 75≤2 := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame (t%76)).highIn
  let D := fun t : Nat => coeff (R t) 3
  let T := fun t : Nat => (R t).drop 4
  let E := fun t : Nat =>
    exitCarry (T t).reverse (tableFrame (t%76)).highIn
  have hw3 : ∀ p : Fin 228,3≤(R p).length := fun p =>
    Nat.le_trans (by decide : 3≤4) (hw p)
  change D 71=4 at d71
  have e71b : E 71≤1 := actual_suffix_bound R h (71 : Fin 228) 4
  have e71zero : E 71=0 := by
    by_cases hz : E 71=0
    · exact hz
    have ho : E 71=1 := by omega
    exact False.elim
      (N76RightPhaseSeventyOnePrefix101217FourthFourCut.right228_phase71_prefix101217_fourth_four_one_impossible
        R h hw a71 b71 c71 d71 ho)
  have rel71 : K 71=(D 71+E 71)/10 :=
    fourth_exit (R 71) (hw (71 : Fin 228)) (tableFrame 71).highIn
  have zero71 : K 71=0 := by
    simpa only [d71,e71zero,Nat.reduceAdd,Nat.reduceDiv] using rel71
  have e72b : E 72≤1 := actual_suffix_bound R h (72 : Fin 228) 4
  have e73b : E 73≤1 := actual_suffix_bound R h (73 : Fin 228) 4
  have e74b : E 74≤1 := actual_suffix_bound R h (74 : Fin 228) 4
  have e75b : E 75≤1 := actual_suffix_bound R h (75 : Fin 228) 4
  have k72b : K 72≤1 := actual_suffix_bound R h (72 : Fin 228) 3
  have k73b : K 73≤1 := actual_suffix_bound R h (73 : Fin 228) 3
  have k74b : K 74≤1 := actual_suffix_bound R h (74 : Fin 228) 3
  have k75b : K 75≤1 := actual_suffix_bound R h (75 : Fin 228) 3

  have row71 := split_three (R 71) (hw3 (71 : Fin 228))
  rw [a71,b71,c71] at row71
  change R 71=10::12::17::S 71 at row71
  have edge71 := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71
  rw [row71] at edge71
  have out72 := low_three (tableFrame 71) 10 10 12 17 1 1 2
    (S 71) (R 72) rfl rfl (hw3 (72 : Fin 228)) edge71
  change lowJointValue 10 12 1 ((17+K 71)/10)=
      (coeff (R 72) 0,coeff (R 72) 1) ∧
    lowJointValue 12 17 1 (K 71)=(coeff (R 72) 1,C 72) at out72
  have a72 : coeff (R 72) 0=2 := by
    simpa only [zero71,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out72.1).symm
  have b72 : coeff (R 72) 1=6 := by
    simpa only [zero71,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd out72.1).symm
  have c72 : C 72=15 := by
    simpa only [zero71,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd out72.2).symm
  have row71four := split_four (R 71) (hw (71 : Fin 228))
  rw [a71,b71,c71,show coeff (R 71) 3=4 from d71] at row71four
  change R 71=10::12::17::4::T 71 at row71four
  have edge71four := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71four
  rw [row71four] at edge71four
  have target72 : 5<([2,2]++R (72 : Nat)).length :=
    padded_four_bound 2 (R 72) (hw (72 : Fin 228))
  have fourth72 := actual_low_value (tableFrame 71) [10,10,10,12]
    (T 71) ([2,2]++R 72) 17 4 1 1 2 4 rfl rfl target72 edge71four
  change lowJointValue 17 4 1 (E 71)=(C 72,D 72) at fourth72
  have d72 : D 72=9 := by
    simpa only [e71zero,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd fourth72).symm
  have qD72 : (9+E 72)/10=E 72 := by omega
  have rel72 : K 72=(D 72+E 72)/10 :=
    fourth_exit (R 72) (hw (72 : Fin 228)) (tableFrame 72).highIn
  have exit72 : K 72=E 72 := by
    simpa only [d72,qD72] using rel72
  clear row71four edge71four fourth72
  clear row71 edge71 out72

  have row72 := split_three (R 72) (hw3 (72 : Fin 228))
  rw [a72,b72,show coeff (R 72) 2=15 from c72] at row72
  change R 72=2::6::15::S 72 at row72
  have edge72 := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72
  rw [row72] at edge72
  have out73 := high_three (tableFrame 72) 2 2 6 15 0 2 4
    (S 72) (R 73) rfl rfl (hw3 (73 : Fin 228)) edge72
  change highPairValue 2 2 0 ((6+(15+K 72)/10)/10)=coeff (R 73) 0 ∧
    highPairValue 2 6 0 ((15+K 72)/10)=coeff (R 73) 1 ∧
    highPairValue 6 15 0 (K 72)=C 73 at out73
  have q72one : (15+K 72)/10=1 := by omega
  have a73 : coeff (R 73) 0=4 := by
    simpa only [highPairValue,q72one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.1.symm
  have b73 : coeff (R 73) 1=8 := by
    simpa only [highPairValue,q72one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.2.1.symm
  have c73 : C 73=12 := by
    simpa only [highPairValue,q72one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.2.2.symm
  have row72four := split_four (R 72) (hw (72 : Fin 228))
  rw [a72,b72,show coeff (R 72) 2=15 from c72,
    show coeff (R 72) 3=9 from d72] at row72four
  change R 72=2::6::15::9::T 72 at row72four
  have edge72four := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72four
  rw [row72four] at edge72four
  have target73 : 5<([4,4]++R (73 : Nat)).length :=
    padded_four_bound 4 (R 73) (hw (73 : Fin 228))
  have fourth73 := actual_high_value (tableFrame 72) [2,2,2,6]
    (T 72) ([4,4]++R 73) 15 9 0 2 4 5 rfl rfl target73 edge72four
  change highPairValue 15 9 0 (E 72)=D 73 at fourth73
  have d73 : D 73=5+E 72 := by
    have value := fourth73
    simp only [highPairValue,qD72,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at value
    omega
  have qD73 : (D 73+E 73)/10=0 := by omega
  have rel73 : K 73=(D 73+E 73)/10 :=
    fourth_exit (R 73) (hw (73 : Fin 228)) (tableFrame 73).highIn
  have zero73 : K 73=0 := by
    simpa only [qD73] using rel73
  clear row72four edge72four fourth73
  clear row72 edge72 out73

  have row73 := split_three (R 73) (hw3 (73 : Fin 228))
  rw [a73,b73,show coeff (R 73) 2=12 from c73] at row73
  change R 73=4::8::12::S 73 at row73
  have edge73 := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73
  rw [row73] at edge73
  have out74 := low_three (tableFrame 73) 4 4 8 12 0 4 8
    (S 73) (R 74) rfl rfl (hw3 (74 : Fin 228)) edge73
  change lowJointValue 4 8 0 ((12+K 73)/10)=
      (coeff (R 74) 0,coeff (R 74) 1) ∧
    lowJointValue 8 12 0 (K 73)=(coeff (R 74) 1,C 74) at out74
  have q73one : (12+K 73)/10=1 := by omega
  have a74 : coeff (R 74) 0=8 := by
    simpa only [lowJointValue,q73one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out74.1).symm
  have b74 : coeff (R 74) 1=17 := by
    simpa only [lowJointValue,lowPairValue,q73one,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd out74.1).symm
  have rem73 : (12+K 73)%10=2+K 73 := by omega
  have c74 : C 74=4+K 73 := by
    have third74 := congrArg Prod.snd out74.2
    simp only [lowJointValue,lowPairValue,rem73,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] at third74
    omega
  have row73four := split_four (R 73) (hw (73 : Fin 228))
  rw [a73,b73,show coeff (R 73) 2=12 from c73] at row73four
  change R 73=4::8::12::D 73::T 73 at row73four
  have edge73four := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73four
  rw [row73four] at edge73four
  have target74 : 5<([8,8]++R (74 : Nat)).length :=
    padded_four_bound 8 (R 74) (hw (74 : Fin 228))
  have fourth74 := actual_low_value (tableFrame 73) [4,4,4,8]
    (T 73) ([8,8]++R 74) 12 (D 73) 0 4 8 4 rfl rfl target74 edge73four
  change lowJointValue 12 (D 73) 0 (E 73)=(C 74,D 74) at fourth74
  have remD73 : (D 73+E 73)%10=D 73+E 73 := Nat.mod_eq_of_lt (by omega)
  have remD73left : (D 73+1)%10=D 73+1 := Nat.mod_eq_of_lt (by omega)
  have d74 : D 74=11+2*E 72+E 73 := by
    have value := congrArg Prod.snd fourth74
    simp only [lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,remD73,remD73left] at value
    omega
  have qD74 : (D 74+E 74)/10=1 := by omega
  have rel74 : K 74=(D 74+E 74)/10 :=
    fourth_exit (R 74) (hw (74 : Fin 228)) (tableFrame 74).highIn
  have one74 : K 74=1 := by
    simpa only [qD74] using rel74
  have c74four : coeff (R 74) 2=4 := by
    change C 74=4
    omega
  clear row73four edge73four fourth74
  clear row73 edge73 out74

  have row74 := split_three (R 74) (hw3 (74 : Fin 228))
  rw [a74,b74] at row74
  change R 74=8::17::C 74::S 74 at row74
  have edge74 := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74
  rw [row74] at edge74
  have out75 := high_three (tableFrame 74) 8 8 17 (C 74) 0 8 16
    (S 74) (R 75) rfl rfl (hw3 (75 : Fin 228)) edge74
  change highPairValue 8 8 0 ((17+(C 74+K 74)/10)/10)=coeff (R 75) 0 ∧
    highPairValue 8 17 0 ((C 74+K 74)/10)=coeff (R 75) 1 ∧
    highPairValue 17 (C 74) 0 (K 74)=C 75 at out75
  have q74zero : (C 74+K 74)/10=0 := by omega
  have a75 : coeff (R 75) 0=16 := by
    simpa only [highPairValue,q74zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.1.symm
  have b75 : coeff (R 75) 1=16 := by
    simpa only [highPairValue,q74zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.2.1.symm
  have rem74 : (C 74+1)%10=C 74+1 := Nat.mod_eq_of_lt (by omega)
  have c75 : C 75=12+K 73 := by
    have third75 := out75.2.2
    simp only [highPairValue,q74zero,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,rem74] at third75
    omega
  have row74four := split_four (R 74) (hw (74 : Fin 228))
  rw [a74,b74,c74four] at row74four
  change R 74=8::17::4::D 74::T 74 at row74four
  have edge74four := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74four
  rw [row74four] at edge74four
  have target75 : 5<([16,16]++R (75 : Nat)).length :=
    padded_four_bound 16 (R 75) (hw (75 : Fin 228))
  have fourth75 := actual_high_value (tableFrame 74) [8,8,8,17]
    (T 74) ([16,16]++R 75) 4 (D 74) 0 8 16 5 rfl rfl target75 edge74four
  change highPairValue 4 (D 74) 1 (E 74)=D 75 at fourth75
  have remD74 : D 74%10=1+2*E 72+E 73 := by omega
  have d75 : D 75=6+2*E 72+E 73 := by
    have value := fourth75
    simp only [highPairValue,qD74,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,remD74] at value
    omega
  have rel75 : K 75=(D 75+E 75)/10 :=
    fourth_exit (R 75) (hw (75 : Fin 228)) (tableFrame 75).highIn
  clear row74four edge74four fourth75
  clear row74 edge74 out75

  have row75 := split_three (R 75) (hw3 (75 : Fin 228))
  rw [a75,b75] at row75
  change R 75=16::16::C 75::S 75 at row75
  have edge75 := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75
  rw [row75] at edge75
  have target76 : 4<([14,14]++R (76 : Nat)).length :=
    padded_three_bound 14 (R 76) (hw3 (76 : Fin 228))
  have pair76 := actual_low_value (tableFrame 75) [16,16,16]
    (S 75) ([14,14]++R 76) 16 (C 75) 1 7 14 2 rfl rfl
    (by omega) edge75
  change lowJointValue 16 (C 75) 1 (K 75)=
    (coeff (R 76) 0,coeff (R 76) 1) at pair76
  have q75one : (C 75+K 75)/10=1 := by omega
  have a76 : coeff (R 76) 0=14 := by
    simpa only [lowJointValue,q75one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair76).symm
  have rem75left : (C 75+1)%10=C 75-9 := by omega
  have rem75right : (C 75+K 75)%10=C 75+K 75-10 := by omega
  have b76 : coeff (R 76) 1=5+2*K 73+K 75 := by
    have second76 := congrArg Prod.snd pair76
    change (C 75+1)%10+(C 75+K 75)%10=coeff (R 76) 1 at second76
    rw [rem75left,rem75right] at second76
    omega
  have row75four := split_four (R 75) (hw (75 : Fin 228))
  rw [a75,b75] at row75four
  have c75twelve : C 75=12 := by omega
  change R 75=16::16::C 75::D 75::T 75 at row75four
  rw [c75twelve] at row75four
  have edge75four := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75four
  rw [row75four] at edge75four
  have fourth76 := actual_low_value (tableFrame 75) [16,16,16,16]
    (T 75) ([14,14]++R 76) 12 (D 75) 1 7 14 3 rfl rfl
    target76 edge75four
  change lowJointValue 12 (D 75) 1 (E 75)=
    (coeff (R 76) 1,C 76) at fourth76
  have zero75 : K 75=0 := by
    by_cases hz : K 75=0
    · exact hz
    have ho : K 75=1 := by omega
    have d759 : D 75=9 := by omega
    have e751 : E 75=1 := by omega
    have c760 : C 76=0 := by
      simpa only [lowJointValue,lowPairValue,d759,e751,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd fourth76).symm
    have b76six : coeff (R 76) 1=6 := by omega
    have restricted :=
      N76RightPhaseSeventySixPrefix146ThirdSelection.right228_phase76_prefix146_third_restriction
        R h hw3 a76 b76six
    have range : (5≤C 76 ∧ C 76≤9) ∨ 14≤C 76 := restricted.2.2
    rcases range with range|range <;> omega
  have b76five : coeff (R 76) 1=5 := by omega
  have c76range : C 76=9 ∨ 13≤C 76 := by
    by_cases hd : D 75=9
    · have ez : E 75=0 := by omega
      apply Or.inl
      simpa only [lowJointValue,lowPairValue,hd,ez,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd fourth76).symm
    · have remD75left : (D 75+1)%10=D 75+1 := Nat.mod_eq_of_lt (by omega)
      have remD75right : (D 75+E 75)%10=D 75+E 75 :=
        Nat.mod_eq_of_lt (by omega)
      have value := congrArg Prod.snd fourth76
      simp only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
        remD75left,remD75right] at value
      exact Or.inr (by omega)
  have sum_bound : E 72+E 73+E 75≤2 := by omega
  exact ⟨e71zero,d72,exit72,d73,d74,d75,zero73,one74,zero75,
    a76,b76five,c76range,sum_bound⟩

#print axioms right228_phase71_prefix101217_fourth_four_refinement
end N76RightPhaseSeventyOnePrefix101217FourthFourRefinement
