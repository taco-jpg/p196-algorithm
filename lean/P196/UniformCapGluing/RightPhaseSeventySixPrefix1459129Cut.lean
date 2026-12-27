import P196.UniformCapGluing.RightPhaseEightyFourPrefix21Cut
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection
import P196.N152CarrySeparation.NeutralEvenBarrier

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual original76 prefix[14,5,9,12,9] is impossible at independent width5.
The proof uses the exact high76 whole-tail window, the existing shifted-nine
barrier and the original76--84 shared fourth/fifth column equations.
The compact84 pair21 classification and all routine copied supports receive
zero repeated mathematical credit. No fixed width or reset clock is assumed.
-/
namespace N76RightPhaseSeventySixPrefix1459129Cut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection N76RightLowPairProjection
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

private theorem zero_reverse_one_shifted_nine_impossible
    (A : List Nat) (L : Nat) :
    exitCarry A.reverse 1=0 →
    exitCarry (window A 1 1 [L] [9] []).reverse 0=0 → False := by
  induction A with
  | nil =>
    intro source_zero _target_zero
    simp [exitCarry] at source_zero
  | cons q A ih =>
    intro source_zero target_zero
    rw [reverse_exit] at source_zero
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons,reverse_exit] at target_zero
    have qnine : q=9 := by omega
    have shorter_source_zero : exitCarry A.reverse 1=0 := by omega
    subst q
    have shorter_target_zero :
        exitCarry (window A 1 1 [L] [9] []).reverse 0=0 := by
      simp only [shorter_source_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        at target_zero
      omega
    exact ih shorter_source_zero shorter_target_zero

private theorem phase76_drop_seven (T : List Nat) (L : Nat)
    (hk : exitCarry T.reverse 1=0) :
    (window (14::14::14::5::9::12::9::T) 1 1 [L] [5] []).drop 7 =
      window T 1 1 [L] [9] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hk]

private theorem phase76_zero_fifth_pair_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,5≤(R p).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=5)
    (c76 : coeff (R 76) 2=9) (d76 : coeff (R 76) 3=12)
    (f76 : coeff (R 76) 4=9)
    (zero76 : exitCarry ((R 76).drop 5).reverse (tableFrame 0).highIn=0)
    (zero77 : exitCarry ((R 77).drop 5).reverse (tableFrame 1).highIn=0) :
    False := by
  let T : List Nat := (R 76).drop 5
  let U : List Nat := (R 77).drop 5
  have row76 := split_five (R 76) (hw (76 : Fin 228))
  rw [a76,b76,c76,d76,f76] at row76
  change R 76=14::5::9::12::9::T at row76
  have row77 : R 77=coeff (R 77) 0::coeff (R 77) 1::
      coeff (R 77) 2::coeff (R 77) 3::coeff (R 77) 4::U :=
    split_five (R 77) (hw (77 : Fin 228))
  have source_zero : exitCarry T.reverse 1=0 := zero76
  have target_zero : exitCarry U.reverse 0=0 := zero77
  have edge := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge
  rw [row76] at edge
  let L : Nat :=
    if exitCarry (14::14::14::5::9::12::9::T) 1=0 then 0 else 1
  have whole :
      window (14::14::14::5::9::12::9::T) 1 1 [L] [5] []=
        ([10,10]++R 77)++[5] := by
    have actual := edge.2.2.1
    change window (14::14::14::5::9::12::9::T) 1 1
      (if exitCarry (14::14::14::5::9::12::9::T) 1=0 then [0] else [1])
      (if exitCarry (14::14::14::5::9::12::9::T).reverse 1=0 then [5] else [5])
      (if exitCarry (14::14::14::5::9::12::9::T) 1=0 then [] else [])=
        []++([10,10]++R 77)++[5] at actual
    by_cases low : exitCarry (14::14::14::5::9::12::9::T) 1=0
    all_goals
      simpa only [L,low,if_pos,if_neg,ite_self,List.nil_append] using actual
  have tail := congrArg (fun W : List Nat => W.drop 7) whole
  change (window (14::14::14::5::9::12::9::T) 1 1 [L] [5] []).drop 7=
    (([10,10]++R 77)++[5]).drop 7 at tail
  rw [phase76_drop_seven T L source_zero,row77] at tail
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at tail
  apply zero_reverse_one_shifted_nine_impossible T L source_zero
  rw [tail]
  simpa [List.reverse_append,exit_append,exitCarry] using target_zero

theorem right228_phase76_prefix1459129_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,5≤(R p).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=5)
    (c76 : coeff (R 76) 2=9) (d76 : coeff (R 76) 3=12)
    (f76 : coeff (R 76) 4=9) : False := by
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤5) (hw p)
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤5) (hw p)
  have boundE (p : Fin 228) : E p≤1 := actual_suffix_bound R h p 4
  have boundG (p : Fin 228) : G p≤1 := actual_suffix_bound R h p 5
  have relK (p : Fin 228) : K p=(D p+E p)/10 :=
    fourth_exit (R p) (hw4 p) (tableFrame (p.val%76)).highIn
  have relE (p : Fin 228) : E p=(F p+G p)/10 :=
    fifth_exit (R p) (hw p) (tableFrame (p.val%76)).highIn
  have d76v : D 76=12 := d76
  have f76v : F 76=9 := f76
  have e76b : E 76≤1 := boundE (76 : Fin 228)
  have g76b : G 76≤1 := boundG (76 : Fin 228)
  have k76eq : K 76=(D 76+E 76)/10 := relK (76 : Fin 228)
  have k76one : K 76=1 := by omega

  have row76three := split_three (R 76) (hw3 (76 : Fin 228))
  rw [a76,b76,c76] at row76three
  have edge76three := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76three
  rw [row76three] at edge76three
  have out77 := high_three (tableFrame 0) 14 14 5 9 1 5 10
    ((R 76).drop 3) (R 77) rfl rfl (hw3 (77 : Fin 228)) edge76three
  change highPairValue 14 14 1 ((5+(9+K 76)/10)/10)=coeff (R 77) 0 ∧
    highPairValue 14 5 1 ((9+K 76)/10)=coeff (R 77) 1 ∧
    highPairValue 5 9 1 (K 76)=coeff (R 77) 2 at out77
  rw [k76one] at out77
  have a77 : coeff (R 77) 0=10 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.1.symm
  have b77 : coeff (R 77) 1=10 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.2.1.symm
  have c77 : coeff (R 77) 2=15 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.2.2.symm
  clear row76three edge76three out77

  have row76four := split_four (R 76) (hw4 (76 : Fin 228))
  rw [a76,b76,c76,d76] at row76four
  have edge76four := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76four
  rw [row76four] at edge76four
  have fourth77 := actual_high_value (tableFrame 0) [14,14,14,5]
    ((R 76).drop 4) ([10,10]++R 77) 9 12 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 77) (hw4 (77 : Fin 228))) edge76four
  change highPairValue 9 12 0 (E 76)=D 77 at fourth77
  have q76 : (12+E 76)/10=1 := by omega
  have d77 : D 77=2 := by
    simpa only [highPairValue,q76,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth77.symm
  clear row76four edge76four fourth77

  have row76five := split_five (R 76) (hw (76 : Fin 228))
  rw [a76,b76,c76,d76,f76] at row76five
  have edge76five := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76five
  rw [row76five] at edge76five
  have fifth77 := actual_high_value (tableFrame 0) [14,14,14,5,9]
    ((R 76).drop 5) ([10,10]++R 77) 12 9 1 5 10 6 rfl rfl
    (padded_five_bound 10 (R 77) (hw (77 : Fin 228))) edge76five
  change highPairValue 12 9 0 (G 76)=F 77 at fifth77
  have f77v : F 77=2+G 76 := by
    have gs : G 76=0 ∨ G 76=1 := by omega
    rcases gs with hg|hg <;> rw [hg] at fifth77 <;>
      simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at fifth77 <;>
      omega
  clear row76five edge76five fifth77
  have g77b : G 77≤1 := boundG (77 : Fin 228)
  have e77eq : E 77=(F 77+G 77)/10 := relE (77 : Fin 228)
  have e77zero : E 77=0 := by omega
  have k77eq : K 77=(D 77+E 77)/10 := relK (77 : Fin 228)
  have k77zero : K 77=0 := by omega

  have row77three := split_three (R 77) (hw3 (77 : Fin 228))
  rw [a77,b77,c77] at row77three
  have edge77three := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77three
  rw [row77three] at edge77three
  have out78 := low_three (tableFrame 1) 10 10 10 15 1 1 2
    ((R 77).drop 3) (R 78) rfl rfl (hw3 (78 : Fin 228)) edge77three
  change lowJointValue 10 10 1 ((15+K 77)/10)=
      (coeff (R 78) 0,coeff (R 78) 1) ∧
    lowJointValue 10 15 1 (K 77)=
      (coeff (R 78) 1,coeff (R 78) 2) at out78
  rw [k77zero] at out78
  have a78 : coeff (R 78) 0=2 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out78.1).symm
  have b78 : coeff (R 78) 1=2 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out78.1).symm
  have c78 : coeff (R 78) 2=11 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out78.2).symm
  clear row77three edge77three out78

  have row77four := split_four (R 77) (hw4 (77 : Fin 228))
  rw [a77,b77,c77,show coeff (R 77) 3=2 from d77] at row77four
  have edge77four := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77four
  rw [row77four] at edge77four
  have fourth78 := congrArg Prod.snd
    (actual_low_value (tableFrame 1) [10,10,10,10]
      ((R 77).drop 4) ([2,2]++R 78) 15 2 1 1 2 4 rfl rfl
      (padded_four_bound 2 (R 78) (hw4 (78 : Fin 228))) edge77four)
  change lowPairValue 15 2 1 (E 77)=D 78 at fourth78
  have d78 : D 78=5 := by
    simpa only [lowPairValue,e77zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth78.symm
  clear row77four edge77four fourth78

  have row77five := split_five (R 77) (hw (77 : Fin 228))
  rw [a77,b77,c77,show coeff (R 77) 3=2 from d77] at row77five
  change R 77=10::10::15::2::F 77::(R 77).drop 5 at row77five
  have edge77five := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77five
  rw [row77five] at edge77five
  have fifth78 := congrArg Prod.snd
    (actual_low_value (tableFrame 1) [10,10,10,10,15]
      ((R 77).drop 5) ([2,2]++R 78) 2 (F 77) 1 1 2 5 rfl rfl
      (padded_five_bound 2 (R 78) (hw (78 : Fin 228))) edge77five)
  change F 77%10+(F 77+G 77)%10=F 78 at fifth78
  have rem77a : F 77%10=F 77 := Nat.mod_eq_of_lt (by omega)
  have rem77b : (F 77+G 77)%10=F 77+G 77 := Nat.mod_eq_of_lt (by omega)
  rw [rem77a,rem77b] at fifth78
  have f78v : F 78=4+2*G 76+G 77 := by omega
  clear row77five edge77five fifth78
  have g78b : G 78≤1 := boundG (78 : Fin 228)
  have e78eq : E 78=(F 78+G 78)/10 := relE (78 : Fin 228)
  have e78zero : E 78=0 := by omega
  have k78eq : K 78=(D 78+E 78)/10 := relK (78 : Fin 228)
  have k78zero : K 78=0 := by omega

  have row78three := split_three (R 78) (hw3 (78 : Fin 228))
  rw [a78,b78,c78] at row78three
  have edge78three := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78three
  rw [row78three] at edge78three
  have out79 := high_three (tableFrame 2) 2 2 2 11 0 2 4
    ((R 78).drop 3) (R 79) rfl rfl (hw3 (79 : Fin 228)) edge78three
  change highPairValue 2 2 0 ((2+(11+K 78)/10)/10)=coeff (R 79) 0 ∧
    highPairValue 2 2 0 ((11+K 78)/10)=coeff (R 79) 1 ∧
    highPairValue 2 11 0 (K 78)=coeff (R 79) 2 at out79
  rw [k78zero] at out79
  have a79 : coeff (R 79) 0=4 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out79.1.symm
  have b79 : coeff (R 79) 1=4 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out79.2.1.symm
  have c79 : coeff (R 79) 2=4 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out79.2.2.symm
  clear row78three edge78three out79

  have row78four := split_four (R 78) (hw4 (78 : Fin 228))
  rw [a78,b78,c78,show coeff (R 78) 3=5 from d78] at row78four
  have edge78four := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78four
  rw [row78four] at edge78four
  have fourth79 := actual_high_value (tableFrame 2) [2,2,2,2]
    ((R 78).drop 4) ([4,4]++R 79) 11 5 0 2 4 5 rfl rfl
    (padded_four_bound 4 (R 79) (hw4 (79 : Fin 228))) edge78four
  change highPairValue 11 5 0 (E 78)=D 79 at fourth79
  have d79 : D 79=7 := by
    simpa only [highPairValue,e78zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth79.symm
  clear row78four edge78four fourth79

  have row78five := split_five (R 78) (hw (78 : Fin 228))
  rw [a78,b78,c78,show coeff (R 78) 3=5 from d78] at row78five
  change R 78=2::2::11::5::F 78::(R 78).drop 5 at row78five
  have edge78five := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78five
  rw [row78five] at edge78five
  have fifth79 := actual_high_value (tableFrame 2) [2,2,2,2,11]
    ((R 78).drop 5) ([4,4]++R 79) 5 (F 78) 0 2 4 6 rfl rfl
    (padded_five_bound 4 (R 79) (hw (79 : Fin 228))) edge78five
  change F 78%10+(5+(F 78+G 78)/10)%10=F 79 at fifth79
  rw [←e78eq,e78zero] at fifth79
  simp only [Nat.reduceAdd,Nat.reduceMod] at fifth79
  have rem78 : F 78%10=F 78 := Nat.mod_eq_of_lt (by omega)
  rw [rem78] at fifth79
  have f79v : F 79=9+2*G 76+G 77 := by omega
  clear row78five edge78five fifth79
  have g79b : G 79≤1 := boundG (79 : Fin 228)
  have e79b : E 79≤1 := boundE (79 : Fin 228)
  have e79eq : E 79=(F 79+G 79)/10 := relE (79 : Fin 228)
  have e79cases : E 79=0 ∨ E 79=1 := by omega
  have e79one : E 79=1 := by
    rcases e79cases with zero|one
    · have g76zero : G 76=0 := by omega
      have g77zero : G 77=0 := by omega
      exact False.elim
        (phase76_zero_fifth_pair_impossible R h hw a76 b76 c76 d76 f76
          g76zero g77zero)
    · exact one
  have k79eq : K 79=(D 79+E 79)/10 := relK (79 : Fin 228)
  have k79zero : K 79=0 := by omega

  have row79three := split_three (R 79) (hw3 (79 : Fin 228))
  rw [a79,b79,c79] at row79three
  have edge79three := h 79 (by decide)
  change Accept (rightFrame (tableFrame 3) 0 4 8)
    ([4,4]++R 79) ([8,8]++R 80) at edge79three
  rw [row79three] at edge79three
  have out80 := low_three (tableFrame 3) 4 4 4 4 0 4 8
    ((R 79).drop 3) (R 80) rfl rfl (hw3 (80 : Fin 228)) edge79three
  change lowJointValue 4 4 0 ((4+K 79)/10)=
      (coeff (R 80) 0,coeff (R 80) 1) ∧
    lowJointValue 4 4 0 (K 79)=
      (coeff (R 80) 1,coeff (R 80) 2) at out80
  rw [k79zero] at out80
  have a80 : coeff (R 80) 0=8 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out80.1).symm
  have b80 : coeff (R 80) 1=8 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out80.1).symm
  have c80 : coeff (R 80) 2=8 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out80.2).symm
  clear row79three edge79three out80

  have row79four := split_four (R 79) (hw4 (79 : Fin 228))
  rw [a79,b79,c79,show coeff (R 79) 3=7 from d79] at row79four
  have edge79four := h 79 (by decide)
  change Accept (rightFrame (tableFrame 3) 0 4 8)
    ([4,4]++R 79) ([8,8]++R 80) at edge79four
  rw [row79four] at edge79four
  have fourth80 := congrArg Prod.snd
    (actual_low_value (tableFrame 3) [4,4,4,4]
      ((R 79).drop 4) ([8,8]++R 80) 4 7 0 4 8 4 rfl rfl
      (padded_four_bound 8 (R 80) (hw4 (80 : Fin 228))) edge79four)
  change lowPairValue 4 7 0 (E 79)=D 80 at fourth80
  have d80 : D 80=15 := by
    simpa only [lowPairValue,e79one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth80.symm
  clear row79four edge79four fourth80
  have e80b : E 80≤1 := boundE (80 : Fin 228)
  have k80eq : K 80=(D 80+E 80)/10 := relK (80 : Fin 228)
  have k80one : K 80=1 := by omega

  have row80three := split_three (R 80) (hw3 (80 : Fin 228))
  rw [a80,b80,c80] at row80three
  have edge80three := h 80 (by decide)
  change Accept (rightFrame (tableFrame 4) 0 8 16)
    ([8,8]++R 80) ([16,16]++R 81) at edge80three
  rw [row80three] at edge80three
  have out81 := high_three (tableFrame 4) 8 8 8 8 0 8 16
    ((R 80).drop 3) (R 81) rfl rfl (hw3 (81 : Fin 228)) edge80three
  change highPairValue 8 8 0 ((8+(8+K 80)/10)/10)=coeff (R 81) 0 ∧
    highPairValue 8 8 0 ((8+K 80)/10)=coeff (R 81) 1 ∧
    highPairValue 8 8 0 (K 80)=coeff (R 81) 2 at out81
  rw [k80one] at out81
  have a81 : coeff (R 81) 0=16 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.1.symm
  have b81 : coeff (R 81) 1=16 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.2.1.symm
  have c81 : coeff (R 81) 2=16 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.2.2.symm
  clear row80three edge80three out81

  have row80four := split_four (R 80) (hw4 (80 : Fin 228))
  rw [a80,b80,c80,show coeff (R 80) 3=15 from d80] at row80four
  have edge80four := h 80 (by decide)
  change Accept (rightFrame (tableFrame 4) 0 8 16)
    ([8,8]++R 80) ([16,16]++R 81) at edge80four
  rw [row80four] at edge80four
  have fourth81 := actual_high_value (tableFrame 4) [8,8,8,8]
    ((R 80).drop 4) ([16,16]++R 81) 8 15 0 8 16 5 rfl rfl
    (padded_four_bound 16 (R 81) (hw4 (81 : Fin 228))) edge80four
  change highPairValue 8 15 0 (E 80)=D 81 at fourth81
  have q80 : (15+E 80)/10=1 := by omega
  have d81 : D 81=14 := by
    simpa only [highPairValue,q80,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth81.symm
  clear row80four edge80four fourth81
  have e81b : E 81≤1 := boundE (81 : Fin 228)
  have k81eq : K 81=(D 81+E 81)/10 := relK (81 : Fin 228)
  have k81one : K 81=1 := by omega

  have row81three := split_three (R 81) (hw3 (81 : Fin 228))
  rw [a81,b81,c81] at row81three
  have edge81three := h 81 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 7 14)
    ([16,16]++R 81) ([14,14]++R 82) at edge81three
  rw [row81three] at edge81three
  have out82 := low_three (tableFrame 5) 16 16 16 16 1 7 14
    ((R 81).drop 3) (R 82) rfl rfl (hw3 (82 : Fin 228)) edge81three
  change lowJointValue 16 16 1 ((16+K 81)/10)=
      (coeff (R 82) 0,coeff (R 82) 1) ∧
    lowJointValue 16 16 1 (K 81)=
      (coeff (R 82) 1,coeff (R 82) 2) at out82
  rw [k81one] at out82
  have a82 : coeff (R 82) 0=14 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out82.1).symm
  have b82 : coeff (R 82) 1=14 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out82.1).symm
  have c82 : coeff (R 82) 2=14 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out82.2).symm
  clear row81three edge81three out82

  have row81four := split_four (R 81) (hw4 (81 : Fin 228))
  rw [a81,b81,c81,show coeff (R 81) 3=14 from d81] at row81four
  have edge81four := h 81 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 7 14)
    ([16,16]++R 81) ([14,14]++R 82) at edge81four
  rw [row81four] at edge81four
  have fourth82 := congrArg Prod.snd
    (actual_low_value (tableFrame 5) [16,16,16,16]
      ((R 81).drop 4) ([14,14]++R 82) 16 14 1 7 14 4 rfl rfl
      (padded_four_bound 14 (R 82) (hw4 (82 : Fin 228))) edge81four)
  change 5+(14+E 81)%10=D 82 at fourth82
  have rem81 : (14+E 81)%10=4+E 81 := by
    have cases81 : E 81=0 ∨ E 81=1 := by omega
    rcases cases81 with he|he <;> rw [he]
  rw [rem81] at fourth82
  have d82 : D 82=9+E 81 := by omega
  clear row81four edge81four fourth82
  have e82b : E 82≤1 := boundE (82 : Fin 228)
  have k82eq : K 82=(D 82+E 82)/10 := relK (82 : Fin 228)
  have k82b : K 82≤1 := actual_suffix_bound R h (82 : Fin 228) 3
  have q82one : (14+K 82)/10=1 := by omega

  have row82three := split_three (R 82) (hw3 (82 : Fin 228))
  rw [a82,b82,c82] at row82three
  have edge82three := h 82 (by decide)
  change Accept (rightFrame (tableFrame 6) 1 5 10)
    ([14,14]++R 82) ([10,10]++R 83) at edge82three
  rw [row82three] at edge82three
  have out83 := high_three (tableFrame 6) 14 14 14 14 1 5 10
    ((R 82).drop 3) (R 83) rfl rfl (hw3 (83 : Fin 228)) edge82three
  change highPairValue 14 14 1 ((14+(14+K 82)/10)/10)=coeff (R 83) 0 ∧
    highPairValue 14 14 1 ((14+K 82)/10)=coeff (R 83) 1 ∧
    highPairValue 14 14 1 (K 82)=coeff (R 83) 2 at out83
  have a83 : coeff (R 83) 0=10 := by
    simpa only [highPairValue,q82one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out83.1.symm
  have b83 : coeff (R 83) 1=10 := by
    simpa only [highPairValue,q82one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out83.2.1.symm
  have c83 : coeff (R 83) 2=10 := by
    simpa only [highPairValue,q82one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out83.2.2.symm
  clear row82three edge82three out83

  have row82four := split_four (R 82) (hw4 (82 : Fin 228))
  rw [a82,b82,c82] at row82four
  change R 82=14::14::14::D 82::(R 82).drop 4 at row82four
  have edge82four := h 82 (by decide)
  change Accept (rightFrame (tableFrame 6) 1 5 10)
    ([14,14]++R 82) ([10,10]++R 83) at edge82four
  rw [row82four] at edge82four
  have fourth83 := actual_high_value (tableFrame 6) [14,14,14,14]
    ((R 82).drop 4) ([10,10]++R 83) 14 (D 82) 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 83) (hw4 (83 : Fin 228))) edge82four
  change (D 82+1)%10+(14+(D 82+E 82)/10)%10=D 83 at fourth83
  rw [←k82eq] at fourth83
  have rem82a : (D 82+1)%10=E 81 := by
    have es : E 81=0 ∨ E 81=1 := by omega
    rcases es with he|he <;> rw [d82,he]
  have rem82b : (14+K 82)%10=4+K 82 := by
    have ks : K 82=0 ∨ K 82=1 := by omega
    rcases ks with hk|hk <;> rw [hk]
  rw [rem82a,rem82b] at fourth83
  have d83hi : D 83≤6 := by omega
  clear row82four edge82four fourth83
  have e83b : E 83≤1 := boundE (83 : Fin 228)
  have k83eq : K 83=(D 83+E 83)/10 := relK (83 : Fin 228)
  have k83zero : K 83=0 := by omega

  have row83three := split_three (R 83) (hw3 (83 : Fin 228))
  rw [a83,b83,c83] at row83three
  have edge83three := h 83 (by decide)
  change Accept (rightFrame (tableFrame 7) 1 1 2)
    ([10,10]++R 83) ([2,2]++R 84) at edge83three
  rw [row83three] at edge83three
  have target84 : 5<([2,2]++R (84 : Nat)).length :=
    padded_four_bound 2 (R 84) (hw4 (84 : Fin 228))
  have pair84 := actual_low_value (tableFrame 7) [10,10,10]
    ((R 83).drop 3) ([2,2]++R 84) 10 10 1 1 2 2
    rfl rfl (by omega) edge83three
  change lowJointValue 10 10 1 (K 83)=
    (coeff (R 84) 0,coeff (R 84) 1) at pair84
  rw [k83zero] at pair84
  have a84 : coeff (R 84) 0=2 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair84).symm
  have b84 : coeff (R 84) 1=1 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd pair84).symm
  exact N76RightPhaseEightyFourPrefix21Cut.right228_phase84_prefix21_impossible
    R h hw3 a84 b84

#print axioms right228_phase76_prefix1459129_impossible
end N76RightPhaseSeventySixPrefix1459129Cut
