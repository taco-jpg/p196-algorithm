import P196.UniformCapGluing.RightPhaseSeventyTwoPrefix26159Fourth76
import P196.UniformCapGluing.RightPhaseSeventyFourPrefix8174149NoOneFifth

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original72 double-one branch has exactly one actual drop-five exit
at74 and75. The surviving fourth coefficient at76 is10 or11, with the
same-row carry and fifth75 correlations retained. The first-three and
fifth73-to74 projection span is reused from the earlier Fourth76 source.
The ten private supports and this reused flow receive zero repeated
mathematical credit. No independent suffix or common-width assumption
is introduced; the width-five bound is derived by the existing descent.
-/
namespace N76RightPhaseSeventyTwoPrefix26159ExactlyOneFifth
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

theorem right228_phase72_prefix26159_exactly_one_fifth
    (R : Nat → List Nat) (h : Right228 R 0)
    (a72 : coeff (R 72) 0=2) (b72 : coeff (R 72) 1=6)
    (c72 : coeff (R 72) 2=15) (d72 : coeff (R 72) 3=9)
    (e72 : exitCarry ((R 72).drop 4).reverse (tableFrame 72).highIn=1)
    (e73 : exitCarry ((R 73).drop 4).reverse (tableFrame 73).highIn=1) :
    let F := fun t : Nat =>
      exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
    coeff (R 74) 4=9 ∧ F 74+F 75=1 ∧ coeff (R 76) 2=9 ∧
      ((F 74=0 ∧ F 75=1 ∧ coeff (R 75) 4=4 ∧ coeff (R 76) 3=10) ∨
       (F 74=1 ∧ F 75=0 ∧ coeff (R 75) 4=5 ∧ coeff (R 76) 3=11)) := by
  have previous :=
    N76RightPhaseSeventyTwoPrefix26159Fourth76.right228_phase72_prefix26159_double_one_phase76_fourth
      R h a72 b72 c72 d72 e72 e73
  obtain ⟨hw5,_fifth72,fifth73,f73one⟩ :=
    N76RightPhaseSeventyTwoPrefix26159FifthDescent.right228_phase72_prefix26159_double_one_fifth
      R h a72 b72 c72 d72 e72 e73
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame (t%76)).highIn
  let D := fun t : Nat => coeff (R t) 3
  let T := fun t : Nat => (R t).drop 4
  let E := fun t : Nat =>
    exitCarry (T t).reverse (tableFrame (t%76)).highIn
  let A := fun t : Nat => coeff (R t) 4
  let F := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  change C 72=15 at c72
  change D 72=9 at d72
  change E 72=1 at e72
  change E 73=1 at e73
  change A 73=9 at fifth73
  change F 73=1 at f73one
  change A 74=9 ∧ F 74+F 75=1 ∧ C 76=9 ∧
    ((F 74=0 ∧ F 75=1 ∧ A 75=4 ∧ D 76=10) ∨
     (F 74=1 ∧ F 75=0 ∧ A 75=5 ∧ D 76=11))
  have hw3 : ∀ p : Fin 228,3≤(R p).length := by
    intro p
    have hh := hw5 p
    omega
  have hw4 : ∀ p : Fin 228,4≤(R p).length := by
    intro p
    have hh := hw5 p
    omega
  have k72b : K 72≤1 := actual_suffix_bound R h (72 : Fin 228) 3
  have k73b : K 73≤1 := actual_suffix_bound R h (73 : Fin 228) 3
  have k74b : K 74≤1 := actual_suffix_bound R h (74 : Fin 228) 3
  have e74b : E 74≤1 := actual_suffix_bound R h (74 : Fin 228) 4
  have f74b : F 74≤1 := actual_suffix_bound R h (74 : Fin 228) 5
  have f75b : F 75≤1 := actual_suffix_bound R h (75 : Fin 228) 5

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
  clear row72 edge72 out73

  have row72four := split_four (R 72) (hw4 (72 : Fin 228))
  rw [a72,b72,show coeff (R 72) 2=15 from c72,
    show coeff (R 72) 3=9 from d72] at row72four
  change R 72=2::6::15::9::T 72 at row72four
  have edge72four := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72four
  rw [row72four] at edge72four
  have target73 : 5<([4,4]++R (73 : Nat)).length := by
    have width : 5≤(R (73 : Nat)).length := hw5 (73 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fourth73 := actual_high_value (tableFrame 72) [2,2,2,6]
    (T 72) ([4,4]++R 73) 15 9 0 2 4 5 rfl rfl target73 edge72four
  change highPairValue 15 9 0 (E 72)=D 73 at fourth73
  have d73 : D 73=6 := by
    simpa only [e72,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth73.symm
  have rel73 : K 73=(D 73+E 73)/10 :=
    fourth_exit (R 73) (hw4 (73 : Fin 228)) (tableFrame 73).highIn
  have zero73 : K 73=0 := by
    simpa only [d73,e73,Nat.reduceAdd,Nat.reduceDiv] using rel73
  clear row72four edge72four fourth73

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
  clear row73 edge73 out74

  have c74fixed : coeff (R 74) 2=4 := by
    change C 74=4
    omega
  have row73five := split_five (R 73) (hw5 (73 : Fin 228))
  rw [a73,b73,show coeff (R 73) 2=12 from c73,
    show coeff (R 73) 3=6 from d73,
    show coeff (R 73) 4=9 from fifth73] at row73five
  have edge73five := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73five
  rw [row73five] at edge73five
  have target74 : 6<([8,8]++R (74 : Nat)).length := by
    have width : 5≤(R (74 : Nat)).length := hw5 (74 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fifth74pair := actual_low_value (tableFrame 73) [4,4,4,8,12]
    ((R 73).drop 5) ([8,8]++R 74) 6 9 0 4 8 5 rfl rfl target74 edge73five
  change lowJointValue 6 9 1 (F 73)=(D 74,A 74) at fifth74pair
  have d74 : D 74=14 := by
    simpa only [f73one,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst fifth74pair).symm
  have fifth74 : A 74=9 := by
    simpa only [f73one,lowJointValue,lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd fifth74pair).symm
  change A 74=9 ∧ A 75=4+F 74 ∧
    1≤F 74+F 75 ∧ C 76=9 ∧ D 76=9+2*F 74+F 75 ∧
    10≤D 76 ∧ D 76≤12 at previous
  obtain ⟨_,fifth75,positive,third76,fourth76,_,_⟩ := previous
  have notBoth : ¬(F 74=1 ∧ F 75=1) := by
    intro both
    exact N76RightPhaseSeventyFourPrefix8174149NoOneFifth.right228_phase74_prefix8174149_no_double_one_fifth
      R h hw5 a74 b74 c74fixed d74 fifth74 both.1 both.2
  have exactOne : F 74+F 75=1 := by omega
  refine ⟨fifth74,exactOne,third76,?_⟩
  have cases74 : F 74=0 ∨ F 74=1 := by omega
  rcases cases74 with zero74 | one74
  · left
    refine ⟨zero74,?_,?_,?_⟩ <;> omega
  · right
    refine ⟨one74,?_,?_,?_⟩ <;> omega

#print axioms right228_phase72_prefix26159_exactly_one_fifth
end N76RightPhaseSeventyTwoPrefix26159ExactlyOneFifth
