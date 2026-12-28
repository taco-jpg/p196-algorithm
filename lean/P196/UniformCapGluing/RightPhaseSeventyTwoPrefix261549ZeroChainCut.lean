import P196.UniformCapGluing.RightPhaseEightyOnePrefix161611ZeroCut
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
A conditional original72 fifth/sixth strip with independent width6.
The actual prefix[2,6,15,4,9], zero drop5 reverse exits at72/73,
and one drop4 reverse exit at75 propagate to the excluded original81
prefix[16,16,11] with zero drop3 reverse exit. Every original clock,
moving75 offset, and same-row suffix exit is retained.
Routine list/projection copies receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSeventyTwoPrefix261549ZeroChainCut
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

private theorem split_six (V : List Nat) (hv : 6≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::coeff V 5::V.drop 6 := by
  match V with
  | a::b::c::d::e::f::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv
  | [_,_,_,_,_] => simp at hv

private theorem padded_six_bound
    (u : Nat) (V : List Nat) (hw : 6≤V.length) :
    7<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem sixth_exit (V : List Nat) (hv : 6≤V.length) (hi : Nat) :
    exitCarry (V.drop 5).reverse hi=
      (coeff V 5+exitCarry (V.drop 6).reverse hi)/10 := by
  have tail : V.drop 5=coeff V 5::V.drop 6 := by
    rw [split_six V hv]
    rfl
  rw [tail,reverse_exit]

private theorem high_nine_zero_exits
    (x y i j : Nat)
    (zero_source : (x+i)/10=0) (zero_target : (y+j)/10=0)
    (step : x%10+(9+(x+i)/10)%10=y) :
    x=0 ∧ y=9 ∧ j=0 := by
  have smallx : x≤9 := by omega
  have smally : y+j≤9 := by omega
  have remx : x%10=x := Nat.mod_eq_of_lt (by omega)
  rw [zero_source,remx] at step
  simp only [Nat.reduceAdd,Nat.reduceMod] at step
  omega

private theorem shifted_large_sixth
    (x f g i : Nat) (hg : g≤1) (hi : i≤1)
    (hx : x=16+g) (step : x%10+(x+i)%10=f) :
    f=12+2*g+i ∧ 12≤f ∧ f≤15 := by
  have gs : g=0 ∨ g=1 := by omega
  have its : i=0 ∨ i=1 := by omega
  rcases gs with hg|hg <;> rcases its with hi|hi <;>
    rw [hx,hg,hi] at step <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at step <;> omega

theorem right228_phase72_prefix261549_zero_chain_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw6 : ∀ p : Fin 228,6≤(R p).length)
    (a72 : coeff (R 72) 0=2) (b72 : coeff (R 72) 1=6)
    (c72 : coeff (R 72) 2=15) (d72 : coeff (R 72) 3=4)
    (f72 : coeff (R 72) 4=9)
    (zeroG72 : exitCarry ((R 72).drop 5).reverse (tableFrame 72).highIn=0)
    (zeroG73 : exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn=0)
    (oneE75 : exitCarry ((R 75).drop 4).reverse (tableFrame 75).highIn=1) :
    False := by
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let X := fun t : Nat => coeff (R t) 5
  let T := fun t : Nat => (R t).drop 5
  let S := fun t : Nat => (R t).drop 6
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry (T t).reverse (tableFrame (t%76)).highIn
  let I := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame (t%76)).highIn
  change G 72=0 at zeroG72
  change G 73=0 at zeroG73
  change E 75=1 at oneE75
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤6) (hw6 p)
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤6) (hw6 p)
  have hw5 (p : Fin 228) : 5≤(R p).length :=
    Nat.le_trans (by decide : 5≤6) (hw6 p)
  have relK (p : Fin 228) : K p=(D p+E p)/10 :=
    fourth_exit (R p) (hw4 p) (tableFrame (p.val%76)).highIn
  have relE (p : Fin 228) : E p=(F p+G p)/10 :=
    fifth_exit (R p) (hw5 p) (tableFrame (p.val%76)).highIn
  have relG (p : Fin 228) : G p=(X p+I p)/10 :=
    sixth_exit (R p) (hw6 p) (tableFrame (p.val%76)).highIn
  have boundE (p : Fin 228) : E p≤1 := actual_suffix_bound R h p 4
  have boundG (p : Fin 228) : G p≤1 := actual_suffix_bound R h p 5
  have boundI (p : Fin 228) : I p≤1 := actual_suffix_bound R h p 6
  have d72value : D 72=4 := d72
  have f72value : F 72=9 := f72
  have e72zero : E 72=0 := by
    simpa only [f72value,zeroG72,Nat.reduceAdd,Nat.reduceDiv]
      using (show E 72=(F 72+G 72)/10 from relE (72 : Fin 228))
  have k72zero : K 72=0 := by
    simpa only [d72value,e72zero,Nat.reduceAdd,Nat.reduceDiv]
      using (show K 72=(D 72+E 72)/10 from relK (72 : Fin 228))

  have row72three := split_three (R 72) (hw3 (72 : Fin 228))
  rw [a72,b72,c72] at row72three
  have edge72three := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72three
  rw [row72three] at edge72three
  have out73 := high_three (tableFrame 72) 2 2 6 15 0 2 4
    ((R 72).drop 3) (R 73) rfl rfl (hw3 (73 : Fin 228)) edge72three
  change highPairValue 2 2 0 ((6+(15+K 72)/10)/10)=coeff (R 73) 0 ∧
    highPairValue 2 6 0 ((15+K 72)/10)=coeff (R 73) 1 ∧
    highPairValue 6 15 0 (K 72)=coeff (R 73) 2 at out73
  rw [k72zero] at out73
  have a73 : coeff (R 73) 0=4 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.1.symm
  have b73 : coeff (R 73) 1=8 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.2.1.symm
  have c73 : coeff (R 73) 2=12 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.2.2.symm
  clear row72three edge72three out73

  have row72four := split_four (R 72) (hw4 (72 : Fin 228))
  rw [a72,b72,c72,d72] at row72four
  have edge72four := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72four
  rw [row72four] at edge72four
  have fourth73 := actual_high_value (tableFrame 72) [2,2,2,6]
    ((R 72).drop 4) ([4,4]++R 73) 15 4 0 2 4 5 rfl rfl
    (padded_four_bound 4 (R 73) (hw4 (73 : Fin 228))) edge72four
  change highPairValue 15 4 0 (E 72)=D 73 at fourth73
  have d73 : D 73=10 := by
    simpa only [highPairValue,e72zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth73.symm
  clear row72four edge72four fourth73

  have row72five := split_five (R 72) (hw5 (72 : Fin 228))
  rw [a72,b72,c72,d72,f72] at row72five
  have edge72five := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72five
  rw [row72five] at edge72five
  have fifth73 := actual_high_value (tableFrame 72) [2,2,2,6,15]
    (T 72) ([4,4]++R 73) 4 9 0 2 4 6 rfl rfl
    (padded_five_bound 4 (R 73) (hw5 (73 : Fin 228))) edge72five
  change highPairValue 4 9 1 (G 72)=F 73 at fifth73
  have f73 : F 73=13 := by
    simpa only [highPairValue,zeroG72,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fifth73.symm
  clear row72five edge72five fifth73

  have row72six := split_six (R 72) (hw6 (72 : Fin 228))
  rw [a72,b72,c72,d72,f72] at row72six
  change R 72=2::6::15::4::9::X 72::S 72 at row72six
  have edge72six := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72six
  rw [row72six] at edge72six
  have sixth73 := actual_high_value (tableFrame 72) [2,2,2,6,15,4]
    (S 72) ([4,4]++R 73) 9 (X 72) 0 2 4 7 rfl rfl
    (padded_six_bound 4 (R 73) (hw6 (73 : Fin 228))) edge72six
  change X 72%10+(9+(X 72+I 72)/10)%10=X 73 at sixth73
  have zero72 : (X 72+I 72)/10=0 :=
    (relG (72 : Fin 228)).symm.trans zeroG72
  have zero73 : (X 73+I 73)/10=0 :=
    (relG (73 : Fin 228)).symm.trans zeroG73
  obtain ⟨_x72zero,x73nine,i73zero⟩ :=
    high_nine_zero_exits (X 72) (X 73) (I 72) (I 73) zero72 zero73 sixth73
  clear row72six edge72six sixth73

  have e73one : E 73=1 := by
    simpa only [f73,zeroG73,Nat.reduceAdd,Nat.reduceDiv]
      using (show E 73=(F 73+G 73)/10 from relE (73 : Fin 228))
  have k73one : K 73=1 := by
    simpa only [d73,e73one,Nat.reduceAdd,Nat.reduceDiv]
      using (show K 73=(D 73+E 73)/10 from relK (73 : Fin 228))
  have row73three := split_three (R 73) (hw3 (73 : Fin 228))
  rw [a73,b73,c73] at row73three
  have edge73three := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73three
  rw [row73three] at edge73three
  have out74 := low_three (tableFrame 73) 4 4 8 12 0 4 8
    ((R 73).drop 3) (R 74) rfl rfl (hw3 (74 : Fin 228)) edge73three
  change lowJointValue 4 8 0 ((12+K 73)/10)=
      (coeff (R 74) 0,coeff (R 74) 1) ∧
    lowJointValue 8 12 0 (K 73)=
      (coeff (R 74) 1,coeff (R 74) 2) at out74
  rw [k73one] at out74
  have a74 : coeff (R 74) 0=8 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out74.1).symm
  have b74 : coeff (R 74) 1=17 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out74.1).symm
  have c74 : coeff (R 74) 2=5 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out74.2).symm
  clear row73three edge73three out74

  have row73four := split_four (R 73) (hw4 (73 : Fin 228))
  rw [a73,b73,c73,show coeff (R 73) 3=10 from d73] at row73four
  have edge73four := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73four
  rw [row73four] at edge73four
  have fourth74 := congrArg Prod.snd
    (actual_low_value (tableFrame 73) [4,4,4,8]
      ((R 73).drop 4) ([8,8]++R 74) 12 10 0 4 8 4 rfl rfl
      (padded_four_bound 8 (R 74) (hw4 (74 : Fin 228))) edge73four)
  change lowPairValue 12 10 0 (E 73)=D 74 at fourth74
  have d74 : D 74=2 := by
    simpa only [lowPairValue,e73one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth74.symm
  clear row73four edge73four fourth74

  have row73five := split_five (R 73) (hw5 (73 : Fin 228))
  rw [a73,b73,c73,show coeff (R 73) 3=10 from d73,
    show coeff (R 73) 4=13 from f73] at row73five
  have edge73five := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73five
  rw [row73five] at edge73five
  have fifth74 := congrArg Prod.snd
    (actual_low_value (tableFrame 73) [4,4,4,8,12]
      (T 73) ([8,8]++R 74) 10 13 0 4 8 5 rfl rfl
      (padded_five_bound 8 (R 74) (hw5 (74 : Fin 228))) edge73five)
  change lowPairValue 10 13 1 (G 73)=F 74 at fifth74
  have f74 : F 74=7 := by
    simpa only [lowPairValue,zeroG73,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fifth74.symm
  clear row73five edge73five fifth74

  have row73six := split_six (R 73) (hw6 (73 : Fin 228))
  rw [a73,b73,c73,show coeff (R 73) 3=10 from d73,
    show coeff (R 73) 4=13 from f73,
    show coeff (R 73) 5=9 from x73nine] at row73six
  have edge73six := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73six
  rw [row73six] at edge73six
  have sixth74 := congrArg Prod.snd
    (actual_low_value (tableFrame 73) [4,4,4,8,12,10]
      (S 73) ([8,8]++R 74) 13 9 0 4 8 6 rfl rfl
      (padded_six_bound 8 (R 74) (hw6 (74 : Fin 228))) edge73six)
  change lowPairValue 13 9 1 (I 73)=X 74 at sixth74
  have x74nine : X 74=9 := by
    simpa only [lowPairValue,i73zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using sixth74.symm
  clear row73six edge73six sixth74

  have g74b : G 74≤1 := boundG (74 : Fin 228)
  have e74eq : E 74=(7+G 74)/10 := by
    simpa only [f74] using (show E 74=(F 74+G 74)/10 from relE (74 : Fin 228))
  have e74zero : E 74=0 := by omega
  have k74zero : K 74=0 := by
    simpa only [d74,e74zero,Nat.reduceAdd,Nat.reduceDiv]
      using (show K 74=(D 74+E 74)/10 from relK (74 : Fin 228))
  have row74three := split_three (R 74) (hw3 (74 : Fin 228))
  rw [a74,b74,c74] at row74three
  have edge74three := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74three
  rw [row74three] at edge74three
  have out75 := high_three (tableFrame 74) 8 8 17 5 0 8 16
    ((R 74).drop 3) (R 75) rfl rfl (hw3 (75 : Fin 228)) edge74three
  change highPairValue 8 8 0 ((17+(5+K 74)/10)/10)=coeff (R 75) 0 ∧
    highPairValue 8 17 0 ((5+K 74)/10)=coeff (R 75) 1 ∧
    highPairValue 17 5 0 (K 74)=coeff (R 75) 2 at out75
  rw [k74zero] at out75
  have a75 : coeff (R 75) 0=16 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.1.symm
  have b75 : coeff (R 75) 1=16 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.2.1.symm
  have c75 : coeff (R 75) 2=13 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.2.2.symm
  clear row74three edge74three out75

  have row74four := split_four (R 74) (hw4 (74 : Fin 228))
  rw [a74,b74,c74,show coeff (R 74) 3=2 from d74] at row74four
  have edge74four := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74four
  rw [row74four] at edge74four
  have fourth75 := actual_high_value (tableFrame 74) [8,8,8,17]
    ((R 74).drop 4) ([16,16]++R 75) 5 2 0 8 16 5 rfl rfl
    (padded_four_bound 16 (R 75) (hw4 (75 : Fin 228))) edge74four
  change highPairValue 5 2 1 (E 74)=D 75 at fourth75
  have d75 : D 75=7 := by
    simpa only [highPairValue,e74zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth75.symm
  clear row74four edge74four fourth75

  have row74five := split_five (R 74) (hw5 (74 : Fin 228))
  rw [a74,b74,c74,show coeff (R 74) 3=2 from d74,
    show coeff (R 74) 4=7 from f74] at row74five
  have edge74five := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74five
  rw [row74five] at edge74five
  have fifth75 := actual_high_value (tableFrame 74) [8,8,8,17,5]
    (T 74) ([16,16]++R 75) 2 7 0 8 16 6 rfl rfl
    (padded_five_bound 16 (R 75) (hw5 (75 : Fin 228))) edge74five
  change highPairValue 2 7 0 (G 74)=F 75 at fifth75
  have q74zero : (7+G 74)/10=0 := by omega
  have f75 : F 75=9 := by
    simpa only [highPairValue,q74zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fifth75.symm
  clear row74five edge74five fifth75

  have row74six := split_six (R 74) (hw6 (74 : Fin 228))
  rw [a74,b74,c74,show coeff (R 74) 3=2 from d74,
    show coeff (R 74) 4=7 from f74,
    show coeff (R 74) 5=9 from x74nine] at row74six
  have edge74six := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74six
  rw [row74six] at edge74six
  have sixth75 := actual_high_value (tableFrame 74) [8,8,8,17,5,2]
    (S 74) ([16,16]++R 75) 7 9 0 8 16 7 rfl rfl
    (padded_six_bound 16 (R 75) (hw6 (75 : Fin 228))) edge74six
  change 9+(7+(9+I 74)/10)%10=X 75 at sixth75
  have g74eq : G 74=(9+I 74)/10 := by
    simpa only [x74nine] using (show G 74=(X 74+I 74)/10 from relG (74 : Fin 228))
  rw [←g74eq] at sixth75
  have rem74 : (7+G 74)%10=7+G 74 := Nat.mod_eq_of_lt (by omega)
  rw [rem74] at sixth75
  have x75value : X 75=16+G 74 := by omega
  clear row74six edge74six sixth75

  have g75b : G 75≤1 := boundG (75 : Fin 228)
  have e75eq : E 75=(9+G 75)/10 := by
    simpa only [f75] using (show E 75=(F 75+G 75)/10 from relE (75 : Fin 228))
  have g75one : G 75=1 := by omega
  have k75zero : K 75=0 := by
    simpa only [d75,oneE75,Nat.reduceAdd,Nat.reduceDiv]
      using (show K 75=(D 75+E 75)/10 from relK (75 : Fin 228))
  have bound76 : 7<([14,14]++R (76 : Nat)).length :=
    padded_six_bound 14 (R 76) (hw6 (76 : Fin 228))
  have row75three := split_three (R 75) (hw3 (75 : Fin 228))
  rw [a75,b75,c75] at row75three
  have edge75three := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75three
  rw [row75three] at edge75three
  have head76 := actual_low_value (tableFrame 75) [16,16]
    (13::(R 75).drop 3) ([14,14]++R 76) 16 16 1 7 14 1 rfl rfl
    (by omega) edge75three
  rw [reverse_exit] at head76
  change lowJointValue 16 16 1 ((13+K 75)/10)=(14,coeff (R 76) 0) at head76
  have a76 : coeff (R 76) 0=14 := by
    simpa only [lowJointValue,lowPairValue,k75zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd head76).symm
  have pair76 := actual_low_value (tableFrame 75) [16,16,16]
    ((R 75).drop 3) ([14,14]++R 76) 16 13 1 7 14 2 rfl rfl
    (by omega) edge75three
  change lowJointValue 16 13 1 (K 75)=
    (coeff (R 76) 0,coeff (R 76) 1) at pair76
  have b76 : coeff (R 76) 1=7 := by
    simpa only [lowJointValue,lowPairValue,k75zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd pair76).symm
  clear row75three edge75three head76 pair76

  have row75four := split_four (R 75) (hw4 (75 : Fin 228))
  rw [a75,b75,c75,show coeff (R 75) 3=7 from d75] at row75four
  have edge75four := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75four
  rw [row75four] at edge75four
  have third76 := congrArg Prod.snd
    (actual_low_value (tableFrame 75) [16,16,16,16]
      ((R 75).drop 4) ([14,14]++R 76) 13 7 1 7 14 3 rfl rfl
      (by omega) edge75four)
  change lowPairValue 13 7 1 (E 75)=coeff (R 76) 2 at third76
  have c76 : coeff (R 76) 2=16 := by
    simpa only [lowPairValue,oneE75,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using third76.symm
  clear row75four edge75four third76

  have row75six := split_six (R 75) (hw6 (75 : Fin 228))
  rw [a75,b75,c75,show coeff (R 75) 3=7 from d75,
    show coeff (R 75) 4=9 from f75] at row75six
  change R 75=16::16::13::7::9::X 75::S 75 at row75six
  have edge75six := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75six
  rw [row75six] at edge75six
  have high76 := actual_low_value (tableFrame 75) [16,16,16,16,13,7]
    (S 75) ([14,14]++R 76) 9 (X 75) 1 7 14 5 rfl rfl
    (by omega) edge75six
  change lowJointValue 9 (X 75) 0 (I 75)=(D 76,F 76) at high76
  have q75one : (X 75+I 75)/10=1 :=
    (relG (75 : Fin 228)).symm.trans g75one
  have d76 : D 76=9 := by
    simpa only [lowJointValue,q75one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst high76).symm
  have fifth76 := congrArg Prod.snd high76
  change X 75%10+(X 75+I 75)%10=F 76 at fifth76
  have i75b : I 75≤1 := boundI (75 : Fin 228)
  obtain ⟨_f76value,f76lo,f76hi⟩ :=
    shifted_large_sixth (X 75) (F 76) (G 74) (I 75) g74b i75b x75value fifth76
  clear row75six edge75six high76 fifth76

  have g76b : G 76≤1 := boundG (76 : Fin 228)
  have e76eq : E 76=(F 76+G 76)/10 := relE (76 : Fin 228)
  have e76one : E 76=1 := by omega
  have k76one : K 76=1 := by
    simpa only [d76,e76one,Nat.reduceAdd,Nat.reduceDiv]
      using (show K 76=(D 76+E 76)/10 from relK (76 : Fin 228))
  have row76three := split_three (R 76) (hw3 (76 : Fin 228))
  rw [a76,b76,c76] at row76three
  have edge76three := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76three
  rw [row76three] at edge76three
  have out77 := high_three (tableFrame 0) 14 14 7 16 1 5 10
    ((R 76).drop 3) (R 77) rfl rfl (hw3 (77 : Fin 228)) edge76three
  change highPairValue 14 14 1 ((7+(16+K 76)/10)/10)=coeff (R 77) 0 ∧
    highPairValue 14 7 1 ((16+K 76)/10)=coeff (R 77) 1 ∧
    highPairValue 7 16 1 (K 76)=coeff (R 77) 2 at out77
  rw [k76one] at out77
  have a77 : coeff (R 77) 0=10 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.1.symm
  have b77 : coeff (R 77) 1=12 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.2.1.symm
  have c77 : coeff (R 77) 2=14 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.2.2.symm
  clear row76three edge76three out77

  have row76four := split_four (R 76) (hw4 (76 : Fin 228))
  rw [a76,b76,c76,show coeff (R 76) 3=9 from d76] at row76four
  have edge76four := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76four
  rw [row76four] at edge76four
  have fourth77 := actual_high_value (tableFrame 0) [14,14,14,7]
    ((R 76).drop 4) ([10,10]++R 77) 16 9 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 77) (hw4 (77 : Fin 228))) edge76four
  change highPairValue 16 9 0 (E 76)=D 77 at fourth77
  have d77 : D 77=7 := by
    simpa only [highPairValue,e76one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth77.symm
  clear row76four edge76four fourth77

  have row76five := split_five (R 76) (hw5 (76 : Fin 228))
  rw [a76,b76,c76,show coeff (R 76) 3=9 from d76] at row76five
  change R 76=14::7::16::9::F 76::T 76 at row76five
  have edge76five := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76five
  rw [row76five] at edge76five
  have fifth77 := actual_high_value (tableFrame 0) [14,14,14,7,16]
    (T 76) ([10,10]++R 77) 9 (F 76) 1 5 10 6 rfl rfl
    (padded_five_bound 10 (R 77) (hw5 (77 : Fin 228))) edge76five
  change (F 76+1)%10+(9+(F 76+G 76)/10)%10=F 77 at fifth77
  rw [←e76eq,e76one] at fifth77
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at fifth77
  have f77lo : 3≤F 77 := by omega
  have f77hi : F 77≤6 := by omega
  clear row76five edge76five fifth77
  have g77b : G 77≤1 := boundG (77 : Fin 228)
  have e77eq : E 77=(F 77+G 77)/10 := relE (77 : Fin 228)
  have e77zero : E 77=0 := by omega
  have k77zero : K 77=0 := by
    simpa only [d77,e77zero,Nat.reduceAdd,Nat.reduceDiv]
      using (show K 77=(D 77+E 77)/10 from relK (77 : Fin 228))

  have row77three := split_three (R 77) (hw3 (77 : Fin 228))
  rw [a77,b77,c77] at row77three
  have edge77three := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77three
  rw [row77three] at edge77three
  have out78 := low_three (tableFrame 1) 10 10 12 14 1 1 2
    ((R 77).drop 3) (R 78) rfl rfl (hw3 (78 : Fin 228)) edge77three
  change lowJointValue 10 12 1 ((14+K 77)/10)=
      (coeff (R 78) 0,coeff (R 78) 1) ∧
    lowJointValue 12 14 1 (K 77)=
      (coeff (R 78) 1,coeff (R 78) 2) at out78
  rw [k77zero] at out78
  have a78 : coeff (R 78) 0=2 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out78.1).symm
  have b78 : coeff (R 78) 1=6 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out78.1).symm
  have c78 : coeff (R 78) 2=9 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out78.2).symm
  clear row77three edge77three out78

  have row77four := split_four (R 77) (hw4 (77 : Fin 228))
  rw [a77,b77,c77,show coeff (R 77) 3=7 from d77] at row77four
  have edge77four := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77four
  rw [row77four] at edge77four
  have fourth78 := congrArg Prod.snd
    (actual_low_value (tableFrame 1) [10,10,10,12]
      ((R 77).drop 4) ([2,2]++R 78) 14 7 1 1 2 4 rfl rfl
      (padded_four_bound 2 (R 78) (hw4 (78 : Fin 228))) edge77four)
  change lowPairValue 14 7 1 (E 77)=D 78 at fourth78
  have d78 : D 78=15 := by
    simpa only [lowPairValue,e77zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth78.symm
  clear row77four edge77four fourth78
  have e78b : E 78≤1 := boundE (78 : Fin 228)
  have k78eq : K 78=(15+E 78)/10 := by
    simpa only [d78] using (show K 78=(D 78+E 78)/10 from relK (78 : Fin 228))
  have k78one : K 78=1 := by omega

  have row78three := split_three (R 78) (hw3 (78 : Fin 228))
  rw [a78,b78,c78] at row78three
  have edge78three := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78three
  rw [row78three] at edge78three
  have out79 := high_three (tableFrame 2) 2 2 6 9 0 2 4
    ((R 78).drop 3) (R 79) rfl rfl (hw3 (79 : Fin 228)) edge78three
  change highPairValue 2 2 0 ((6+(9+K 78)/10)/10)=coeff (R 79) 0 ∧
    highPairValue 2 6 0 ((9+K 78)/10)=coeff (R 79) 1 ∧
    highPairValue 6 9 0 (K 78)=coeff (R 79) 2 at out79
  rw [k78one] at out79
  have a79 : coeff (R 79) 0=4 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out79.1.symm
  have b79 : coeff (R 79) 1=8 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out79.2.1.symm
  have c79 : coeff (R 79) 2=16 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out79.2.2.symm
  clear row78three edge78three out79

  have row78four := split_four (R 78) (hw4 (78 : Fin 228))
  rw [a78,b78,c78,show coeff (R 78) 3=15 from d78] at row78four
  have edge78four := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78four
  rw [row78four] at edge78four
  have fourth79 := actual_high_value (tableFrame 2) [2,2,2,6]
    ((R 78).drop 4) ([4,4]++R 79) 9 15 0 2 4 5 rfl rfl
    (padded_four_bound 4 (R 79) (hw4 (79 : Fin 228))) edge78four
  change highPairValue 9 15 0 (E 78)=D 79 at fourth79
  have q78one : (15+E 78)/10=1 := by omega
  have d79 : D 79=5 := by
    simpa only [highPairValue,q78one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth79.symm
  clear row78four edge78four fourth79
  have e79b : E 79≤1 := boundE (79 : Fin 228)
  have k79eq : K 79=(5+E 79)/10 := by
    simpa only [d79] using (show K 79=(D 79+E 79)/10 from relK (79 : Fin 228))
  have k79zero : K 79=0 := by omega

  have row79three := split_three (R 79) (hw3 (79 : Fin 228))
  rw [a79,b79,c79] at row79three
  have edge79three := h 79 (by decide)
  change Accept (rightFrame (tableFrame 3) 0 4 8)
    ([4,4]++R 79) ([8,8]++R 80) at edge79three
  rw [row79three] at edge79three
  have out80 := low_three (tableFrame 3) 4 4 8 16 0 4 8
    ((R 79).drop 3) (R 80) rfl rfl (hw3 (80 : Fin 228)) edge79three
  change lowJointValue 4 8 0 ((16+K 79)/10)=
      (coeff (R 80) 0,coeff (R 80) 1) ∧
    lowJointValue 8 16 0 (K 79)=
      (coeff (R 80) 1,coeff (R 80) 2) at out80
  rw [k79zero] at out80
  have a80 : coeff (R 80) 0=8 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out80.1).symm
  have b80 : coeff (R 80) 1=17 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out80.1).symm
  have c80 : coeff (R 80) 2=12 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out80.2).symm
  clear row79three edge79three out80

  have row79four := split_four (R 79) (hw4 (79 : Fin 228))
  rw [a79,b79,c79,show coeff (R 79) 3=5 from d79] at row79four
  have edge79four := h 79 (by decide)
  change Accept (rightFrame (tableFrame 3) 0 4 8)
    ([4,4]++R 79) ([8,8]++R 80) at edge79four
  rw [row79four] at edge79four
  have fourth80 := congrArg Prod.snd
    (actual_low_value (tableFrame 3) [4,4,4,8]
      ((R 79).drop 4) ([8,8]++R 80) 16 5 0 4 8 4 rfl rfl
      (padded_four_bound 8 (R 80) (hw4 (80 : Fin 228))) edge79four)
  change 6+(5+E 79)%10=D 80 at fourth80
  have rem79 : (5+E 79)%10=5+E 79 := Nat.mod_eq_of_lt (by omega)
  rw [rem79] at fourth80
  have d80value : D 80=11+E 79 := by omega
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
  have out81 := high_three (tableFrame 4) 8 8 17 12 0 8 16
    ((R 80).drop 3) (R 81) rfl rfl (hw3 (81 : Fin 228)) edge80three
  change highPairValue 8 8 0 ((17+(12+K 80)/10)/10)=coeff (R 81) 0 ∧
    highPairValue 8 17 0 ((12+K 80)/10)=coeff (R 81) 1 ∧
    highPairValue 17 12 0 (K 80)=coeff (R 81) 2 at out81
  rw [k80one] at out81
  have a81 : coeff (R 81) 0=16 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.1.symm
  have b81 : coeff (R 81) 1=16 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.2.1.symm
  have c81 : coeff (R 81) 2=11 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.2.2.symm
  clear row80three edge80three out81

  have row80four := split_four (R 80) (hw4 (80 : Fin 228))
  rw [a80,b80,c80] at row80four
  change R 80=8::17::12::D 80::(R 80).drop 4 at row80four
  have edge80four := h 80 (by decide)
  change Accept (rightFrame (tableFrame 4) 0 8 16)
    ([8,8]++R 80) ([16,16]++R 81) at edge80four
  rw [row80four] at edge80four
  have fourth81 := actual_high_value (tableFrame 4) [8,8,8,17]
    ((R 80).drop 4) ([16,16]++R 81) 12 (D 80) 0 8 16 5 rfl rfl
    (padded_four_bound 16 (R 81) (hw4 (81 : Fin 228))) edge80four
  change (D 80+1)%10+(12+(D 80+E 80)/10)%10=D 81 at fourth81
  rw [←k80eq,k80one] at fourth81
  simp only [Nat.reduceAdd,Nat.reduceMod] at fourth81
  have cases80 : D 80=11 ∨ D 80=12 := by omega
  have small81 : D 81≤6 := by
    rcases cases80 with hd|hd <;> rw [hd] at fourth81 <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at fourth81 <;> omega
  clear row80four edge80four fourth81
  have e81b : E 81≤1 := boundE (81 : Fin 228)
  have k81eq : K 81=(D 81+E 81)/10 := relK (81 : Fin 228)
  have k81zero : K 81=0 := by omega
  exact N76RightPhaseEightyOnePrefix161611ZeroCut.right228_phase81_prefix161611_zero_impossible
    R h hw3 a81 b81 c81 k81zero

#print axioms right228_phase72_prefix261549_zero_chain_impossible
end N76RightPhaseSeventyTwoPrefix261549ZeroChainCut
