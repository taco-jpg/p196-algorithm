import P196.UniformCapGluing.RightPhaseSeventySixPrefix1459129Cut
import P196.UniformCapGluing.RightWidthConservation

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original74 prefix[8,17,4,14,9] cannot have both actual drop5 reverse
exits equal1 at74 and75. The target exit at75 derives width6 from its
nonempty suffix; no additional width premise is introduced.
The exact sixth-column high74 and moving75 projections feed the separate
original76 prefix[14,5,9,12,9] cut. Copied supports receive zero repeat credit.
-/
namespace N76RightPhaseSeventyFourPrefix8174149NoOneFifth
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

theorem right228_phase74_prefix8174149_no_double_one_fifth
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,5≤(R p).length)
    (a74 : coeff (R 74) 0=8) (b74 : coeff (R 74) 1=17)
    (c74 : coeff (R 74) 2=4) (d74 : coeff (R 74) 3=14)
    (f74 : coeff (R 74) 4=9)
    (oneG74 : exitCarry ((R 74).drop 5).reverse (tableFrame 74).highIn=1)
    (oneG75 : exitCarry ((R 75).drop 5).reverse (tableFrame 75).highIn=1) :
    False := by
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let X := fun t : Nat => coeff (R t) 5
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  change G 74=1 at oneG74
  change G 75=1 at oneG75
  have width75 : 6≤(R 75).length := by
    cases ht : (R 75).drop 5 with
    | nil =>
        have impossible := oneG75
        change exitCarry ((R 75).drop 5).reverse 0=1 at impossible
        simp [ht,exitCarry] at impossible
    | cons a T =>
        have lengthEq := congrArg List.length ht
        simp only [List.length_drop,List.length_cons] at lengthEq
        omega
  have hw6 : ∀ p : Fin 228,6≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase
      R 0 h (75 : Fin 228) 6 width75
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤5) (hw p)
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤5) (hw p)
  have relK (p : Fin 228) : K p=(D p+E p)/10 :=
    fourth_exit (R p) (hw4 p) (tableFrame (p.val%76)).highIn
  have relE (p : Fin 228) : E p=(F p+G p)/10 :=
    fifth_exit (R p) (hw p) (tableFrame (p.val%76)).highIn
  have relG (p : Fin 228) : G p=(X p+I p)/10 :=
    sixth_exit (R p) (hw6 p) (tableFrame (p.val%76)).highIn
  have d74v : D 74=14 := d74
  have f74v : F 74=9 := f74
  have e74eq : E 74=(F 74+G 74)/10 := relE (74 : Fin 228)
  have e74one : E 74=1 := by
    simpa only [f74v,oneG74,Nat.reduceAdd,Nat.reduceDiv] using e74eq
  have k74eq : K 74=(D 74+E 74)/10 := relK (74 : Fin 228)
  have k74one : K 74=1 := by
    simpa only [d74v,e74one,Nat.reduceAdd,Nat.reduceDiv] using k74eq

  have row74three := split_three (R 74) (hw3 (74 : Fin 228))
  rw [a74,b74,c74] at row74three
  have edge74three := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74three
  rw [row74three] at edge74three
  have out75 := high_three (tableFrame 74) 8 8 17 4 0 8 16
    ((R 74).drop 3) (R 75) rfl rfl (hw3 (75 : Fin 228)) edge74three
  change highPairValue 8 8 0 ((17+(4+K 74)/10)/10)=coeff (R 75) 0 ∧
    highPairValue 8 17 0 ((4+K 74)/10)=coeff (R 75) 1 ∧
    highPairValue 17 4 0 (K 74)=coeff (R 75) 2 at out75
  rw [k74one] at out75
  have a75 : coeff (R 75) 0=16 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.1.symm
  have b75 : coeff (R 75) 1=16 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.2.1.symm
  have c75 : coeff (R 75) 2=12 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.2.2.symm
  clear row74three edge74three out75

  have row74four := split_four (R 74) (hw4 (74 : Fin 228))
  rw [a74,b74,c74,d74] at row74four
  have edge74four := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74four
  rw [row74four] at edge74four
  have fourth75 := actual_high_value (tableFrame 74) [8,8,8,17]
    ((R 74).drop 4) ([16,16]++R 75) 4 14 0 8 16 5 rfl rfl
    (padded_four_bound 16 (R 75) (hw4 (75 : Fin 228))) edge74four
  change highPairValue 4 14 1 (E 74)=D 75 at fourth75
  have d75 : D 75=9 := by
    simpa only [highPairValue,e74one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth75.symm
  clear row74four edge74four fourth75

  have row74five := split_five (R 74) (hw (74 : Fin 228))
  rw [a74,b74,c74,d74,f74] at row74five
  have edge74five := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74five
  rw [row74five] at edge74five
  have fifth75 := actual_high_value (tableFrame 74) [8,8,8,17,4]
    ((R 74).drop 5) ([16,16]++R 75) 14 9 0 8 16 6 rfl rfl
    (padded_five_bound 16 (R 75) (hw (75 : Fin 228))) edge74five
  change highPairValue 14 9 0 (G 74)=F 75 at fifth75
  have f75v : F 75=5 := by
    simpa only [highPairValue,oneG74,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fifth75.symm
  clear row74five edge74five fifth75

  have row74six := split_six (R 74) (hw6 (74 : Fin 228))
  rw [a74,b74,c74,d74,f74] at row74six
  change R 74=8::17::4::14::9::X 74::(R 74).drop 6 at row74six
  have x74bound : X 74≤18 := by
    have hb := (h 74 (by decide)).1
    change bounded ([8,8]++R 74) at hb
    exact hb (X 74) (by rw [row74six]; simp)
  have edge74six := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74six
  rw [row74six] at edge74six
  have sixth75 := actual_high_value (tableFrame 74) [8,8,8,17,4,14]
    ((R 74).drop 6) ([16,16]++R 75) 9 (X 74) 0 8 16 7 rfl rfl
    (padded_six_bound 16 (R 75) (hw6 (75 : Fin 228))) edge74six
  change (X 74+1)%10+(9+(X 74+I 74)/10)%10=X 75 at sixth75
  have g74eq : G 74=(X 74+I 74)/10 := relG (74 : Fin 228)
  have g75eq : G 75=(X 75+I 75)/10 := relG (75 : Fin 228)
  have i74b : I 74≤1 := actual_suffix_bound R h (74 : Fin 228) 6
  have i75b : I 75≤1 := actual_suffix_bound R h (75 : Fin 228) 6
  rw [←g74eq,oneG74] at sixth75
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at sixth75
  have x75hi : X 75≤9 := by
    have hm := Nat.mod_lt (X 74+1) (by decide : 0<10)
    omega
  have x75nine : X 75=9 := by omega
  have i75one : I 75=1 := by omega
  have q74 : (X 74+1)/10=1 := by omega
  have mod74 := Nat.mod_add_div (X 74+1) 10
  rw [q74] at mod74
  simp only [Nat.mul_one] at mod74
  have x74eighteen : X 74=18 := by omega
  clear row74six edge74six sixth75

  have e75eq : E 75=(F 75+G 75)/10 := relE (75 : Fin 228)
  have e75zero : E 75=0 := by
    simpa only [f75v,oneG75,Nat.reduceAdd,Nat.reduceDiv] using e75eq
  have k75eq : K 75=(D 75+E 75)/10 := relK (75 : Fin 228)
  have k75zero : K 75=0 := by
    simpa only [d75,e75zero,Nat.reduceAdd,Nat.reduceDiv] using k75eq

  have row75three := split_three (R 75) (hw3 (75 : Fin 228))
  rw [a75,b75,c75] at row75three
  have edge75three := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75three
  rw [row75three] at edge75three
  have target76 : 5<([14,14]++R (76 : Nat)).length :=
    padded_four_bound 14 (R 76) (hw4 (76 : Fin 228))
  have pair76 := actual_low_value (tableFrame 75) [16,16,16]
    ((R 75).drop 3) ([14,14]++R 76) 16 12 1 7 14 2
    rfl rfl (by omega) edge75three
  change lowJointValue 16 12 1 (K 75)=
    (coeff (R 76) 0,coeff (R 76) 1) at pair76
  rw [k75zero] at pair76
  have a76 : coeff (R 76) 0=14 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair76).symm
  have b76 : coeff (R 76) 1=5 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd pair76).symm
  clear row75three edge75three pair76

  have row75four := split_four (R 75) (hw4 (75 : Fin 228))
  rw [a75,b75,c75,show coeff (R 75) 3=9 from d75] at row75four
  have edge75four := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75four
  rw [row75four] at edge75four
  have third76 := congrArg Prod.snd
    (actual_low_value (tableFrame 75) [16,16,16,16]
      ((R 75).drop 4) ([14,14]++R 76) 12 9 1 7 14 3
      rfl rfl (by omega) edge75four)
  change lowPairValue 12 9 1 (E 75)=coeff (R 76) 2 at third76
  have c76 : coeff (R 76) 2=9 := by
    simpa only [lowPairValue,e75zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using third76.symm
  clear row75four edge75four third76

  have row75five := split_five (R 75) (hw (75 : Fin 228))
  rw [a75,b75,c75,show coeff (R 75) 3=9 from d75,
    show coeff (R 75) 4=5 from f75v] at row75five
  have edge75five := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75five
  rw [row75five] at edge75five
  have fourth76 := congrArg Prod.snd
    (actual_low_value (tableFrame 75) [16,16,16,16,12]
      ((R 75).drop 5) ([14,14]++R 76) 9 5 1 7 14 4
      rfl rfl target76 edge75five)
  change lowPairValue 9 5 1 (G 75)=coeff (R 76) 3 at fourth76
  have d76 : coeff (R 76) 3=12 := by
    simpa only [lowPairValue,oneG75,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth76.symm
  clear row75five edge75five fourth76

  have row75six := split_six (R 75) (hw6 (75 : Fin 228))
  rw [a75,b75,c75,show coeff (R 75) 3=9 from d75,
    show coeff (R 75) 4=5 from f75v,show coeff (R 75) 5=9 from x75nine] at row75six
  have edge75six := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75six
  rw [row75six] at edge75six
  have fifth76 := congrArg Prod.snd
    (actual_low_value (tableFrame 75) [16,16,16,16,12,9]
      ((R 75).drop 6) ([14,14]++R 76) 5 9 1 7 14 5
      rfl rfl (padded_five_bound 14 (R 76) (hw (76 : Fin 228))) edge75six)
  change lowPairValue 5 9 1 (I 75)=coeff (R 76) 4 at fifth76
  have f76 : coeff (R 76) 4=9 := by
    simpa only [lowPairValue,i75one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fifth76.symm
  exact N76RightPhaseSeventySixPrefix1459129Cut.right228_phase76_prefix1459129_impossible
    R h hw a76 b76 c76 d76 f76

#print axioms right228_phase74_prefix8174149_no_double_one_fifth
end N76RightPhaseSeventyFourPrefix8174149NoOneFifth
