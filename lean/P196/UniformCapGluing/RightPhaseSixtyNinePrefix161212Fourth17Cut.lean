import P196.UniformCapGluing.RightPhaseSeventyOnePrefix101112One71

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original actual69[16,12,12,17] is impossible under the same actual Right228
hypothesis and row widths at least four. The fourth strip gives
D70=15+E69, D71=12+E69, D72=5+2*E69+E71 and hence D73>=11.
The existing original71 later-carry theorem instead forces K73=0.
Actual suffix exits and original69--72 frames are retained throughout.
Ten routine supports and the retained first-three flow receive zero new
mathematical credit. No new head76 lemma, rank graph or finite search is used.
This theorem does not exclude fourth69=18 or decide existence of a full cap.
-/
namespace N76RightPhaseSixtyNinePrefix161212Fourth17Cut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection N76RightLowJointProjection
open N76RightLowPairProjection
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

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem padded_three_bound
    (u : Nat) (V : List Nat) (hw : 3≤V.length) :
    4<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem padded_four_bound
    (u : Nat) (V : List Nat) (hw : 4≤V.length) :
    5<([u,u]++V).length := by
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

private theorem fourth_exit (V : List Nat) (hw : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  match V with
  | a::b::c::d::T => exact reverse_exit d T i
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw


theorem right228_phase69_prefix161212_fourth17_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a69 : coeff (R 69) 0=16) (b69 : coeff (R 69) 1=12)
    (c69 : coeff (R 69) 2=12) (d69 : coeff (R 69) 3=17) :
    False := by
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let S := fun t : Nat => (R t).drop 3
  let T := fun t : Nat => (R t).drop 4
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  let E := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  change D 69=17 at d69
  have e69b : E 69≤1 := actual_suffix_bound R h (69 : Fin 228) 4
  have e70b : E 70≤1 := actual_suffix_bound R h (70 : Fin 228) 4
  have e71b : E 71≤1 := actual_suffix_bound R h (71 : Fin 228) 4
  have e72b : E 72≤1 := actual_suffix_bound R h (72 : Fin 228) 4
  have e73b : E 73≤1 := actual_suffix_bound R h (73 : Fin 228) 4
  have k69b : K 69≤1 := actual_suffix_bound R h (69 : Fin 228) 3
  have k70b : K 70≤1 := actual_suffix_bound R h (70 : Fin 228) 3
  have rel69 : K 69=(D 69+E 69)/10 :=
    fourth_exit (R 69) (hw (69 : Fin 228)) _
  have one69 : K 69=1 := by omega
  have row69 := split_three (R 69) (hw3 (69 : Fin 228))
  rw [a69,b69,c69] at row69
  change R 69=16::12::12::S 69 at row69
  have edge69 := h 69 (by decide)
  change Accept (rightFrame (tableFrame 69) 1 7 14)
    ([16,16]++R 69) ([14,14]++R 70) at edge69
  rw [row69] at edge69
  have q69one : (12+K 69)/10=1 := by omega
  have rem69 : (12+K 69)%10=3 := by omega
  have target70 : 4<([14,14]++R (70 : Nat)).length :=
    padded_three_bound 14 (R 70) (hw3 (70 : Fin 228))
  have pair70 := actual_low_value (tableFrame 69) [16,16]
    (12::S 69) ([14,14]++R 70) 16 12 1 7 14 2 rfl rfl
    (by omega) edge69
  rw [reverse_exit] at pair70
  change lowJointValue 16 12 1 ((12+K 69)/10)=
    (coeff (R 70) 0,coeff (R 70) 1) at pair70
  have a70 : coeff (R 70) 0=14 := by
    simpa only [lowJointValue,q69one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair70).symm
  have b70 : coeff (R 70) 1=6 := by
    simpa only [lowJointValue,lowPairValue,q69one,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd pair70).symm
  have last70 := actual_low_value (tableFrame 69) [16,16,16]
    (S 69) ([14,14]++R 70) 12 12 1 7 14 3 rfl rfl
    target70 edge69
  change lowJointValue 12 12 1 (K 69)=(coeff (R 70) 1,C 70) at last70
  have c70 : C 70=6 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,rem69] using (congrArg Prod.snd last70).symm
  clear row69 edge69 pair70 last70

  have row70 := split_three (R 70) (hw3 (70 : Fin 228))
  rw [a70,b70] at row70
  change R 70=14::6::C 70::S 70 at row70
  have edge70 := h 70 (by decide)
  change Accept (rightFrame (tableFrame 70) 1 5 10)
    ([14,14]++R 70) ([10,10]++R 71) at edge70
  rw [row70] at edge70
  let Q70 := (C 70+K 70)/10
  have q70zero : Q70=0 := by
    dsimp only [Q70]
    omega
  have rem70 : C 70%10=C 70 := Nat.mod_eq_of_lt (by omega)
  have out71 := high_three (tableFrame 70) 14 14 6 (C 70) 1 5 10
    (S 70) (R 71) rfl rfl (hw3 (71 : Fin 228)) edge70
  change highPairValue 14 14 1 ((6+Q70)/10)=coeff (R 71) 0 ∧
    highPairValue 14 6 1 Q70=coeff (R 71) 1 ∧
    highPairValue 6 (C 70) 1 (K 70)=C 71 at out71
  have a71 : coeff (R 71) 0=10 := by
    simpa only [highPairValue,q70zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out71.1.symm
  have b71 : coeff (R 71) 1=11 := by
    simpa only [highPairValue,q70zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out71.2.1.symm
  have third71 := out71.2.2
  change C 70%10+(6+Q70)%10=C 71 at third71
  simp only [q70zero,rem70,Nat.reduceAdd,Nat.reduceMod] at third71
  have c71 : C 71=12 := by omega
  clear row70 edge70 out71

  have c71coeff : coeff (R 71) 2=12 := c71

  have row69four := split_four (R 69) (hw (69 : Fin 228))
  rw [a69,b69,c69] at row69four
  change R 69=16::12::12::D 69::T 69 at row69four
  have edge69four := h 69 (by decide)
  change Accept (rightFrame (tableFrame 69) 1 7 14)
    ([16,16]++R 69) ([14,14]++R 70) at edge69four
  rw [row69four] at edge69four
  have fourth70 := congrArg Prod.snd
    (actual_low_value (tableFrame 69) [16,16,16,12] (T 69)
      ([14,14]++R 70) 12 (D 69) 1 7 14 4 rfl rfl
      (padded_four_bound 14 (R 70) (hw (70 : Fin 228))) edge69four)
  change (D 69+1)%10+(D 69+E 69)%10=D 70 at fourth70
  have rem69fourth : (17+E 69)%10=7+E 69 := by omega
  have d70eq : D 70=15+E 69 := by
    simp only [d69,rem69fourth,Nat.reduceAdd,Nat.reduceMod] at fourth70
    omega
  clear row69four edge69four fourth70

  have row70four := split_four (R 70) (hw (70 : Fin 228))
  rw [a70,b70,show coeff (R 70) 2=6 from c70] at row70four
  change R 70=14::6::6::D 70::T 70 at row70four
  have edge70four := h 70 (by decide)
  change Accept (rightFrame (tableFrame 70) 1 5 10)
    ([14,14]++R 70) ([10,10]++R 71) at edge70four
  rw [row70four] at edge70four
  have fourth71 := actual_high_value (tableFrame 70) [14,14,14,6]
    (T 70) ([10,10]++R 71) 6 (D 70) 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 71) (hw (71 : Fin 228))) edge70four
  change D 70%10+(6+(D 70+E 70)/10)%10=D 71 at fourth71
  have q70fourth : (D 70+E 70)/10=1 := by omega
  have rem70fourth : D 70%10=D 70-10 := by omega
  have d71eq : D 71=12+E 69 := by
    simp only [q70fourth,rem70fourth,Nat.reduceAdd,Nat.reduceMod] at fourth71
    omega
  clear row70four edge70four fourth71
  have rel71 : K 71=(D 71+E 71)/10 :=
    fourth_exit (R 71) (hw (71 : Fin 228)) _
  have one71 : K 71=1 := by omega
  have later :=
    N76RightPhaseSeventyOnePrefix101112One71.right228_phase71_prefix101112_one71_later_carries
      R h hw3 a71 b71 c71coeff one71
  have zero73 : K 73=0 := later.1

  have row71 := split_three (R 71) (hw3 (71 : Fin 228))
  rw [a71,b71,c71coeff] at row71
  change R 71=10::11::12::S 71 at row71
  have edge71 := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71
  rw [row71] at edge71
  have target72 : 4<([2,2]++R (72 : Nat)).length :=
    padded_three_bound 2 (R 72) (hw3 (72 : Fin 228))
  have pair72 := actual_low_value (tableFrame 71) [10,10]
    (12::S 71) ([2,2]++R 72) 10 11 1 1 2 2 rfl rfl
    (by omega) edge71
  rw [reverse_exit] at pair72
  change lowJointValue 10 11 1 ((12+K 71)/10)=
    (coeff (R 72) 0,coeff (R 72) 1) at pair72
  have a72 : coeff (R 72) 0=2 := by
    simpa only [lowJointValue,one71,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair72).symm
  have b72 : coeff (R 72) 1=4 := by
    simpa only [lowJointValue,lowPairValue,one71,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd pair72).symm
  have last72 := actual_low_value (tableFrame 71) [10,10,10]
    (S 71) ([2,2]++R 72) 11 12 1 1 2 3 rfl rfl target72 edge71
  change lowJointValue 11 12 1 (K 71)=(coeff (R 72) 1,C 72) at last72
  have c72 : C 72=6 := by
    simpa only [lowJointValue,lowPairValue,one71,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd last72).symm
  clear row71 edge71 pair72 last72

  have row71four := split_four (R 71) (hw (71 : Fin 228))
  rw [a71,b71,c71coeff] at row71four
  change R 71=10::11::12::D 71::T 71 at row71four
  have edge71four := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71four
  rw [row71four] at edge71four
  have fourth72 := congrArg Prod.snd
    (actual_low_value (tableFrame 71) [10,10,10,11] (T 71)
      ([2,2]++R 72) 12 (D 71) 1 1 2 4 rfl rfl
      (padded_four_bound 2 (R 72) (hw (72 : Fin 228))) edge71four)
  change (D 71+1)%10+(D 71+E 71)%10=D 72 at fourth72
  have rem71left : (D 71+1)%10+10=D 71+1 := by omega
  have rem71right : (D 71+E 71)%10+10=D 71+E 71 := by omega
  have d72eq : D 72=5+2*E 69+E 71 := by omega
  clear row71four edge71four fourth72

  have row72four := split_four (R 72) (hw (72 : Fin 228))
  rw [a72,b72,show coeff (R 72) 2=6 from c72] at row72four
  change R 72=2::4::6::D 72::T 72 at row72four
  have edge72four := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72four
  rw [row72four] at edge72four
  have fourth73 := actual_high_value (tableFrame 72) [2,2,2,4]
    (T 72) ([4,4]++R 73) 6 (D 72) 0 2 4 5 rfl rfl
    (padded_four_bound 4 (R 73) (hw (73 : Fin 228))) edge72four
  change D 72%10+(6+(D 72+E 72)/10)%10=D 73 at fourth73
  have q72fourth : (D 72+E 72)/10≤1 := by omega
  have rem72fourth : (6+(D 72+E 72)/10)%10=6+(D 72+E 72)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [rem72fourth] at fourth73
  have d73eq : D 73=D 72%10+6+(D 72+E 72)/10 := by
    simpa only [Nat.add_assoc] using fourth73.symm
  clear row72four edge72four fourth73
  have rel73 : K 73=(D 73+E 73)/10 :=
    fourth_exit (R 73) (hw (73 : Fin 228)) _
  have d73upper : D 73≤9 := by omega
  have d72bounds : 5≤D 72 ∧ D 72≤8 := by omega
  have rem72 : D 72%10=D 72 := Nat.mod_eq_of_lt (by omega)
  have q72zero : (D 72+E 72)/10=0 := by omega
  rw [rem72,q72zero] at d73eq
  omega

end N76RightPhaseSixtyNinePrefix161212Fourth17Cut

#print axioms N76RightPhaseSixtyNinePrefix161212Fourth17Cut.right228_phase69_prefix161212_fourth17_impossible
