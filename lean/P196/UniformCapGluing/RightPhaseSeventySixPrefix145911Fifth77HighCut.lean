import P196.UniformCapGluing.RightPhaseEightyFourPrefix21Cut
import P196.UniformCapGluing.RightWidthConservation
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original76[14,5,9,11] cannot have actual fifth77 equal10 or11.
The same-row fifth stream forces E79=0, then the original83/84 boundary
forces E81=E83=1. The coupled original79--82 fifth stream contradicts E83=1.
Width5 follows from the displayed nonzero fifth77; no width premise is added.
The existing original84 pair21 classification and all retained supports
receive zero repeated mathematical credit. Original clocks and inlets remain.
-/
namespace N76RightPhaseSeventySixPrefix145911Fifth77HighCut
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

private theorem fifth77_high_low_small
    (f g z : Nat) (hf : f=10 ∨ f=11) (hg : g≤1)
    (he : lowPairValue 1 f 1 g=z) : z≤3 := by
  have gs : g=0 ∨ g=1 := by omega
  rcases hf with hf|hf <;> rcases gs with hgval|hgval <;>
    rw [hf,hgval] at he <;>
    simp only [lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he <;> omega

private theorem high_four_small
    (f g z : Nat) (hf : f≤4) (hg : g≤1)
    (he : highPairValue 4 f 1 g=z) : z=f+4 := by
  have q : (f+g)/10=0 := by omega
  have r : f%10=f := Nat.mod_eq_of_lt (by omega)
  simpa only [highPairValue,q,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero,Nat.zero_add,r] using he.symm

private theorem high_twelve_one_exit
    (f g z j : Nat) (hlo : 8≤f) (hhi : f≤15)
    (hg : g≤1) (hj : j≤1)
    (he : highPairValue 12 f 0 g=z) (hc : (z+j)/10=1) :
    (f=8 ∧ z=11) ∨ (f=15 ∧ z=9 ∧ j=1) := by
  have fs : f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 := by omega
  have gs : g=0 ∨ g=1 := by omega
  rcases fs with hf|hf|hf|hf|hf|hf|hf|hf <;>
    rcases gs with hgval|hgval <;>
    rw [hf,hgval] at he <;>
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he <;>
    omega

theorem right228_phase76_prefix145911_fifth77_high_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=5)
    (c76 : coeff (R 76) 2=9) (d76 : coeff (R 76) 3=11)
    (f77 : coeff (R 77) 4=10 ∨ coeff (R 77) 4=11) : False := by
  have width77 : 5≤(R (77 : Nat)).length := by
    apply Classical.byContradiction
    intro hn
    have empty : (R 77).drop 4=[] := List.drop_eq_nil_of_le (by omega)
    have zero : coeff (R 77) 4=0 := by simp [coeff,empty]
    omega
  have hw5 : ∀ p : Fin 228,5≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase R 0 h
      (77 : Fin 228) 5 width77
  have hw (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤5) (hw5 p)
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  change D 76=11 at d76
  change F 77=10 ∨ F 77=11 at f77
  have boundK (p : Fin 228) : K p≤1 := actual_suffix_bound R h p 3
  have boundE (p : Fin 228) : E p≤1 := actual_suffix_bound R h p 4
  have boundG (p : Fin 228) : G p≤1 := actual_suffix_bound R h p 5
  have relK (p : Fin 228) : K p=(D p+E p)/10 :=
    fourth_exit (R p) (hw p) (tableFrame (p.val%76)).highIn
  have relE (p : Fin 228) : E p=(F p+G p)/10 :=
    fifth_exit (R p) (hw5 p) (tableFrame (p.val%76)).highIn
  have e76b : E 76≤1 := boundE (76 : Fin 228)
  have g77b : G 77≤1 := boundG (77 : Fin 228)
  have e77eq : E 77=(F 77+G 77)/10 := relE (77 : Fin 228)
  have e77one : E 77=1 := by omega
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

  have row76four := split_four (R 76) (hw (76 : Fin 228))
  rw [a76,b76,c76] at row76four
  change R 76=14::5::9::D 76::(R 76).drop 4 at row76four
  have edge76four := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76four
  rw [row76four] at edge76four
  have fourth77 := actual_high_value (tableFrame 0) [14,14,14,5]
    ((R 76).drop 4) ([10,10]++R 77) 9 (D 76) 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 77) (hw (77 : Fin 228))) edge76four
  change D 76%10+(9+(D 76+E 76)/10)%10=D 77 at fourth77
  rw [←k76eq,k76one,d76] at fourth77
  have d77 : D 77=1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using fourth77.symm
  clear row76four edge76four fourth77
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

  have row77four := split_four (R 77) (hw (77 : Fin 228))
  rw [a77,b77,c77] at row77four
  change R 77=10::10::15::D 77::(R 77).drop 4 at row77four
  have edge77four := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77four
  rw [row77four] at edge77four
  have fourth78 := congrArg Prod.snd
    (actual_low_value (tableFrame 1) [10,10,10,10]
      ((R 77).drop 4) ([2,2]++R 78) 15 (D 77) 1 1 2 4 rfl rfl
      (padded_four_bound 2 (R 78) (hw (78 : Fin 228))) edge77four)
  change (D 77+1)%10+(D 77+E 77)%10=D 78 at fourth78
  rw [d77,e77one] at fourth78
  have d78 : D 78=4 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using fourth78.symm
  clear row77four edge77four fourth78
  have e78b : E 78≤1 := boundE (78 : Fin 228)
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

  have row78four := split_four (R 78) (hw (78 : Fin 228))
  rw [a78,b78,c78] at row78four
  change R 78=2::2::11::D 78::(R 78).drop 4 at row78four
  have edge78four := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78four
  rw [row78four] at edge78four
  have fourth79 := actual_high_value (tableFrame 2) [2,2,2,2]
    ((R 78).drop 4) ([4,4]++R 79) 11 (D 78) 0 2 4 5 rfl rfl
    (padded_four_bound 4 (R 79) (hw (79 : Fin 228))) edge78four
  change (D 78+1)%10+(11+(D 78+E 78)/10)%10=D 79 at fourth79
  rw [←k78eq,k78zero,d78] at fourth79
  have d79 : D 79=6 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using fourth79.symm
  clear row78four edge78four fourth79
  have e79b : E 79≤1 := boundE (79 : Fin 228)
  have k79eq : K 79=(D 79+E 79)/10 := relK (79 : Fin 228)
  have k79zero : K 79=0 := by omega


  have row77five := split_five (R 77) (hw5 (77 : Fin 228))
  rw [a77,b77,c77] at row77five
  change R 77=10::10::15::D 77::F 77::(R 77).drop 5 at row77five
  rw [d77] at row77five
  have edge77five := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77five
  rw [row77five] at edge77five
  have fifth78 := congrArg Prod.snd
    (actual_low_value (tableFrame 1) [10,10,10,10,15]
      ((R 77).drop 5) ([2,2]++R 78) 1 (F 77) 1 1 2 5 rfl rfl
      (padded_five_bound 2 (R 78) (hw5 (78 : Fin 228))) edge77five)
  change lowPairValue 1 (F 77) 1 (G 77)=F 78 at fifth78
  have f78small : F 78≤3 :=
    fifth77_high_low_small (F 77) (G 77) (F 78) f77 g77b fifth78
  clear row77five edge77five fifth78

  have row78five := split_five (R 78) (hw5 (78 : Fin 228))
  rw [a78,b78,c78] at row78five
  change R 78=2::2::11::D 78::F 78::(R 78).drop 5 at row78five
  rw [d78] at row78five
  have edge78five := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78five
  rw [row78five] at edge78five
  have fifth79 := actual_high_value (tableFrame 2) [2,2,2,2,11]
    ((R 78).drop 5) ([4,4]++R 79) 4 (F 78) 0 2 4 6 rfl rfl
    (padded_five_bound 4 (R 79) (hw5 (79 : Fin 228))) edge78five
  change highPairValue 4 (F 78) 1 (G 78)=F 79 at fifth79
  have g78b : G 78≤1 := boundG (78 : Fin 228)
  have f79eq : F 79=F 78+4 :=
    high_four_small (F 78) (G 78) (F 79) (by omega) g78b fifth79
  have f79range : 4≤F 79 ∧ F 79≤7 := by omega
  clear row78five edge78five fifth79
  have g79b : G 79≤1 := boundG (79 : Fin 228)
  have e79eq : E 79=(F 79+G 79)/10 := relE (79 : Fin 228)
  have e79zero : E 79=0 := by omega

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

  have row79four := split_four (R 79) (hw (79 : Fin 228))
  rw [a79,b79,c79] at row79four
  change R 79=4::4::4::D 79::(R 79).drop 4 at row79four
  have edge79four := h 79 (by decide)
  change Accept (rightFrame (tableFrame 3) 0 4 8)
    ([4,4]++R 79) ([8,8]++R 80) at edge79four
  rw [row79four] at edge79four
  have fourth80 := congrArg Prod.snd
    (actual_low_value (tableFrame 3) [4,4,4,4]
      ((R 79).drop 4) ([8,8]++R 80) 4 (D 79) 0 4 8 4 rfl rfl
      (padded_four_bound 8 (R 80) (hw (80 : Fin 228))) edge79four)
  change D 79%10+(D 79+E 79)%10=D 80 at fourth80
  rw [d79,e79zero] at fourth80
  have d80 : D 80=12 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using fourth80.symm
  clear row79four edge79four fourth80
  have e80b : E 80≤1 := boundE (80 : Fin 228)
  have k80b : K 80≤1 := boundK (80 : Fin 228)
  have k80eq : K 80=(D 80+E 80)/10 := relK (80 : Fin 228)
  have k80one : K 80=1 := by omega
  have q80zero : (8+K 80)/10=0 := by omega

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
  have a81 : coeff (R 81) 0=16 := by
    simpa only [highPairValue,q80zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.1.symm
  have b81 : coeff (R 81) 1=16 := by
    simpa only [highPairValue,q80zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.2.1.symm
  have c81 : coeff (R 81) 2=16 := by
    simpa only [highPairValue,q80zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.2.2.symm
  clear row80three edge80three out81

  have row80four := split_four (R 80) (hw (80 : Fin 228))
  rw [a80,b80,c80] at row80four
  change R 80=8::8::8::D 80::(R 80).drop 4 at row80four
  have edge80four := h 80 (by decide)
  change Accept (rightFrame (tableFrame 4) 0 8 16)
    ([8,8]++R 80) ([16,16]++R 81) at edge80four
  rw [row80four] at edge80four
  have fourth81 := actual_high_value (tableFrame 4) [8,8,8,8]
    ((R 80).drop 4) ([16,16]++R 81) 8 (D 80) 0 8 16 5 rfl rfl
    (padded_four_bound 16 (R 81) (hw (81 : Fin 228))) edge80four
  change D 80%10+(8+(D 80+E 80)/10)%10=D 81 at fourth81
  rw [←k80eq,k80one,d80] at fourth81
  have d81 : D 81=11 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using fourth81.symm
  clear row80four edge80four fourth81
  have e81b : E 81≤1 := boundE (81 : Fin 228)
  have k81b : K 81≤1 := boundK (81 : Fin 228)
  have k81eq : K 81=(D 81+E 81)/10 := relK (81 : Fin 228)
  have k81one : K 81=1 := by omega
  have q81one : (16+K 81)/10=1 := by omega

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
    lowJointValue 16 16 1 (K 81)=(coeff (R 82) 1,C 82) at out82
  have a82 : coeff (R 82) 0=14 := by
    simpa only [lowJointValue,q81one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out82.1).symm
  have b82 : coeff (R 82) 1=14 := by
    simpa only [lowJointValue,lowPairValue,q81one,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out82.1).symm
  have rem81 : (16+K 81)%10=6+K 81 := by omega
  have c82 : C 82=13+K 81 := by
    have third82 := congrArg Prod.snd out82.2
    simp only [lowJointValue,lowPairValue,rem81,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at third82
    omega
  clear row81three edge81three out82

  have row81four := split_four (R 81) (hw (81 : Fin 228))
  rw [a81,b81,c81] at row81four
  change R 81=16::16::16::D 81::(R 81).drop 4 at row81four
  have edge81four := h 81 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 7 14)
    ([16,16]++R 81) ([14,14]++R 82) at edge81four
  rw [row81four] at edge81four
  have fourth82 := congrArg Prod.snd
    (actual_low_value (tableFrame 5) [16,16,16,16]
      ((R 81).drop 4) ([14,14]++R 82) 16 (D 81) 1 7 14 4 rfl rfl
      (padded_four_bound 14 (R 82) (hw (82 : Fin 228))) edge81four)
  change (D 81+1)%10+(D 81+E 81)%10=D 82 at fourth82
  have d82 : D 82=3+E 81 := by
    have es : E 81=0 ∨ E 81=1 := by omega
    rcases es with he|he <;> rw [d81,he] at fourth82 <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at fourth82 <;> omega
  clear row81four edge81four fourth82
  have e82b : E 82≤1 := boundE (82 : Fin 228)
  have k82b : K 82≤1 := boundK (82 : Fin 228)
  have k82eq : K 82=(D 82+E 82)/10 := relK (82 : Fin 228)
  have k82zero : K 82=0 := by omega
  have q82one : (C 82+K 82)/10=1 := by omega

  have row82three := split_three (R 82) (hw3 (82 : Fin 228))
  rw [a82,b82] at row82three
  change R 82=14::14::C 82::(R 82).drop 3 at row82three
  have edge82three := h 82 (by decide)
  change Accept (rightFrame (tableFrame 6) 1 5 10)
    ([14,14]++R 82) ([10,10]++R 83) at edge82three
  rw [row82three] at edge82three
  have out83 := high_three (tableFrame 6) 14 14 14 (C 82) 1 5 10
    ((R 82).drop 3) (R 83) rfl rfl (hw3 (83 : Fin 228)) edge82three
  change highPairValue 14 14 1 ((14+(C 82+K 82)/10)/10)=coeff (R 83) 0 ∧
    highPairValue 14 14 1 ((C 82+K 82)/10)=coeff (R 83) 1 ∧
    highPairValue 14 (C 82) 1 (K 82)=C 83 at out83
  have a83 : coeff (R 83) 0=10 := by
    simpa only [highPairValue,q82one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out83.1.symm
  have b83 : coeff (R 83) 1=10 := by
    simpa only [highPairValue,q82one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out83.2.1.symm
  have rem82 : (C 82+1)%10=4+K 81 := by omega
  have c83 : C 83=9+K 81 := by
    have third83 := out83.2.2
    simp only [highPairValue,q82one,rem82,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at third83
    omega
  clear row82three edge82three out83

  have row82four := split_four (R 82) (hw (82 : Fin 228))
  rw [a82,b82] at row82four
  change R 82=14::14::C 82::D 82::(R 82).drop 4 at row82four
  have edge82four := h 82 (by decide)
  change Accept (rightFrame (tableFrame 6) 1 5 10)
    ([14,14]++R 82) ([10,10]++R 83) at edge82four
  rw [row82four] at edge82four
  have fourth83 := actual_high_value (tableFrame 6) [14,14,14,14]
    ((R 82).drop 4) ([10,10]++R 83) (C 82) (D 82) 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 83) (hw (83 : Fin 228))) edge82four
  change (D 82+(C 82+1)/10)%10+
    (C 82+(D 82+E 82)/10)%10=D 83 at fourth83
  have forward82 : (C 82+1)/10=1 := by omega
  rw [forward82,←k82eq,k82zero,c82,k81one] at fourth83
  have rem82d : (D 82+1)%10=D 82+1 := Nat.mod_eq_of_lt (by omega)
  rw [rem82d] at fourth83
  simp only [Nat.reduceAdd,Nat.reduceMod] at fourth83
  have d83 : D 83=8+E 81 := by omega
  clear row82four edge82four fourth83
  have e83b : E 83≤1 := boundE (83 : Fin 228)
  have k83b : K 83≤1 := boundK (83 : Fin 228)
  have k83eq : K 83=(D 83+E 83)/10 := relK (83 : Fin 228)


  have row83three := split_three (R 83) (hw3 (83 : Fin 228))
  rw [a83,b83] at row83three
  change R 83=10::10::C 83::(R 83).drop 3 at row83three
  have edge83three := h 83 (by decide)
  change Accept (rightFrame (tableFrame 7) 1 1 2)
    ([10,10]++R 83) ([2,2]++R 84) at edge83three
  rw [row83three] at edge83three
  have target84 : 5<([2,2]++R (84 : Nat)).length :=
    padded_four_bound 2 (R 84) (hw (84 : Fin 228))
  have pair84 := actual_low_value (tableFrame 7) [10,10,10]
    ((R 83).drop 3) ([2,2]++R 84) 10 (C 83) 1 1 2 2
    rfl rfl (by omega) edge83three
  change lowJointValue 10 (C 83) 1 (K 83)=
    (coeff (R 84) 0,coeff (R 84) 1) at pair84
  have k83one : K 83=1 := by
    by_cases hk : K 83=1
    · exact hk
    have zero83 : K 83=0 := by omega
    have pair := pair84
    rw [zero83,c83,k81one] at pair
    have a84 : coeff (R 84) 0=2 := by
      simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using (congrArg Prod.fst pair).symm
    have b84 : coeff (R 84) 1=1 := by
      simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using (congrArg Prod.snd pair).symm
    exact False.elim
      (N76RightPhaseEightyFourPrefix21Cut.right228_phase84_prefix21_impossible
        R h hw3 a84 b84)
  clear row83three edge83three pair84
  have e81one : E 81=1 := by omega
  have e83one : E 83=1 := by omega
  have d82four : D 82=4 := by omega


  have row79five := split_five (R 79) (hw5 (79 : Fin 228))
  rw [a79,b79,c79] at row79five
  change R 79=4::4::4::D 79::F 79::(R 79).drop 5 at row79five
  rw [d79] at row79five
  have edge79five := h 79 (by decide)
  change Accept (rightFrame (tableFrame 3) 0 4 8)
    ([4,4]++R 79) ([8,8]++R 80) at edge79five
  rw [row79five] at edge79five
  have fifth80 := congrArg Prod.snd
    (actual_low_value (tableFrame 3) [4,4,4,4,4]
      ((R 79).drop 5) ([8,8]++R 80) 6 (F 79) 0 4 8 5 rfl rfl
      (padded_five_bound 8 (R 80) (hw5 (80 : Fin 228))) edge79five)
  change F 79%10+(F 79+G 79)%10=F 80 at fifth80
  have rem79f : F 79%10=F 79 := Nat.mod_eq_of_lt (by omega)
  have rem79g : (F 79+G 79)%10=F 79+G 79 := Nat.mod_eq_of_lt (by omega)
  rw [rem79f,rem79g] at fifth80
  have f80range : 8≤F 80 ∧ F 80≤15 := by omega
  clear row79five edge79five fifth80

  have row80five := split_five (R 80) (hw5 (80 : Fin 228))
  rw [a80,b80,c80] at row80five
  change R 80=8::8::8::D 80::F 80::(R 80).drop 5 at row80five
  rw [d80] at row80five
  have edge80five := h 80 (by decide)
  change Accept (rightFrame (tableFrame 4) 0 8 16)
    ([8,8]++R 80) ([16,16]++R 81) at edge80five
  rw [row80five] at edge80five
  have fifth81 := actual_high_value (tableFrame 4) [8,8,8,8,8]
    ((R 80).drop 5) ([16,16]++R 81) 12 (F 80) 0 8 16 6 rfl rfl
    (padded_five_bound 16 (R 81) (hw5 (81 : Fin 228))) edge80five
  change highPairValue 12 (F 80) 0 (G 80)=F 81 at fifth81
  have g80b : G 80≤1 := boundG (80 : Fin 228)
  have g81b : G 81≤1 := boundG (81 : Fin 228)
  have e81eq : E 81=(F 81+G 81)/10 := relE (81 : Fin 228)
  have carry81 : (F 81+G 81)/10=1 := by omega
  have fifthCases :=
    high_twelve_one_exit (F 80) (G 80) (F 81) (G 81)
      f80range.1 f80range.2 g80b g81b fifth81 carry81
  clear row80five edge80five fifth81

  have row81five := split_five (R 81) (hw5 (81 : Fin 228))
  rw [a81,b81,c81] at row81five
  change R 81=16::16::16::D 81::F 81::(R 81).drop 5 at row81five
  rw [d81] at row81five
  have edge81five := h 81 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 7 14)
    ([16,16]++R 81) ([14,14]++R 82) at edge81five
  rw [row81five] at edge81five
  have fifth82 := congrArg Prod.snd
    (actual_low_value (tableFrame 5) [16,16,16,16,16]
      ((R 81).drop 5) ([14,14]++R 82) 11 (F 81) 1 7 14 5 rfl rfl
      (padded_five_bound 14 (R 82) (hw5 (82 : Fin 228))) edge81five)
  change (F 81+1)%10+(F 81+G 81)%10=F 82 at fifth82
  have f82small : F 82≤4 := by
    rcases fifthCases with ⟨_,hf⟩|⟨_,hf,hg⟩
    · have gs : G 81=0 ∨ G 81=1 := by omega
      rcases gs with hg|hg <;> rw [hf,hg] at fifth82 <;>
        simp only [Nat.reduceAdd,Nat.reduceMod] at fifth82 <;> omega
    · rw [hf,hg] at fifth82
      simp only [Nat.reduceAdd,Nat.reduceMod] at fifth82
      omega
  clear row81five edge81five fifth82

  have row82five := split_five (R 82) (hw5 (82 : Fin 228))
  rw [a82,b82] at row82five
  change R 82=14::14::C 82::D 82::F 82::(R 82).drop 5 at row82five
  rw [c82,k81one,d82four] at row82five
  have edge82five := h 82 (by decide)
  change Accept (rightFrame (tableFrame 6) 1 5 10)
    ([14,14]++R 82) ([10,10]++R 83) at edge82five
  rw [row82five] at edge82five
  have fifth83 := actual_high_value (tableFrame 6) [14,14,14,14,14]
    ((R 82).drop 5) ([10,10]++R 83) 4 (F 82) 1 5 10 6 rfl rfl
    (padded_five_bound 10 (R 83) (hw5 (83 : Fin 228))) edge82five
  change highPairValue 4 (F 82) 1 (G 82)=F 83 at fifth83
  have g82b : G 82≤1 := boundG (82 : Fin 228)
  have f83eq : F 83=F 82+4 :=
    high_four_small (F 82) (G 82) (F 83) f82small g82b fifth83
  clear row82five edge82five fifth83
  have g83b : G 83≤1 := boundG (83 : Fin 228)
  have e83eq : E 83=(F 83+G 83)/10 := relE (83 : Fin 228)
  omega

#print axioms right228_phase76_prefix145911_fifth77_high_impossible
end N76RightPhaseSeventySixPrefix145911Fifth77HighCut
