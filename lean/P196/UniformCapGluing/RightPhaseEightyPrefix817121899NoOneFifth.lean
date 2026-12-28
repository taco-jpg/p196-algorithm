import P196.UniformCapGluing.RightPhaseEightyFourPrefix20010Cut
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The actual original80 prefix[8,17,12,18,9,9] cannot have drop5 exit one.
The actual80--83 six-column bridge and moving83--84 projections force
the already proposed original84 prefix[2,0,0,10] obstruction.
No free suffix-carry assignment is treated as an actual cap witness.
-/
namespace N76RightPhaseEightyPrefix817121899NoOneFifth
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

private theorem sixth_exit (V : List Nat) (hv : 6≤V.length) (hi : Nat) :
    exitCarry (V.drop 5).reverse hi=
      (coeff V 5+exitCarry (V.drop 6).reverse hi)/10 := by
  have tail : V.drop 5=coeff V 5::V.drop 6 := by
    rw [split_six V hv]
    rfl
  rw [tail,reverse_exit]

private theorem high_six
    (f : CapFrame) (u a b c d e x l digit v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=1) (hm : f.targetLeft.length=0)
    (hz : 6≤Z.length)
    (he : Accept (rightFrame f l digit v)
      (u::u::a::b::c::d::e::x::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    highPairValue u a (exitCarry [u] l) ((b+(c+(d+(e+(x+k)/10)/10)/10)/10)/10)=coeff Z 0 ∧
    highPairValue a b (exitCarry [u,u] l) ((c+(d+(e+(x+k)/10)/10)/10)/10)=coeff Z 1 ∧
    highPairValue b c (exitCarry [u,u,a] l) ((d+(e+(x+k)/10)/10)/10)=coeff Z 2 ∧
    highPairValue c d (exitCarry [u,u,a,b] l) ((e+(x+k)/10)/10)=coeff Z 3 ∧
    highPairValue d e (exitCarry [u,u,a,b,c] l) ((x+k)/10)=coeff Z 4 ∧
    highPairValue e x (exitCarry [u,u,a,b,c,d] l) (k)=coeff Z 5 := by
  have bound : 7<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_high_value f [u] (b::c::d::e::x::T) ([v,v]++Z)
    u a l digit v 2 hh
    (by simpa only [hm] using (show ([u] : List Nat).length+1=0+2 from rfl))
    (by omega) he
  rw [reverse_exit,reverse_exit,reverse_exit,reverse_exit,reverse_exit] at h0
  have h1 := actual_high_value f [u,u] (c::d::e::x::T) ([v,v]++Z)
    a b l digit v 3 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length+1=0+3 from rfl))
    (by omega) he
  rw [reverse_exit,reverse_exit,reverse_exit,reverse_exit] at h1
  have h2 := actual_high_value f [u,u,a] (d::e::x::T) ([v,v]++Z)
    b c l digit v 4 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length+1=0+4 from rfl))
    (by omega) he
  rw [reverse_exit,reverse_exit,reverse_exit] at h2
  have h3 := actual_high_value f [u,u,a,b] (e::x::T) ([v,v]++Z)
    c d l digit v 5 hh
    (by simpa only [hm] using (show ([u,u,a,b] : List Nat).length+1=0+5 from rfl))
    (by omega) he
  rw [reverse_exit,reverse_exit] at h3
  have h4 := actual_high_value f [u,u,a,b,c] (x::T) ([v,v]++Z)
    d e l digit v 6 hh
    (by simpa only [hm] using (show ([u,u,a,b,c] : List Nat).length+1=0+6 from rfl))
    (by omega) he
  rw [reverse_exit] at h4
  have h5 := actual_high_value f [u,u,a,b,c,d] T ([v,v]++Z)
    e x l digit v 7 hh
    (by simpa only [hm] using (show ([u,u,a,b,c,d] : List Nat).length+1=0+7 from rfl))
    bound he
  exact ⟨h0,h1,h2,h3,h4,h5⟩

private theorem low_six
    (f : CapFrame) (u a b c d e x l digit v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=0) (hm : f.targetLeft.length=0)
    (hz : 6≤Z.length)
    (he : Accept (rightFrame f l digit v)
      (u::u::a::b::c::d::e::x::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    lowJointValue a b (exitCarry [u,u] l) ((c+(d+(e+(x+k)/10)/10)/10)/10)=
      (coeff Z 0,coeff Z 1) ∧
    lowJointValue c d (exitCarry [u,u,a,b] l) ((e+(x+k)/10)/10)=
      (coeff Z 2,coeff Z 3) ∧
    lowJointValue e x (exitCarry [u,u,a,b,c,d] l) (k)=
      (coeff Z 4,coeff Z 5) := by
  have bound : 7<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_low_value f [u,u] (c::d::e::x::T) ([v,v]++Z)
    a b l digit v 2 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length=0+2 from rfl))
    (by omega) he
  rw [reverse_exit,reverse_exit,reverse_exit,reverse_exit] at h0
  have h2 := actual_low_value f [u,u,a,b] (e::x::T) ([v,v]++Z)
    c d l digit v 4 hh
    (by simpa only [hm] using (show ([u,u,a,b] : List Nat).length=0+4 from rfl))
    (by omega) he
  rw [reverse_exit,reverse_exit] at h2
  have h4 := actual_low_value f [u,u,a,b,c,d] T ([v,v]++Z)
    e x l digit v 6 hh
    (by simpa only [hm] using (show ([u,u,a,b,c,d] : List Nat).length=0+6 from rfl))
    (by omega) he
  exact ⟨h0,h2,h4⟩

theorem right228_phase80_prefix817121899_one_fifth_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,6≤(R p).length)
    (a80 : coeff (R 80) 0=8) (b80 : coeff (R 80) 1=17)
    (c80 : coeff (R 80) 2=12) (d80 : coeff (R 80) 3=18)
    (f80 : coeff (R 80) 4=9) (x80 : coeff (R 80) 5=9)
    (g80 : exitCarry ((R 80).drop 5).reverse (tableFrame 4).highIn=1) : False := by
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
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤6) (hw p)
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤6) (hw p)
  have hw5 (p : Fin 228) : 5≤(R p).length :=
    Nat.le_trans (by decide : 5≤6) (hw p)
  have ib (p : Fin 228) : I p≤1 := actual_suffix_bound R h p 6
  have relG (p : Fin 228) : G p=(X p+I p)/10 :=
    sixth_exit (R p) (hw p) (tableFrame (p.val%76)).highIn
  have relE (p : Fin 228) : E p=(F p+G p)/10 :=
    fifth_exit (R p) (hw5 p) (tableFrame (p.val%76)).highIn
  have relK (p : Fin 228) : K p=(D p+E p)/10 :=
    fourth_exit (R p) (hw4 p) (tableFrame (p.val%76)).highIn
  change D 80=18 at d80
  change F 80=9 at f80
  change X 80=9 at x80
  change G 80=1 at g80
  have i80bound : I 80≤1 := ib (80 : Fin 228)
  have g80rel : G 80=(X 80+I 80)/10 := relG (80 : Fin 228)
  have i80 : I 80=1 := by
    rw [g80,x80] at g80rel
    omega

  have row80 := split_six (R 80) (hw (80 : Fin 228))
  change R 80=coeff (R 80) 0::coeff (R 80) 1::coeff (R 80) 2::
    D 80::F 80::X 80::(R 80).drop 6 at row80
  rw [a80,b80,c80,d80,f80,x80] at row80
  have edge80 := h 80 (by decide)
  change Accept (rightFrame (tableFrame 4) 0 8 16)
    ([8,8]++R 80) ([16,16]++R 81) at edge80
  rw [row80] at edge80
  have out81 := high_six (tableFrame 4) 8 8 17 12 18 9 9 0 8 16
    ((R 80).drop 6) (R 81) rfl rfl (hw (81 : Fin 228)) edge80
  change highPairValue 8 8 0 ((17+(12+(18+(9+(9+I 80)/10)/10)/10)/10)/10)=coeff (R 81) 0 ∧
    highPairValue 8 17 0 ((12+(18+(9+(9+I 80)/10)/10)/10)/10)=coeff (R 81) 1 ∧
    highPairValue 17 12 0 ((18+(9+(9+I 80)/10)/10)/10)=coeff (R 81) 2 ∧
    highPairValue 12 18 1 ((9+(9+I 80)/10)/10)=D 81 ∧
    highPairValue 18 9 1 ((9+I 80)/10)=F 81 ∧
    highPairValue 9 9 1 (I 80)=X 81 at out81
  have prefix81 : coeff (R 81) 0=16 ∧ coeff (R 81) 1=16 ∧
      coeff (R 81) 2=11 ∧ D 81=12 ∧ F 81=9 ∧ X 81=0 := by
    rw [i80] at out81
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at out81
    omega
  obtain ⟨a81,b81,c81,d81,f81,x81⟩ := prefix81
  clear row80 edge80 out81

  have row81 := split_six (R 81) (hw (81 : Fin 228))
  change R 81=coeff (R 81) 0::coeff (R 81) 1::coeff (R 81) 2::
    D 81::F 81::X 81::(R 81).drop 6 at row81
  rw [a81,b81,c81,d81,f81,x81] at row81
  have edge81 := h 81 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 7 14)
    ([16,16]++R 81) ([14,14]++R 82) at edge81
  rw [row81] at edge81
  have out82 := low_six (tableFrame 5) 16 16 16 11 12 9 0 1 7 14
    ((R 81).drop 6) (R 82) rfl rfl (hw (82 : Fin 228)) edge81
  change lowJointValue 16 16 1 ((11+(12+(9+(0+I 81)/10)/10)/10)/10)=
      (coeff (R 82) 0,coeff (R 82) 1) ∧
    lowJointValue 11 12 1 ((9+(0+I 81)/10)/10)=
      (coeff (R 82) 2,D 82) ∧
    lowJointValue 9 0 1 (I 81)=
      (F 82,X 82) at out82
  have prefix82 : coeff (R 82) 0=14 ∧ coeff (R 82) 1=14 ∧
      coeff (R 82) 2=4 ∧ D 82=5 ∧ F 82=9 ∧ (X 82=1 ∨ X 82=2) := by
    have i81bound : I 81≤1 := ib (81 : Fin 228)
    have cases81 : I 81=0 ∨ I 81=1 := by omega
    rcases cases81 with hi|hi <;> rw [hi] at out82 <;>
      simp only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Prod.mk.injEq] at out82 <;> omega
  obtain ⟨a82,b82,c82,d82,f82,x82cases⟩ := prefix82
  clear row81 edge81 out82

  have row82 := split_six (R 82) (hw (82 : Fin 228))
  change R 82=coeff (R 82) 0::coeff (R 82) 1::coeff (R 82) 2::
    D 82::F 82::X 82::(R 82).drop 6 at row82
  rw [a82,b82,c82,d82,f82] at row82
  have edge82 := h 82 (by decide)
  change Accept (rightFrame (tableFrame 6) 1 5 10)
    ([14,14]++R 82) ([10,10]++R 83) at edge82
  rw [row82] at edge82
  have out83 := high_six (tableFrame 6) 14 14 14 4 5 9 (X 82) 1 5 10
    ((R 82).drop 6) (R 83) rfl rfl (hw (83 : Fin 228)) edge82
  change highPairValue 14 14 1 ((14+(4+(5+(9+((X 82)+I 82)/10)/10)/10)/10)/10)=coeff (R 83) 0 ∧
    highPairValue 14 14 1 ((4+(5+(9+((X 82)+I 82)/10)/10)/10)/10)=coeff (R 83) 1 ∧
    highPairValue 14 4 1 ((5+(9+((X 82)+I 82)/10)/10)/10)=coeff (R 83) 2 ∧
    highPairValue 4 5 1 ((9+((X 82)+I 82)/10)/10)=D 83 ∧
    highPairValue 5 9 0 (((X 82)+I 82)/10)=F 83 ∧
    highPairValue 9 (X 82) 0 (I 82)=X 83 at out83
  have prefix83 : coeff (R 83) 0=10 ∧ coeff (R 83) 1=10 ∧
      coeff (R 83) 2=9 ∧ D 83=9 ∧ F 83=14 ∧ 10≤X 83 ∧ X 83≤11 := by
    have i82bound : I 82≤1 := ib (82 : Fin 228)
    have cases82 : I 82=0 ∨ I 82=1 := by omega
    rcases x82cases with hx|hx <;> rcases cases82 with hi|hi <;>
      rw [hx,hi] at out83 <;>
      simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at out83 <;> omega
  obtain ⟨a83,b83,c83,d83,f83,x83lo,x83hi⟩ := prefix83
  clear row82 edge82 out83

  have i83bound : I 83≤1 := ib (83 : Fin 228)
  have g83rel : G 83=(X 83+I 83)/10 := relG (83 : Fin 228)
  have g83 : G 83=1 := by omega
  have e83rel : E 83=(F 83+G 83)/10 := relE (83 : Fin 228)
  have e83 : E 83=1 := by rw [f83,g83] at e83rel; omega
  have k83rel : K 83=(D 83+E 83)/10 := relK (83 : Fin 228)
  have k83 : K 83=1 := by rw [d83,e83] at k83rel; omega
  have target84 : 5<([2,2]++R (84 : Nat)).length :=
    padded_four_bound 2 (R 84) (hw4 (84 : Fin 228))

  have row83three := split_three (R 83) (hw3 (83 : Fin 228))
  rw [a83,b83,c83] at row83three
  have edge83three := h 83 (by decide)
  change Accept (rightFrame (tableFrame 7) 1 1 2)
    ([10,10]++R 83) ([2,2]++R 84) at edge83three
  rw [row83three] at edge83three
  have pair84 := actual_low_value (tableFrame 7) [10,10,10]
    ((R 83).drop 3) ([2,2]++R 84) 10 9 1 1 2 2
    rfl rfl (by omega) edge83three
  change lowJointValue 10 9 1 (K 83)=
    (coeff (R 84) 0,coeff (R 84) 1) at pair84
  rw [k83] at pair84
  have a84 : coeff (R 84) 0=2 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair84).symm
  have b84 : coeff (R 84) 1=0 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd pair84).symm

  have row83four := split_four (R 83) (hw4 (83 : Fin 228))
  change R 83=coeff (R 83) 0::coeff (R 83) 1::coeff (R 83) 2::
    D 83::(R 83).drop 4 at row83four
  rw [a83,b83,c83,d83] at row83four
  have edge83four := h 83 (by decide)
  change Accept (rightFrame (tableFrame 7) 1 1 2)
    ([10,10]++R 83) ([2,2]++R 84) at edge83four
  rw [row83four] at edge83four
  have third84 := congrArg Prod.snd
    (actual_low_value (tableFrame 7) [10,10,10,10]
      ((R 83).drop 4) ([2,2]++R 84) 9 9 1 1 2 3
      rfl rfl (by omega) edge83four)
  change lowPairValue 9 9 1 (E 83)=coeff (R 84) 2 at third84
  rw [e83] at third84
  have c84 : coeff (R 84) 2=0 := by
    simpa only [lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using third84.symm

  have row83five := split_five (R 83) (hw5 (83 : Fin 228))
  change R 83=coeff (R 83) 0::coeff (R 83) 1::coeff (R 83) 2::
    D 83::F 83::(R 83).drop 5 at row83five
  rw [a83,b83,c83,d83,f83] at row83five
  have edge83five := h 83 (by decide)
  change Accept (rightFrame (tableFrame 7) 1 1 2)
    ([10,10]++R 83) ([2,2]++R 84) at edge83five
  rw [row83five] at edge83five
  have fourth84 := congrArg Prod.snd
    (actual_low_value (tableFrame 7) [10,10,10,10,9]
      ((R 83).drop 5) ([2,2]++R 84) 9 14 1 1 2 4
      rfl rfl target84 edge83five)
  change lowPairValue 9 14 1 (G 83)=coeff (R 84) 3 at fourth84
  rw [g83] at fourth84
  have d84 : coeff (R 84) 3=10 := by
    simpa only [lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth84.symm
  exact N76RightPhaseEightyFourPrefix20010Cut.right228_phase84_prefix20010_impossible
    R h hw4 a84 b84 c84 d84

#print axioms right228_phase80_prefix817121899_one_fifth_impossible
end N76RightPhaseEightyPrefix817121899NoOneFifth
