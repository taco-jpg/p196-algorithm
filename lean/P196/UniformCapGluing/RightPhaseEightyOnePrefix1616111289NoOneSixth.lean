import P196.UniformCapGluing.RightPhaseEightyFourPrefix20010Cut
import P196.UniformCapGluing.RightPhaseEightyFourPrefix2009Fifth91718Cut
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The actual original81 prefix[16,16,11,12,8,9] cannot have drop6 exit one.
Original81--82 and82--83 six-column projections followed by moving83
produce the exact original84 alternatives consumed by the two saved84 cuts.
The original84 fifth coefficient is retained wherever the fourth is9.
No finite-prefix diagnostic, free suffix assignment, or incomplete rank
table is used as a premise.
-/
namespace N76RightPhaseEightyOnePrefix1616111289NoOneSixth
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

theorem right228_phase81_prefix1616111289_one_sixth_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,6≤(R p).length)
    (a81 : coeff (R 81) 0=16) (b81 : coeff (R 81) 1=16)
    (c81 : coeff (R 81) 2=11) (d81 : coeff (R 81) 3=12)
    (f81 : coeff (R 81) 4=8) (x81 : coeff (R 81) 5=9)
    (i81 : exitCarry ((R 81).drop 6).reverse (tableFrame 5).highIn=1) :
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
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤6) (hw p)
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤6) (hw p)
  have hw5 (p : Fin 228) : 5≤(R p).length :=
    Nat.le_trans (by decide : 5≤6) (hw p)
  have gb (p : Fin 228) : G p≤1 := actual_suffix_bound R h p 5
  have ib (p : Fin 228) : I p≤1 := actual_suffix_bound R h p 6
  have relK (p : Fin 228) : K p=(D p+E p)/10 :=
    fourth_exit (R p) (hw4 p) (tableFrame (p.val%76)).highIn
  have relE (p : Fin 228) : E p=(F p+G p)/10 :=
    fifth_exit (R p) (hw5 p) (tableFrame (p.val%76)).highIn
  change D 81=12 at d81
  change F 81=8 at f81
  change X 81=9 at x81
  change I 81=1 at i81

  have row81 := split_six (R 81) (hw (81 : Fin 228))
  change R 81=coeff (R 81) 0::coeff (R 81) 1::coeff (R 81) 2::
    D 81::F 81::X 81::(R 81).drop 6 at row81
  rw [a81,b81,c81,d81,f81,x81] at row81
  have edge81 := h 81 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 7 14)
    ([16,16]++R 81) ([14,14]++R 82) at edge81
  rw [row81] at edge81
  have out82 := low_six (tableFrame 5) 16 16 16 11 12 8 9 1 7 14
    ((R 81).drop 6) (R 82) rfl rfl (hw (82 : Fin 228)) edge81
  change lowJointValue 16 16 1 ((11+(12+(8+(9+I 81)/10)/10)/10)/10)=
      (coeff (R 82) 0,coeff (R 82) 1) ∧
    lowJointValue 11 12 1 ((8+(9+I 81)/10)/10)=
      (coeff (R 82) 2,D 82) ∧
    lowJointValue 8 9 1 (I 81)=
      (F 82,X 82) at out82
  have prefix82 : coeff (R 82) 0=14 ∧ coeff (R 82) 1=14 ∧
      coeff (R 82) 2=4 ∧ D 82=5 ∧ F 82=18 ∧ X 82=9 := by
    rw [i81] at out82
    simp only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Prod.mk.injEq] at out82
    omega
  obtain ⟨a82,b82,c82,d82,f82,x82⟩ := prefix82
  clear row81 edge81 out82

  have row82 := split_six (R 82) (hw (82 : Fin 228))
  change R 82=coeff (R 82) 0::coeff (R 82) 1::coeff (R 82) 2::
    D 82::F 82::X 82::(R 82).drop 6 at row82
  rw [a82,b82,c82,d82,f82,x82] at row82
  have edge82 := h 82 (by decide)
  change Accept (rightFrame (tableFrame 6) 1 5 10)
    ([14,14]++R 82) ([10,10]++R 83) at edge82
  rw [row82] at edge82
  have out83 := high_six (tableFrame 6) 14 14 14 4 5 18 9 1 5 10
    ((R 82).drop 6) (R 83) rfl rfl (hw (83 : Fin 228)) edge82
  change highPairValue 14 14 1 ((14+(4+(5+(18+(9+I 82)/10)/10)/10)/10)/10)=coeff (R 83) 0 ∧
    highPairValue 14 14 1 ((4+(5+(18+(9+I 82)/10)/10)/10)/10)=coeff (R 83) 1 ∧
    highPairValue 14 4 1 ((5+(18+(9+I 82)/10)/10)/10)=coeff (R 83) 2 ∧
    highPairValue 4 5 1 ((18+(9+I 82)/10)/10)=D 83 ∧
    highPairValue 5 18 0 ((9+I 82)/10)=F 83 ∧
    highPairValue 18 9 0 (I 82)=X 83 at out83
  have prefix83 : coeff (R 83) 0=10 ∧ coeff (R 83) 1=10 ∧
      coeff (R 83) 2=9 ∧ D 83=9 ∧ F 83=14 ∧ (X 83=8 ∨ X 83=9) := by
    have bound : I 82≤1 := ib (82 : Fin 228)
    have cases82 : I 82=0 ∨ I 82=1 := by omega
    rcases cases82 with hi|hi <;> rw [hi] at out83 <;>
      simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at out83 <;>
      omega
  obtain ⟨a83,b83,c83,d83,f83,x83cases⟩ := prefix83
  clear row82 edge82 out83

  have g83bound : G 83≤1 := gb (83 : Fin 228)
  have e83rel : E 83=(F 83+G 83)/10 := relE (83 : Fin 228)
  have e83 : E 83=1 := by rw [f83] at e83rel; omega
  have k83rel : K 83=(D 83+E 83)/10 := relK (83 : Fin 228)
  have k83 : K 83=1 := by rw [d83,e83] at k83rel; omega
  have target84 : 7<([2,2]++R (84 : Nat)).length := by
    have width : 6≤(R (84 : Nat)).length := hw (84 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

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

  have row83six := split_six (R 83) (hw (83 : Fin 228))
  change R 83=coeff (R 83) 0::coeff (R 83) 1::coeff (R 83) 2::
    D 83::F 83::X 83::(R 83).drop 6 at row83six
  rw [a83,b83,c83,d83,f83] at row83six
  have edge83six := h 83 (by decide)
  change Accept (rightFrame (tableFrame 7) 1 1 2)
    ([10,10]++R 83) ([2,2]++R 84) at edge83six
  rw [row83six] at edge83six
  have last84 := actual_low_value (tableFrame 7) [10,10,10,10,9,9]
    ((R 83).drop 6) ([2,2]++R 84) 14 (X 83) 1 1 2 5
    rfl rfl (by omega) edge83six
  change lowJointValue 14 (X 83) 1 (I 83)=
    (D 84,F 84) at last84
  have alternatives84 : D 84=10 ∨
      (D 84=9 ∧ (F 84=9 ∨ F 84=17 ∨ F 84=18)) := by
    have bound : I 83≤1 := ib (83 : Fin 228)
    have cases83 : I 83=0 ∨ I 83=1 := by omega
    rcases x83cases with hx|hx <;> rcases cases83 with hi|hi <;>
      rw [hx,hi] at last84 <;>
      simp only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Prod.mk.injEq] at last84 <;> omega
  rcases alternatives84 with hd|⟨hd,hf⟩
  · exact N76RightPhaseEightyFourPrefix20010Cut.right228_phase84_prefix20010_impossible
      R h hw4 a84 b84 c84 hd
  · exact N76RightPhaseEightyFourPrefix2009Fifth91718Cut.right228_phase84_prefix2009_fifth91718_impossible
      R h hw5 a84 b84 c84 hd hf

#print axioms right228_phase81_prefix1616111289_one_sixth_impossible
end N76RightPhaseEightyOnePrefix1616111289NoOneSixth
