import P196.UniformCapGluing.RightPhaseSixtyOnePair45Cut
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
Corrected original phase57 third12 continuation under the explicit actualK57=1
hypothesis. The conclusion forces actualK59=1 and exact58–60 triples.
This does not establish the withdrawn claim thatK57 must be0.
All generic physical supports are exact private copies, with zero repeated credit.
Source-only and uncompiled until a complete canonical native gate accepts it.
-/
namespace N76RightPhaseFiftySevenThirdTwelveOneCarry
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection N76RightLowJointProjection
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

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem actual_phase60_223_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a60 : coeff (R 60) 0=2) (b60 : coeff (R 60) 1=2)
    (c60 : coeff (R 60) 2=3) : False := by
  let T : List Nat := (R 60).drop 3
  let K : Nat := exitCarry T.reverse (tableFrame 60).highIn
  have hk : K≤1 := actual_suffix_bound R h (60 : Fin 228) 3
  have q : (3+K)/10=0 := by omega
  have row60 := split_three (R 60) (hw (60 : Fin 228))
  rw [a60,b60,c60] at row60
  change R 60=2::2::3::T at row60
  have edge60 := h 60 (by decide)
  change Accept (rightFrame (tableFrame 60) 0 2 4)
    ([2,2]++R 60) ([4,4]++R 61) at edge60
  rw [row60] at edge60
  have target61 : 3<([4,4]++R (61 : Nat)).length := by
    have width : 3≤(R (61 : Nat)).length := hw (61 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have first61 := actual_high_value (tableFrame 60) [2,2] (3::T)
    ([4,4]++R 61) 2 2 0 2 4 2 rfl rfl (by omega) edge60
  rw [reverse_exit] at first61
  change highPairValue 2 2 0 ((3+K)/10)=coeff (R 61) 0 at first61
  have head61 : coeff (R 61) 0=4 := by
    simpa only [q,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using first61.symm
  have second61 := actual_high_value (tableFrame 60) [2,2,2] T
    ([4,4]++R 61) 2 3 0 2 4 3 rfl rfl target61 edge60
  change highPairValue 2 3 0 K=coeff (R 61) 1 at second61
  have next61 : coeff (R 61) 1=5 := by
    simpa only [highPairValue,q,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using second61.symm
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have cap61 : (capA 0 R ret (61 : Fin 228) : Nat)=4 := by
    change (R 61).headD 0=4
    simpa only [coeff_zero] using head61
  have secondCap61 : (capB 0 R ret (61 : Fin 228) : Nat)=5 := by
    change (R 61).tail.headD 0=5
    simpa only [coeff_one] using next61
  exact N76RightPhaseSixtyOnePair45Cut.prefix_orbit_phase61_pair45_impossible
    (capA 0 R ret) (capB 0 R ret) orbit cap61 secondCap61

/-- Under explicit actualK57=1, third12 forces actualK59=1 and the correct58–60 strip. -/
theorem right228_phase57_prefix161612_one57_forces_one59
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a57 : coeff (R 57) 0=16) (b57 : coeff (R 57) 1=16)
    (c57 : coeff (R 57) 2=12)
    (one57 : exitCarry ((R 57).drop 3).reverse (tableFrame 57).highIn=1) :
    exitCarry ((R 59).drop 3).reverse (tableFrame 59).highIn=1 ∧
    (coeff (R 58) 0=14 ∧ coeff (R 58) 1=14 ∧ coeff (R 58) 2=6) ∧
    (coeff (R 59) 0=10 ∧ coeff (R 59) 1=10 ∧ coeff (R 59) 2=11) ∧
    (coeff (R 60) 0=2 ∧ coeff (R 60) 1=2 ∧ coeff (R 60) 2=4) := by
  let C := fun t : Nat => coeff (R t) 2
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  change K 57=1 at one57
  have ports (p : Fin 76) (j : Nat) :
      exitCarry ((R p).drop j).reverse (tableFrame p).highIn≤1 := by
    have v := actual_suffix_bound R h ⟨p.val,by have hp:=p.isLt; omega⟩ j
    simpa only [Nat.mod_eq_of_lt p.isLt] using v
  have row57 := split_three (R 57) (hw (57 : Fin 228))
  rw [a57,b57,c57] at row57
  have edge57 := h 57 (by decide)
  change Accept (rightFrame (tableFrame 57) 1 7 14)
    ([16,16]++R 57) ([14,14]++R 58) at edge57
  rw [row57] at edge57
  have out58 := low_three (tableFrame 57) 16 16 16 12 1 7 14
    ((R 57).drop 3) (R 58) rfl rfl (hw (58 : Fin 228)) edge57
  change lowJointValue 16 16 1 ((12+K 57)/10)=
      (coeff (R 58) 0,coeff (R 58) 1) ∧
    lowJointValue 16 12 1 (K 57)=(coeff (R 58) 1,C 58) at out58
  rw [one57] at out58
  change (14,14)=(coeff (R 58) 0,coeff (R 58) 1) ∧
    (14,6)=(coeff (R 58) 1,C 58) at out58
  have a58 : coeff (R 58) 0=14 := (congrArg Prod.fst out58.1).symm
  have b58 : coeff (R 58) 1=14 := (congrArg Prod.snd out58.1).symm
  have c58 : C 58=6 := (congrArg Prod.snd out58.2).symm
  clear out58 edge57 row57

  have row58 := split_three (R 58) (hw (58 : Fin 228))
  rw [a58,b58] at row58
  change R 58=14::14::C 58::(R 58).drop 3 at row58
  rw [c58] at row58
  have edge58 := h 58 (by decide)
  change Accept (rightFrame (tableFrame 58) 1 5 10)
    ([14,14]++R 58) ([10,10]++R 59) at edge58
  rw [row58] at edge58
  have out59 := high_three (tableFrame 58) 14 14 14 6 1 5 10
    ((R 58).drop 3) (R 59) rfl rfl (hw (59 : Fin 228)) edge58
  change highPairValue 14 14 1 ((14+(6+K 58)/10)/10)=coeff (R 59) 0 ∧
    highPairValue 14 14 1 ((6+K 58)/10)=coeff (R 59) 1 ∧
    highPairValue 14 6 1 (K 58)=C 59 at out59
  have q58 : (6+K 58)/10=0 := by
    have b : K 58≤1 := ports 58 3
    omega
  unfold highPairValue at out59
  rw [q58] at out59
  change 10=coeff (R 59) 0 ∧ 10=coeff (R 59) 1 ∧ 11=C 59 at out59
  have a59 : coeff (R 59) 0=10 := out59.1.symm
  have b59 : coeff (R 59) 1=10 := out59.2.1.symm
  have c59 : C 59=11 := out59.2.2.symm
  clear out59 edge58 row58

  have row59 := split_three (R 59) (hw (59 : Fin 228))
  rw [a59,b59] at row59
  change R 59=10::10::C 59::(R 59).drop 3 at row59
  rw [c59] at row59
  have edge59 := h 59 (by decide)
  change Accept (rightFrame (tableFrame 59) 1 1 2)
    ([10,10]++R 59) ([2,2]++R 60) at edge59
  rw [row59] at edge59
  have out60 := low_three (tableFrame 59) 10 10 10 11 1 1 2
    ((R 59).drop 3) (R 60) rfl rfl (hw (60 : Fin 228)) edge59
  change lowJointValue 10 10 1 ((11+K 59)/10)=
      (coeff (R 60) 0,coeff (R 60) 1) ∧
    lowJointValue 10 11 1 (K 59)=(coeff (R 60) 1,C 60) at out60
  have k59bound : K 59≤1 := ports 59 3
  have q59 : (11+K 59)/10=1 := by omega
  have pair60 := out60.1
  rw [q59] at pair60
  change (2,2)=(coeff (R 60) 0,coeff (R 60) 1) at pair60
  have a60 : coeff (R 60) 0=2 := (congrArg Prod.fst pair60).symm
  have b60 : coeff (R 60) 1=2 := (congrArg Prod.snd pair60).symm
  have third60 := congrArg Prod.snd out60.2
  change 2+(11+K 59)%10=C 60 at third60
  have rem59 : (11+K 59)%10=1+K 59 := by omega
  rw [rem59] at third60
  have c60eq : C 60=3+K 59 := by omega
  have one59 : K 59=1 := by
    by_cases zero59 : K 59=0
    · have c60three : coeff (R 60) 2=3 := by
        change C 60=3
        omega
      exact False.elim (actual_phase60_223_impossible R h hw a60 b60 c60three)
    · omega
  have c60four : C 60=4 := by omega
  exact ⟨one59,⟨a58,b58,c58⟩,⟨a59,b59,c59⟩,⟨a60,b60,c60four⟩⟩

end N76RightPhaseFiftySevenThirdTwelveOneCarry

#print axioms N76RightPhaseFiftySevenThirdTwelveOneCarry.right228_phase57_prefix161612_one57_forces_one59
