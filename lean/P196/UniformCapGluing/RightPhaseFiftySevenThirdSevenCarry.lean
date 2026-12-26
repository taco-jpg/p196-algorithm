import P196.UniformCapGluing.RightPhaseSixtyPrefix20ThirdCut
import P196.UniformCapGluing.RightLowJointProjection

/-!
Necessary actual57 suffix-carry restriction for the prefix [16,16,7].
This generalizes the last physical steps of the D50=2 fifth-cut draft.
Only original Right228 and widths at least3 are assumed. No actual49
premise, complete branch exclusion, or returning-cap witness is asserted.
-/
namespace N76RightPhaseFiftySevenThirdSevenCarry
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

private theorem one57_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a57 : coeff (R 57) 0=16) (b57 : coeff (R 57) 1=16)
    (c57seven : coeff (R 57) 2=7)
    (k57one : exitCarry ((R 57).drop 3).reverse (tableFrame 57).highIn=1) :
    False := by
  let C := fun t : Nat => coeff (R t) 2
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  change C 57=7 at c57seven
  change K 57=1 at k57one
  have ports (p : Fin 76) (j : Nat) :
      exitCarry ((R p).drop j).reverse (tableFrame p).highIn≤1 := by
    have v := actual_suffix_bound R h ⟨p.val,by have hp:=p.isLt; omega⟩ j
    simpa only [Nat.mod_eq_of_lt p.isLt] using v

  have row57 := split_three (R 57) (hw 57)
  rw [a57,b57] at row57
  change R 57=16::16::C 57::(R 57).drop 3 at row57
  rw [c57seven] at row57
  have edge57 := h 57 (by decide)
  change Accept (rightFrame (tableFrame 57) 1 7 14)
    ([16,16]++R 57) ([14,14]++R 58) at edge57
  rw [row57] at edge57
  have out58 := low_three (tableFrame 57) 16 16 16 7 1 7 14
    ((R 57).drop 3) (R 58) rfl rfl (hw 58) edge57
  change lowJointValue 16 16 1 ((7+K 57)/10)=
      (coeff (R 58) 0,coeff (R 58) 1) ∧
    lowJointValue 16 7 1 (K 57)=(coeff (R 58) 1,C 58) at out58
  rw [k57one] at out58
  change (14,13)=(coeff (R 58) 0,coeff (R 58) 1) ∧
    (13,16)=(coeff (R 58) 1,C 58) at out58
  have a58 := (congrArg Prod.fst out58.1).symm
  have b58 := (congrArg Prod.snd out58.1).symm
  have c58sixteen := (congrArg Prod.snd out58.2).symm
  clear out58 edge57 row57

  have row58 := split_three (R 58) (hw 58)
  rw [a58,b58] at row58
  change R 58=14::13::C 58::(R 58).drop 3 at row58
  rw [c58sixteen] at row58
  have edge58 := h 58 (by decide)
  change Accept (rightFrame (tableFrame 58) 1 5 10)
    ([14,14]++R 58) ([10,10]++R 59) at edge58
  rw [row58] at edge58
  have out59 := high_three (tableFrame 58) 14 14 13 16 1 5 10
    ((R 58).drop 3) (R 59) rfl rfl (hw 59) edge58
  change highPairValue 14 14 1 ((13+(16+K 58)/10)/10)=coeff (R 59) 0 ∧
    highPairValue 14 13 1 ((16+K 58)/10)=coeff (R 59) 1 ∧
    highPairValue 13 16 1 (K 58)=C 59 at out59
  have q58 : (16+K 58)/10=1 := by
    have b : K 58≤1 := ports 58 3
    omega
  unfold highPairValue at out59
  rw [q58] at out59
  change 10=coeff (R 59) 0 ∧ 9=coeff (R 59) 1 ∧ 11=C 59 at out59
  have a59 := out59.1.symm
  have b59 := out59.2.1.symm
  have c59eleven := out59.2.2.symm
  clear out59 edge58 row58

  have row59 := split_three (R 59) (hw 59)
  rw [a59,b59] at row59
  change R 59=10::9::C 59::(R 59).drop 3 at row59
  rw [c59eleven] at row59
  have edge59 := h 59 (by decide)
  change Accept (rightFrame (tableFrame 59) 1 1 2)
    ([10,10]++R 59) ([2,2]++R 60) at edge59
  rw [row59] at edge59
  have out60 := low_three (tableFrame 59) 10 10 9 11 1 1 2
    ((R 59).drop 3) (R 60) rfl rfl (hw 60) edge59
  change lowJointValue 10 9 1 ((11+K 59)/10)=
      (coeff (R 60) 0,coeff (R 60) 1) ∧
    lowJointValue 9 11 1 (K 59)=(coeff (R 60) 1,C 60) at out60
  have q59 : (11+K 59)/10=1 := by
    have b : K 59≤1 := ports 59 3
    omega
  unfold lowJointValue at out60
  rw [q59] at out60
  have head60 := out60.1
  change (2,0)=(coeff (R 60) 0,coeff (R 60) 1) at head60
  have a60 := (congrArg Prod.fst head60).symm
  have b60 := (congrArg Prod.snd head60).symm
  have third60 := congrArg Prod.snd out60.2
  change 2+(11+K 59)%10=C 60 at third60
  have c60options : C 60=3 ∨ C 60=4 := by
    have kb : K 59≤1 := ports 59 3
    have casesK : K 59=0 ∨ K 59=1 := by omega
    rcases casesK with k|k <;>
      simp only [k,Nat.reduceAdd,Nat.reduceMod] at third60 <;> omega
  exact N76RightPhaseSixtyPrefix20ThirdCut.right228_phase60_prefix20_third_seven_values_impossible
    R h hw a60 b60 (by
      rcases c60options with e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e))

/-- Actual57[16,16,7] forces the original reverse exit after its third cell to0. -/
theorem right228_phase57_prefix16167_actual_carry_zero
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a57 : coeff (R 57) 0=16) (b57 : coeff (R 57) 1=16)
    (c57 : coeff (R 57) 2=7) :
    exitCarry ((R 57).drop 3).reverse (tableFrame 57).highIn=0 := by
  have bound := actual_suffix_bound R h (57 : Fin 228) 3
  change exitCarry ((R 57).drop 3).reverse (tableFrame 57).highIn≤1 at bound
  have casesK :
      exitCarry ((R 57).drop 3).reverse (tableFrame 57).highIn=0 ∨
      exitCarry ((R 57).drop 3).reverse (tableFrame 57).highIn=1 := by omega
  rcases casesK with zero|one
  · exact zero
  · exact False.elim (one57_impossible R h hw a57 b57 c57 one)

end N76RightPhaseFiftySevenThirdSevenCarry

#print axioms N76RightPhaseFiftySevenThirdSevenCarry.right228_phase57_prefix16167_actual_carry_zero
