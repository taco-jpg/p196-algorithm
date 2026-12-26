import P196.UniformCapGluing.RightPhaseFortyNinePair814Carry
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightPhaseFiftyFourTwoSecondCut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original phase49[8,14,9] with actual drop-three exit1 at50 forces the
actual exits at49,51,53 to be0 and the four displayed successor prefixes.
Every exit is taken from the same original row at its original high inlet.
Widths remain independent and suffixes may be empty.
Seven exact private support copies receive zero repeated credit.
This is a necessary restriction, not a suffix obstruction or cap witness.
-/
namespace N76RightPhaseFortyNinePrefix8149One50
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

/-- The original one50 exit retains exact zero49/51/53 carries and prefixes. -/
theorem right228_phase49_prefix8149_one50_actual_carry_constraints
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9)
    (one50 : exitCarry ((R 50).drop 3).reverse (tableFrame 50).highIn=1) :
    (exitCarry ((R 49).drop 3).reverse (tableFrame 49).highIn=0 ∧
      exitCarry ((R 51).drop 3).reverse (tableFrame 51).highIn=0 ∧
      exitCarry ((R 53).drop 3).reverse (tableFrame 53).highIn=0) ∧
    (coeff (R 50) 0=17 ∧ coeff (R 50) 1=8 ∧ coeff (R 50) 2=9) ∧
    (coeff (R 51) 0=16 ∧ coeff (R 51) 1=16 ∧ coeff (R 51) 2=18) ∧
    (coeff (R 52) 0=14 ∧ coeff (R 52) 1=14 ∧ coeff (R 52) 2=17) ∧
    (coeff (R 53) 0=10 ∧ coeff (R 53) 1=10 ∧ coeff (R 53) 2=13) := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  have hk49 : K 49≤1 := actual_suffix_bound R h (49 : Fin 228) 3
  have hk51 : K 51≤1 := actual_suffix_bound R h (51 : Fin 228) 3
  have hk52 : K 52≤1 := actual_suffix_bound R h (52 : Fin 228) 3
  have k50one : K 50=1 := one50

  have row49 := split_three (R 49) (hw (49 : Fin 228))
  rw [a49,b49,c49] at row49
  change R 49=8::14::9::S 49 at row49
  have drop49 : (R 49).drop 2=9::S 49 := by
    rw [row49]
    rfl
  have q49zero :=
    N76RightPhaseFortyNinePair814Carry.right228_phase49_prefix814_actual_carry_zero
      R h hw a49 b49
  rw [drop49,reverse_exit] at q49zero
  change (9+K 49)/10=0 at q49zero
  have zero49 : K 49=0 := by omega
  have edge49 := h 49 (by decide)
  change Accept (rightFrame (tableFrame 49) 0 4 8)
    ([4,4]++R 49) ([8,8]++R 50) at edge49
  rw [row49] at edge49
  have out50 := low_three (tableFrame 49) 4 8 14 9 0 4 8
    (S 49) (R 50) rfl rfl (hw (50 : Fin 228)) edge49
  change lowJointValue 8 14 0 ((9+K 49)/10)=
      (coeff (R 50) 0,coeff (R 50) 1) ∧
    lowJointValue 14 9 0 (K 49)=(coeff (R 50) 1,C 50) at out50
  have pair50 : (17,8)=(coeff (R 50) 0,coeff (R 50) 1) := by
    simpa only [zero49,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
      using out50.1
  have a50 : coeff (R 50) 0=17 := (congrArg Prod.fst pair50).symm
  have b50 : coeff (R 50) 1=8 := (congrArg Prod.snd pair50).symm
  have c50 : C 50=9 := by
    have third := congrArg Prod.snd out50.2
    simpa only [zero49,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
      using third.symm
  clear edge49 out50 pair50 row49 drop49 q49zero

  have row50 := split_three (R 50) (hw (50 : Fin 228))
  rw [a50,b50] at row50
  change R 50=17::8::C 50::S 50 at row50
  rw [c50] at row50
  have edge50 := h 50 (by decide)
  change Accept (rightFrame (tableFrame 50) 0 8 16)
    ([8,8]++R 50) ([16,16]++R 51) at edge50
  rw [row50] at edge50
  have out51 := high_three (tableFrame 50) 8 17 8 9 0 8 16
    (S 50) (R 51) rfl rfl (hw (51 : Fin 228)) edge50
  change
    highPairValue 8 17 0 ((8+(9+K 50)/10)/10)=coeff (R 51) 0 ∧
    highPairValue 17 8 0 ((9+K 50)/10)=coeff (R 51) 1 ∧
    highPairValue 8 9 1 (K 50)=C 51 at out51
  have a51 : coeff (R 51) 0=16 := by
    simpa only [k50one,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out51.1.symm
  have b51 : coeff (R 51) 1=16 := by
    simpa only [k50one,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out51.2.1.symm
  have c51 : C 51=18 := by
    simpa only [k50one,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out51.2.2.symm
  clear edge50 out51 row50

  have row51 := split_three (R 51) (hw (51 : Fin 228))
  rw [a51,b51] at row51
  change R 51=16::16::C 51::S 51 at row51
  rw [c51] at row51
  have edge51 := h 51 (by decide)
  change Accept (rightFrame (tableFrame 51) 1 7 14)
    ([16,16]++R 51) ([14,14]++R 52) at edge51
  rw [row51] at edge51
  have out52 := low_three (tableFrame 51) 16 16 16 18 1 7 14
    (S 51) (R 52) rfl rfl (hw (52 : Fin 228)) edge51
  change lowJointValue 16 16 1 ((18+K 51)/10)=
      (coeff (R 52) 0,coeff (R 52) 1) ∧
    lowJointValue 16 18 1 (K 51)=(coeff (R 52) 1,C 52) at out52
  have q51 : (18+K 51)/10=1 := by omega
  have pair52 : (14,14)=(coeff (R 52) 0,coeff (R 52) 1) := by
    simpa only [q51,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
      using out52.1
  have a52 : coeff (R 52) 0=14 := (congrArg Prod.fst pair52).symm
  have b52 : coeff (R 52) 1=14 := (congrArg Prod.snd pair52).symm
  have third52 := congrArg Prod.snd out52.2
  change (18+(16+1)/10)%10+(18+K 51)%10=C 52 at third52
  have rem51 : (18+K 51)%10=8+K 51 := by omega
  simp only [rem51,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at third52
  have c52 : C 52=17+K 51 := by omega
  clear edge51 out52 row51 pair52 third52

  have row52 := split_three (R 52) (hw (52 : Fin 228))
  rw [a52,b52] at row52
  change R 52=14::14::C 52::S 52 at row52
  have edge52 := h 52 (by decide)
  change Accept (rightFrame (tableFrame 52) 1 5 10)
    ([14,14]++R 52) ([10,10]++R 53) at edge52
  rw [row52] at edge52
  have out53 := high_three (tableFrame 52) 14 14 14 (C 52) 1 5 10
    (S 52) (R 53) rfl rfl (hw (53 : Fin 228)) edge52
  change
    highPairValue 14 14 1 ((14+(C 52+K 52)/10)/10)=coeff (R 53) 0 ∧
    highPairValue 14 14 1 ((C 52+K 52)/10)=coeff (R 53) 1 ∧
    highPairValue 14 (C 52) 1 (K 52)=C 53 at out53
  have q52 : (C 52+K 52)/10=1 := by omega
  have a53 : coeff (R 53) 0=10 := by
    simpa only [q52,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out53.1.symm
  have b53 : coeff (R 53) 1=10 := by
    simpa only [q52,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out53.2.1.symm
  have third53 := out53.2.2
  change (C 52+(14+1)/10)%10+(14+(C 52+K 52)/10)%10=C 53 at third53
  simp only [q52,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at third53
  rw [c52] at third53
  have rem52 : (17+K 51+1)%10=8+K 51 := by omega
  rw [rem52] at third53
  have c53 : C 53=13+K 51 := by omega
  clear edge52 out53 row52 third53
  have c53upper : coeff (R 53) 2≤14 := by
    change C 53≤14
    omega
  have selected :=
    N76RightPhaseFiftyFourTwoSecondCut.right228_phase53_prefix1010_small_third_options
      R h hw a53 b53 c53upper
  change (C 53=9 ∧ K 53=1) ∨ (C 53=10 ∧ K 53=1) ∨
    (C 53=11 ∧ K 53=1) ∨ C 53=12 ∨ (C 53=13 ∧ K 53=0) at selected
  have zeros : K 51=0 ∧ K 53=0 := by
    rcases selected with h9|h10|h11|h12|h13 <;> omega
  have c52fixed : C 52=17 := by omega
  have c53fixed : C 53=13 := by omega
  exact ⟨⟨zero49,zeros.1,zeros.2⟩,⟨a50,b50,c50⟩,
    ⟨a51,b51,c51⟩,⟨a52,b52,c52fixed⟩,⟨a53,b53,c53fixed⟩⟩

end N76RightPhaseFortyNinePrefix8149One50

#print axioms N76RightPhaseFortyNinePrefix8149One50.right228_phase49_prefix8149_one50_actual_carry_constraints
