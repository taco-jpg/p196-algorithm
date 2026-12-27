import P196.UniformCapGluing.RightPhaseEightyHead8SecondCut
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual original76 head14 with second5,6,7 has coupled original77/79
reverse suffix exits. The original76--79 projections use the actual
same-row suffix words at their literal inlets, then the original80--83
cut supplies the restriction. No fixed width or free carry is assumed.
Seven exact routine supports retain zero repeated mathematical credit.
-/
namespace N76RightPhaseSeventySixPrefix145To147Carries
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

theorem right228_phase76_prefix145_to147_carry_refinement
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length)
    (b : Nat) (hb : b=5 ∨ b=6 ∨ b=7)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=b) :
    let Q := fun t : Nat =>
      exitCarry ((R t).drop 2).reverse (tableFrame (t%76)).highIn
    coeff (R 77) 0=10 ∧ coeff (R 77) 1=b+5 ∧
    coeff (R 77) 2=coeff (R 76) 2%10+b+Q 76 ∧
    coeff (R 78) 0=2 ∧ coeff (R 78) 1=2*b-9+Q 77 ∧
    coeff (R 79) 0=4 ∧ coeff (R 79) 1=2*b-7+Q 77 ∧
    coeff (R 80) 0=8 ∧ coeff (R 80) 1=4*b-14+2*Q 77+Q 79 ∧
    (b≤6 → Q 77=1) ∧ (b=7 → Q 77=Q 79) := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame (t%76)).highIn
  let Q := fun t : Nat =>
    exitCarry ((R t).drop 2).reverse (tableFrame (t%76)).highIn
  have blo : 5≤b := by omega
  have bhi : b≤7 := by omega
  have qrel (t : Fin 228) : Q t=(C t+K t)/10 := by
    change exitCarry ((R t).drop 2).reverse (tableFrame (t.val%76)).highIn=
      (coeff (R t) 2+
        exitCarry ((R t).drop 3).reverse (tableFrame (t.val%76)).highIn)/10
    rw [split_three (R t) (hw t)]
    exact reverse_exit _ _ _
  have q76eq : Q 76=(C 76+K 76)/10 := qrel (76 : Fin 228)
  have q77eq : Q 77=(C 77+K 77)/10 := qrel (77 : Fin 228)
  have q78eq : Q 78=(C 78+K 78)/10 := qrel (78 : Fin 228)
  have q79eq : Q 79=(C 79+K 79)/10 := qrel (79 : Fin 228)
  have q76b : Q 76≤1 := actual_suffix_bound R h (76 : Fin 228) 2
  have q77b : Q 77≤1 := actual_suffix_bound R h (77 : Fin 228) 2
  have q78b : Q 78≤1 := actual_suffix_bound R h (78 : Fin 228) 2
  have q79b : Q 79≤1 := actual_suffix_bound R h (79 : Fin 228) 2

  have row76 := split_three (R 76) (hw (76 : Fin 228))
  rw [a76,b76] at row76
  change R 76=14::b::C 76::S 76 at row76
  have edge76 := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76
  rw [row76] at edge76
  have out77 := high_three (tableFrame 0) 14 14 b (C 76) 1 5 10
    (S 76) (R 77) rfl rfl (hw (77 : Fin 228)) edge76
  change highPairValue 14 14 1 ((b+(C 76+K 76)/10)/10)=coeff (R 77) 0 ∧
    highPairValue 14 b 1 ((C 76+K 76)/10)=coeff (R 77) 1 ∧
    highPairValue b (C 76) 1 (K 76)=C 77 at out77
  rw [←q76eq] at out77
  have outer76 : (b+Q 76)/10=0 := by omega
  have prefix76 : (b+1)/10=0 := by omega
  have rem76 : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
  have revrem76 : (b+Q 76)%10=b+Q 76 := Nat.mod_eq_of_lt (by omega)
  have a77 : coeff (R 77) 0=10 := by
    simpa only [highPairValue,outer76,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.1.symm
  have b77 : coeff (R 77) 1=b+5 := by
    have he := out77.2.1
    simp only [highPairValue,outer76,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      rem76] at he
    omega
  have c77 : C 77=C 76%10+b+Q 76 := by
    have he := out77.2.2
    change (C 76+(b+1)/10)%10+(b+(C 76+K 76)/10)%10=C 77 at he
    rw [←q76eq] at he
    simp only [prefix76,Nat.add_zero,revrem76] at he
    omega
  clear row76 edge76 out77

  have row77 := split_three (R 77) (hw (77 : Fin 228))
  rw [a77,b77] at row77
  change R 77=10::(b+5)::C 77::S 77 at row77
  have edge77 := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77
  rw [row77] at edge77
  have out78 := low_three (tableFrame 1) 10 10 (b+5) (C 77) 1 1 2
    (S 77) (R 78) rfl rfl (hw (78 : Fin 228)) edge77
  change lowJointValue 10 (b+5) 1 ((C 77+K 77)/10)=
      (coeff (R 78) 0,coeff (R 78) 1) ∧
    lowJointValue (b+5) (C 77) 1 (K 77)=(coeff (R 78) 1,C 78) at out78
  rw [←q77eq] at out78
  have outer77 : ((b+5)+Q 77)/10=1 := by omega
  have a78 : coeff (R 78) 0=2 := by
    simpa only [lowJointValue,outer77,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out78.1).symm
  have b78 : coeff (R 78) 1=2*b-9+Q 77 := by
    have he := congrArg Prod.snd out78.1
    have qs : Q 77=0 ∨ Q 77=1 := by omega
    rcases hb with hb|hb|hb <;> rcases qs with hq|hq <;>
      rw [hb,hq] at he <;>
      simp only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] at he <;> omega
  clear row77 edge77 out78

  have mid78lo : 1≤2*b-9+Q 77 := by omega
  have mid78hi : 2*b-9+Q 77≤6 := by omega
  have row78 := split_three (R 78) (hw (78 : Fin 228))
  rw [a78,b78] at row78
  change R 78=2::(2*b-9+Q 77)::C 78::S 78 at row78
  have edge78 := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78
  rw [row78] at edge78
  have out79 := high_three (tableFrame 2) 2 2 (2*b-9+Q 77) (C 78) 0 2 4
    (S 78) (R 79) rfl rfl (hw (79 : Fin 228)) edge78
  change highPairValue 2 2 0 ((2*b-9+Q 77+(C 78+K 78)/10)/10)=
      coeff (R 79) 0 ∧
    highPairValue 2 (2*b-9+Q 77) 0 ((C 78+K 78)/10)=coeff (R 79) 1 ∧
    highPairValue (2*b-9+Q 77) (C 78) 0 (K 78)=C 79 at out79
  rw [←q78eq] at out79
  have outer78 : (2*b-9+Q 77+Q 78)/10=0 := by omega
  have rem78 : (2*b-9+Q 77)%10=2*b-9+Q 77 := Nat.mod_eq_of_lt (by omega)
  have a79 : coeff (R 79) 0=4 := by
    simpa only [highPairValue,outer78,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out79.1.symm
  have b79 : coeff (R 79) 1=2*b-7+Q 77 := by
    have he := out79.2.1
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,
      outer78,rem78,Nat.reduceMod] at he
    omega
  clear row78 edge78 out79

  have mid79lo : 3≤2*b-7+Q 77 := by omega
  have mid79hi : 2*b-7+Q 77≤8 := by omega
  have row79 := split_three (R 79) (hw (79 : Fin 228))
  rw [a79,b79] at row79
  change R 79=4::(2*b-7+Q 77)::C 79::S 79 at row79
  have edge79 := h 79 (by decide)
  change Accept (rightFrame (tableFrame 3) 0 4 8)
    ([4,4]++R 79) ([8,8]++R 80) at edge79
  rw [row79] at edge79
  have out80 := low_three (tableFrame 3) 4 4 (2*b-7+Q 77) (C 79) 0 4 8
    (S 79) (R 80) rfl rfl (hw (80 : Fin 228)) edge79
  change lowJointValue 4 (2*b-7+Q 77) 0 ((C 79+K 79)/10)=
      (coeff (R 80) 0,coeff (R 80) 1) ∧
    lowJointValue (2*b-7+Q 77) (C 79) 0 (K 79)=
      (coeff (R 80) 1,C 80) at out80
  rw [←q79eq] at out80
  have outer79 : (2*b-7+Q 77+Q 79)/10=0 := by omega
  have rem79 : (2*b-7+Q 77)%10=2*b-7+Q 77 := Nat.mod_eq_of_lt (by omega)
  have revrem79 : (2*b-7+Q 77+Q 79)%10=2*b-7+Q 77+Q 79 :=
    Nat.mod_eq_of_lt (by omega)
  have a80 : coeff (R 80) 0=8 := by
    simpa only [lowJointValue,outer79,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out80.1).symm
  have b80 : coeff (R 80) 1=4*b-14+2*Q 77+Q 79 := by
    have he := congrArg Prod.snd out80.1
    simp only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero,rem79,revrem79] at he
    omega
  clear row79 edge79 out80 qrel q76eq q77eq q78eq q79eq

  have one77 : b≤6 → Q 77=1 := by
    intro hb6
    by_cases hq : Q 77=1
    · exact hq
    · have zero77 : Q 77=0 := by omega
      have bad80 : coeff (R 80) 1=6 ∨ coeff (R 80) 1=7 ∨
          coeff (R 80) 1=10 ∨ coeff (R 80) 1=11 ∨
          coeff (R 80) 1=15 ∨ coeff (R 80) 1=16 := by omega
      exact False.elim
        (N76RightPhaseEightyHead8SecondCut.right228_phase80_head8_second_obstruction
          R h hw a80 bad80)
  have equal77_79 : b=7 → Q 77=Q 79 := by
    intro hb7
    by_cases he : Q 77=Q 79
    · exact he
    · have bad80 : coeff (R 80) 1=6 ∨ coeff (R 80) 1=7 ∨
          coeff (R 80) 1=10 ∨ coeff (R 80) 1=11 ∨
          coeff (R 80) 1=15 ∨ coeff (R 80) 1=16 := by omega
      exact False.elim
        (N76RightPhaseEightyHead8SecondCut.right228_phase80_head8_second_obstruction
          R h hw a80 bad80)
  exact ⟨a77,b77,c77,a78,b78,a79,b79,a80,b80,one77,equal77_79⟩

#print axioms right228_phase76_prefix145_to147_carry_refinement
end N76RightPhaseSeventySixPrefix145To147Carries
