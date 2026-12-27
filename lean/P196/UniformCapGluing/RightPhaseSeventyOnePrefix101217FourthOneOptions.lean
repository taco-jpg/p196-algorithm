import P196.UniformCapGluing.RightPhaseSeventyOnePrefix101217Zero71
import P196.UniformCapGluing.RightPhaseSeventySixPrefix146ThirdSelection
import P196.UniformCapGluing.RightPhaseSeventySixPrefix147One77

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original actual71[10,12,17,1] retains two correlated actual suffix families.
The exit71=0 family forces exit73=0 and original76 second6; exit71=1
survives with original76 second7. Both families and their original fourth
strip are kept. Exact first-three supports and the earlier four-projection
strip receive zero repeated mathematical credit. Independent widths4
remain explicit; no clock reset, fixed width or free carry is introduced.
-/
namespace N76RightPhaseSeventyOnePrefix101217FourthOneOptions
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

private theorem actual71_first_three_through75
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a71 : coeff (R 71) 0=10) (b71 : coeff (R 71) 1=12)
    (c71 : coeff (R 71) 2=17)
    (zero71 : exitCarry ((R 71).drop 3).reverse (tableFrame 71).highIn=0) :
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
    coeff (R 72) 0=2 ∧ coeff (R 72) 1=6 ∧ coeff (R 72) 2=15 ∧
    coeff (R 73) 0=4 ∧ coeff (R 73) 1=8 ∧ coeff (R 73) 2=12 ∧
    coeff (R 74) 0=8 ∧ coeff (R 74) 1=17 ∧ coeff (R 74) 2=4+K 73 ∧
    coeff (R 75) 0=16 ∧ coeff (R 75) 1=16 ∧ coeff (R 75) 2=12+K 73 := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame (t%76)).highIn
  change K 71=0 at zero71
  change coeff (R 72) 0=2 ∧ coeff (R 72) 1=6 ∧ C 72=15 ∧
    coeff (R 73) 0=4 ∧ coeff (R 73) 1=8 ∧ C 73=12 ∧
    coeff (R 74) 0=8 ∧ coeff (R 74) 1=17 ∧ C 74=4+K 73 ∧
    coeff (R 75) 0=16 ∧ coeff (R 75) 1=16 ∧ C 75=12+K 73
  have k72b : K 72≤1 := actual_suffix_bound R h (72 : Fin 228) 3
  have k73b : K 73≤1 := actual_suffix_bound R h (73 : Fin 228) 3
  have k74b : K 74≤1 := actual_suffix_bound R h (74 : Fin 228) 3
  have k75b : K 75≤1 := actual_suffix_bound R h (75 : Fin 228) 3

  have row71 := split_three (R 71) (hw (71 : Fin 228))
  rw [a71,b71,c71] at row71
  change R 71=10::12::17::S 71 at row71
  have edge71 := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71
  rw [row71] at edge71
  have out72 := low_three (tableFrame 71) 10 10 12 17 1 1 2
    (S 71) (R 72) rfl rfl (hw (72 : Fin 228)) edge71
  change lowJointValue 10 12 1 ((17+K 71)/10)=
      (coeff (R 72) 0,coeff (R 72) 1) ∧
    lowJointValue 12 17 1 (K 71)=(coeff (R 72) 1,C 72) at out72
  have a72 : coeff (R 72) 0=2 := by
    simpa only [zero71,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out72.1).symm
  have b72 : coeff (R 72) 1=6 := by
    simpa only [zero71,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd out72.1).symm
  have c72 : C 72=15 := by
    simpa only [zero71,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd out72.2).symm
  clear row71 edge71 out72

  have row72 := split_three (R 72) (hw (72 : Fin 228))
  rw [a72,b72,show coeff (R 72) 2=15 from c72] at row72
  change R 72=2::6::15::S 72 at row72
  have edge72 := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72
  rw [row72] at edge72
  have out73 := high_three (tableFrame 72) 2 2 6 15 0 2 4
    (S 72) (R 73) rfl rfl (hw (73 : Fin 228)) edge72
  change highPairValue 2 2 0 ((6+(15+K 72)/10)/10)=coeff (R 73) 0 ∧
    highPairValue 2 6 0 ((15+K 72)/10)=coeff (R 73) 1 ∧
    highPairValue 6 15 0 (K 72)=C 73 at out73
  have q72one : (15+K 72)/10=1 := by omega
  have a73 : coeff (R 73) 0=4 := by
    simpa only [highPairValue,q72one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.1.symm
  have b73 : coeff (R 73) 1=8 := by
    simpa only [highPairValue,q72one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.2.1.symm
  have c73 : C 73=12 := by
    simpa only [highPairValue,q72one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.2.2.symm
  clear row72 edge72 out73

  have row73 := split_three (R 73) (hw (73 : Fin 228))
  rw [a73,b73,show coeff (R 73) 2=12 from c73] at row73
  change R 73=4::8::12::S 73 at row73
  have edge73 := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73
  rw [row73] at edge73
  have out74 := low_three (tableFrame 73) 4 4 8 12 0 4 8
    (S 73) (R 74) rfl rfl (hw (74 : Fin 228)) edge73
  change lowJointValue 4 8 0 ((12+K 73)/10)=
      (coeff (R 74) 0,coeff (R 74) 1) ∧
    lowJointValue 8 12 0 (K 73)=(coeff (R 74) 1,C 74) at out74
  have q73one : (12+K 73)/10=1 := by omega
  have a74 : coeff (R 74) 0=8 := by
    simpa only [lowJointValue,q73one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out74.1).symm
  have b74 : coeff (R 74) 1=17 := by
    simpa only [lowJointValue,lowPairValue,q73one,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd out74.1).symm
  have rem73 : (12+K 73)%10=2+K 73 := by omega
  have c74 : C 74=4+K 73 := by
    have third74 := congrArg Prod.snd out74.2
    simp only [lowJointValue,lowPairValue,rem73,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] at third74
    omega
  clear row73 edge73 out74

  have row74 := split_three (R 74) (hw (74 : Fin 228))
  rw [a74,b74] at row74
  change R 74=8::17::C 74::S 74 at row74
  have edge74 := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74
  rw [row74] at edge74
  have out75 := high_three (tableFrame 74) 8 8 17 (C 74) 0 8 16
    (S 74) (R 75) rfl rfl (hw (75 : Fin 228)) edge74
  change highPairValue 8 8 0 ((17+(C 74+K 74)/10)/10)=coeff (R 75) 0 ∧
    highPairValue 8 17 0 ((C 74+K 74)/10)=coeff (R 75) 1 ∧
    highPairValue 17 (C 74) 0 (K 74)=C 75 at out75
  have q74zero : (C 74+K 74)/10=0 := by omega
  have a75 : coeff (R 75) 0=16 := by
    simpa only [highPairValue,q74zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.1.symm
  have b75 : coeff (R 75) 1=16 := by
    simpa only [highPairValue,q74zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.2.1.symm
  have rem74 : (C 74+1)%10=C 74+1 := Nat.mod_eq_of_lt (by omega)
  have c75 : C 75=12+K 73 := by
    have third75 := out75.2.2
    simp only [highPairValue,q74zero,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,rem74] at third75
    omega
  clear row74 edge74 out75

  exact ⟨a72,b72,c72,a73,b73,c73,a74,b74,c74,a75,b75,c75⟩

theorem right228_phase71_prefix101217_fourth_one_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a71 : coeff (R 71) 0=10) (b71 : coeff (R 71) 1=12)
    (c71 : coeff (R 71) 2=17) (d71 : coeff (R 71) 3=1) :
    let D := fun t : Nat => coeff (R t) 3
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
    coeff (R 76) 0=14 ∧ coeff (R 76) 1=6+E 71 ∧
      K 73=E 71 ∧ K 73+K 75=1 ∧
      ((E 71=0 ∧ E 73=0 ∧ D 72=3 ∧ D 73=9 ∧ D 74=9 ∧
          D 75=13+E 74 ∧ K 74=E 74 ∧
          coeff (R 76) 2=7+2*E 74+E 75 ∧ E 74+E 75≤1) ∨
       (E 71=1 ∧ D 72=4 ∧ D 73=10 ∧ D 74=1+E 73 ∧
          D 75=6+E 73 ∧ K 74=0 ∧
          coeff (R 76) 2=13+2*E 73+E 75)) := by
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let T := fun t : Nat => (R t).drop 4
  let E := fun t : Nat =>
    exitCarry (T t).reverse (tableFrame (t%76)).highIn
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  change D 71=1 at d71
  change coeff (R 76) 0=14 ∧ coeff (R 76) 1=6+E 71 ∧
    K 73=E 71 ∧ K 73+K 75=1 ∧
    ((E 71=0 ∧ E 73=0 ∧ D 72=3 ∧ D 73=9 ∧ D 74=9 ∧
        D 75=13+E 74 ∧ K 74=E 74 ∧
        C 76=7+2*E 74+E 75 ∧ E 74+E 75≤1) ∨
     (E 71=1 ∧ D 72=4 ∧ D 73=10 ∧ D 74=1+E 73 ∧
        D 75=6+E 73 ∧ K 74=0 ∧ C 76=13+2*E 73+E 75))
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have e71b : E 71≤1 := actual_suffix_bound R h (71 : Fin 228) 4
  have e72b : E 72≤1 := actual_suffix_bound R h (72 : Fin 228) 4
  have e73b : E 73≤1 := actual_suffix_bound R h (73 : Fin 228) 4
  have e74b : E 74≤1 := actual_suffix_bound R h (74 : Fin 228) 4
  have e75b : E 75≤1 := actual_suffix_bound R h (75 : Fin 228) 4
  have k72b : K 72≤1 := actual_suffix_bound R h (72 : Fin 228) 3
  have k73b : K 73≤1 := actual_suffix_bound R h (73 : Fin 228) 3
  have k74b : K 74≤1 := actual_suffix_bound R h (74 : Fin 228) 3
  have rel71 : K 71=(D 71+E 71)/10 :=
    fourth_exit (R 71) (hw (71 : Fin 228)) (tableFrame 71).highIn
  have zero71 : K 71=0 := by omega
  obtain ⟨a72,b72,c72,a73,b73,c73,a74,b74,c74,a75,b75,c75⟩ :=
    actual71_first_three_through75 R h hw3 a71 b71 c71 zero71
  change C 72=15 at c72
  change C 73=12 at c73
  change C 74=4+K 73 at c74
  change C 75=12+K 73 at c75
  have old_late :=
    N76RightPhaseSeventyOnePrefix101217Zero71.right228_phase71_prefix101217_zero71_late_carries
      R h hw3 a71 b71 c71 zero71
  have carry_cases : K 73=0 ∨ K 75=0 := old_late.2.2.2.2.1
  have rel72 : K 72=(D 72+E 72)/10 :=
    fourth_exit (R 72) (hw (72 : Fin 228)) (tableFrame 72).highIn
  have rel73 : K 73=(D 73+E 73)/10 :=
    fourth_exit (R 73) (hw (73 : Fin 228)) (tableFrame 73).highIn
  have rel74 : K 74=(D 74+E 74)/10 :=
    fourth_exit (R 74) (hw (74 : Fin 228)) (tableFrame 74).highIn
  have rel75 : K 75=(D 75+E 75)/10 :=
    fourth_exit (R 75) (hw (75 : Fin 228)) (tableFrame 75).highIn

  have row71 := split_four (R 71) (hw (71 : Fin 228))
  rw [a71,b71,c71] at row71
  change R 71=10::12::17::D 71::T 71 at row71
  have edge71 := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71
  rw [row71] at edge71
  have fourth72 := actual_low_value (tableFrame 71) [10,10,10,12]
    (T 71) ([2,2]++R 72) 17 (D 71) 1 1 2 4 rfl rfl
    (padded_four_bound 2 (R 72) (hw (72 : Fin 228))) edge71
  change lowJointValue 17 (D 71) 1 (E 71)=(C 72,D 72) at fourth72
  have d71b : D 71≤3 := by omega
  have rem71a : (D 71+1)%10=D 71+1 := Nat.mod_eq_of_lt (by omega)
  have rem71b : (D 71+E 71)%10=D 71+E 71 := Nat.mod_eq_of_lt (by omega)
  have step72 : D 72=2*D 71+1+E 71 := by
    have value := congrArg Prod.snd fourth72
    simp only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      rem71a,rem71b] at value
    omega
  clear row71 edge71 fourth72

  have row72 := split_four (R 72) (hw (72 : Fin 228))
  rw [a72,b72,show coeff (R 72) 2=15 from c72] at row72
  change R 72=2::6::15::D 72::T 72 at row72
  have edge72 := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72
  rw [row72] at edge72
  have fourth73 := actual_high_value (tableFrame 72) [2,2,2,6]
    (T 72) ([4,4]++R 73) 15 (D 72) 0 2 4 5 rfl rfl
    (padded_four_bound 4 (R 73) (hw (73 : Fin 228))) edge72
  change (D 72+1)%10+(15+(D 72+E 72)/10)%10=D 73 at fourth73
  have rem15 : (15+K 72)%10=5+K 72 := by omega
  rw [← rel72,rem15] at fourth73
  have step73 : D 73=(D 72+1)%10+5+K 72 := by omega
  clear row72 edge72 fourth73

  have row73 := split_four (R 73) (hw (73 : Fin 228))
  rw [a73,b73,show coeff (R 73) 2=12 from c73] at row73
  change R 73=4::8::12::D 73::T 73 at row73
  have edge73 := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73
  rw [row73] at edge73
  have fourth74 := congrArg Prod.snd
    (actual_low_value (tableFrame 73) [4,4,4,8]
      (T 73) ([8,8]++R 74) 12 (D 73) 0 4 8 4 rfl rfl
      (padded_four_bound 8 (R 74) (hw (74 : Fin 228))) edge73)
  change (D 73+1)%10+(D 73+E 73)%10=D 74 at fourth74
  have step74 : D 74=(D 73+1)%10+(D 73+E 73)%10 := fourth74.symm
  clear row73 edge73 fourth74

  have row74 := split_four (R 74) (hw (74 : Fin 228))
  rw [a74,b74] at row74
  change R 74=8::17::C 74::D 74::T 74 at row74
  have edge74 := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74
  rw [row74] at edge74
  have fourth75 := actual_high_value (tableFrame 74) [8,8,8,17]
    (T 74) ([16,16]++R 75) (C 74) (D 74) 0 8 16 5 rfl rfl
    (padded_four_bound 16 (R 75) (hw (75 : Fin 228))) edge74
  change highPairValue (C 74) (D 74) 1 (E 74)=D 75 at fourth75
  have qC74 : (C 74+1)/10=0 := by omega
  have remC74 : (C 74+K 74)%10=C 74+K 74 := Nat.mod_eq_of_lt (by omega)
  unfold highPairValue at fourth75
  rw [qC74,← rel74] at fourth75
  simp only [Nat.add_zero,remC74] at fourth75
  have step75 : D 75=D 74%10+4+K 73+K 74 := by omega
  clear row74 edge74 fourth75
  have a76 : coeff (R 76) 0=14 := old_late.2.2.1
  have b76 : coeff (R 76) 1=5+2*K 73+K 75 := old_late.2.2.2.1
  have row75 := split_four (R 75) (hw (75 : Fin 228))
  rw [a75,b75] at row75
  change R 75=16::16::C 75::D 75::T 75 at row75
  have edge75 := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75
  rw [row75] at edge75
  have target76 : 5<([14,14]++R (76 : Nat)).length :=
    padded_four_bound 14 (R 76) (hw (76 : Fin 228))
  have fourth76 := congrArg Prod.snd
    (actual_low_value (tableFrame 75) [16,16,16,16]
      (T 75) ([14,14]++R 76) (C 75) (D 75) 1 7 14 3 rfl rfl
      (by omega) edge75)
  change (D 75+(C 75+1)/10)%10+(D 75+E 75)%10=C 76 at fourth76
  have qC75 : (C 75+1)/10=1 := by omega
  rw [qC75] at fourth76
  have step76 : C 76=(D 75+1)%10+(D 75+E 75)%10 := fourth76.symm
  clear row75 edge75 fourth76
  by_cases zero71E : E 71=0
  · have d72three : D 72=3 := by omega
    have k72zero : K 72=0 := by omega
    have d73nine : D 73=9 := by
      simpa only [d72three,k72zero,Nat.reduceAdd,Nat.reduceMod] using step73
    have zero73E : E 73=0 := by
      by_cases zero : E 73=0
      · exact zero
      have one73E : E 73=1 := by omega
      have one73K : K 73=1 := by omega
      have d74zero : D 74=0 := by
        simpa only [d73nine,one73E,Nat.reduceAdd,Nat.reduceMod] using step74
      have k74zero : K 74=0 := by omega
      have d75five : D 75=5 := by
        simpa only [d74zero,one73K,k74zero,Nat.reduceAdd,Nat.reduceMod] using step75
      have k75zero : K 75=0 := by omega
      have b76seven : coeff (R 76) 1=7 := by omega
      have rem75 : (5+E 75)%10=5+E 75 := Nat.mod_eq_of_lt (by omega)
      have c76value : C 76=11+E 75 := by
        have value := step76
        rw [d75five] at value
        simp only [rem75,Nat.reduceAdd,Nat.reduceMod] at value
        omega
      have restricted :=
        N76RightPhaseSeventySixPrefix147One77.right228_phase76_prefix147_one77_third_restriction
          R h hw3 a76 b76seven
      have range : (4≤C 76 ∧ C 76≤9) ∨ 13≤C 76 := restricted.2.2.2
      rcases range with range|range <;> omega
    have zero73K : K 73=0 := by omega
    have d74nine : D 74=9 := by
      simpa only [d73nine,zero73E,Nat.reduceAdd,Nat.reduceMod] using step74
    have k74value : K 74=E 74 := by omega
    have d75value : D 75=13+E 74 := by
      have value := step75
      rw [d74nine,zero73K,k74value] at value
      simp only [Nat.reduceMod,Nat.reduceAdd] at value
      omega
    have one75K : K 75=1 := by omega
    have b76six : coeff (R 76) 1=6 := by omega
    have rem75left : (D 75+1)%10=4+E 74 := by omega
    have rem75right : (D 75+E 75)%10=3+E 74+E 75 := by omega
    have c76value : C 76=7+2*E 74+E 75 := by
      rw [rem75left,rem75right] at step76
      omega
    have restricted :=
      N76RightPhaseSeventySixPrefix146ThirdSelection.right228_phase76_prefix146_third_restriction
        R h hw3 a76 b76six
    have range : (5≤C 76 ∧ C 76≤9) ∨ 14≤C 76 := restricted.2.2
    have c76hi : C 76≤9 := by rcases range with range|range <;> omega
    have sum_bound : E 74+E 75≤1 := by omega
    exact ⟨a76,by omega,by omega,by omega,
      Or.inl ⟨zero71E,zero73E,d72three,d73nine,d74nine,d75value,
        k74value,c76value,sum_bound⟩⟩
  · have one71E : E 71=1 := by omega
    have d72four : D 72=4 := by omega
    have k72zero : K 72=0 := by omega
    have d73ten : D 73=10 := by
      simpa only [d72four,k72zero,Nat.reduceAdd,Nat.reduceMod] using step73
    have one73K : K 73=1 := by omega
    have rem73 : (10+E 73)%10=E 73 := by omega
    have d74value : D 74=1+E 73 := by
      have value := step74
      rw [d73ten] at value
      simp only [rem73,Nat.reduceAdd,Nat.reduceMod] at value
      exact value
    have k74zero : K 74=0 := by omega
    have rem74 : D 74%10=D 74 := Nat.mod_eq_of_lt (by omega)
    have d75value : D 75=6+E 73 := by
      have value := step75
      rw [rem74,one73K,k74zero] at value
      omega
    have k75zero : K 75=0 := by omega
    have rem75left : (D 75+1)%10=D 75+1 := Nat.mod_eq_of_lt (by omega)
    have rem75right : (D 75+E 75)%10=D 75+E 75 := Nat.mod_eq_of_lt (by omega)
    have c76value : C 76=13+2*E 73+E 75 := by
      rw [rem75left,rem75right] at step76
      omega
    exact ⟨a76,by omega,by omega,by omega,
      Or.inr ⟨one71E,d72four,d73ten,d74value,d75value,k74zero,c76value⟩⟩

#print axioms right228_phase71_prefix101217_fourth_one_options
end N76RightPhaseSeventyOnePrefix101217FourthOneOptions
