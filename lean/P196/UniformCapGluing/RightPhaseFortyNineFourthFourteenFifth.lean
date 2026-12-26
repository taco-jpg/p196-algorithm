import P196.UniformCapGluing.RightPhaseFortyNineFourthLateCarryOptions

/-!
Source-only continuation of the original phase49[8,14,9] branch.
The phase53 fourth coefficient 14 retains its actual higher-column
carries. All row widths used below are derived from the original
complete windows. Empty suffixes are considered explicitly.
Copied private supports receive zero repeated mathematical credit.
No full-cap exclusion or native acceptance is claimed.
-/
namespace N76RightPhaseFortyNineFourthFourteenFifth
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

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem actual54_pair26_next_pair
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a54 : coeff (R 54) 0=2) (b54 : coeff (R 54) 1=6) :
    coeff (R 55) 0=4 ∧ coeff (R 55) 1=8 := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  have hk54 : K 54≤1 := actual_suffix_bound R h (54 : Fin 228) 3
  have row54 := split_three (R 54) (hw (54 : Fin 228))
  rw [a54,b54] at row54
  change R 54=2::6::C 54::S 54 at row54
  have c54bound : C 54≤18 :=
    (h 54 (by decide)).1 (C 54) (by rw [row54]; simp)
  have edge54 := h 54 (by decide)
  change Accept (rightFrame (tableFrame 54) 0 2 4)
    ([2,2]++R 54) ([4,4]++R 55) at edge54
  rw [row54] at edge54
  have out55 := high_three (tableFrame 54) 2 2 6 (C 54) 0 2 4
    (S 54) (R 55) rfl rfl (hw (55 : Fin 228)) edge54
  change
    highPairValue 2 2 0 ((6+(C 54+K 54)/10)/10)=coeff (R 55) 0 ∧
    highPairValue 2 6 0 ((C 54+K 54)/10)=coeff (R 55) 1 ∧
    highPairValue 6 (C 54) 0 (K 54)=C 55 at out55
  have q54bound : (C 54+K 54)/10≤1 := by omega
  have outer54 : (6+(C 54+K 54)/10)/10=0 := by omega
  have a55 : coeff (R 55) 0=4 := by
    simpa only [outer54,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out55.1.symm
  have b55 : coeff (R 55) 1=8 := by
    simpa only [highPairValue,outer54,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out55.2.1.symm
  exact ⟨a55,b55⟩

private theorem accepted_right_length
    (f : CapFrame) (l d v : Nat) (Q Z : List Nat)
    (hf : Shape f) (hcap : Accept (rightFrame f l d v) Q Z) :
    Q.length=Z.length := by
  have lo : (loPad (rightFrame f l d v) Q).length=1 := by
    unfold loPad
    split
    · exact hf.lowHead0
    · exact hf.lowHead1
  have hi : (hiPad (rightFrame f l d v) Q).length=f.highLeft0.length := by
    simp only [hiPad,rightFrame,ite_self,List.length_replicate]
  have ending : (endPad (rightFrame f l d v) Q).length=f.highRight0.length := by
    unfold endPad
    split
    · rfl
    · exact hf.highRight
  have lowLength : (lowOperand (rightFrame f l d v) Q).length=Q.length+1 := by
    simp only [lowOperand,List.length_append,digits_length,lo]
  have highLength : (highOperand (rightFrame f l d v) Q).length=Q.length+1 := by
    simp only [highOperand,List.length_append,List.length_reverse,digits_length,hi,ending]
    have hs := hf.highSum
    omega
  have targetLength :
      ((rightFrame f l d v).targetLeft++Z++(rightFrame f l d v).targetRight).length=
        Z.length+1 := by
    simp only [rightFrame,List.length_append,List.length_replicate]
    have hs := hf.targetSum
    omega
  have lengths := congrArg List.length hcap.2.2.1
  simp only [frameWindow_operands,List.length_zipWith,lowLength,highLength,
    Nat.min_eq_left (Nat.le_refl (Q.length+1)),targetLength] at lengths
  omega

private theorem actual_row_step_length
    (R : Nat → List Nat) (h : Right228 R 0) (t : Nat) (ht : t<228) :
    (R t).length=(R ((t+1)%228)).length := by
  have lengths := accepted_right_length (tableFrame (t%76))
    (sixCarry 0 t) (sixDigit 0 t) (sixValue 0 ((t+1)%228))
    ([sixValue 0 t,sixValue 0 t]++R t)
    ([sixValue 0 ((t+1)%228),sixValue 0 ((t+1)%228)]++R ((t+1)%228))
    (table_shape _ (Nat.mod_lt _ (by decide))) (h t ht)
  simp only [List.length_append,List.length_cons,List.length_nil] at lengths
  omega

private theorem actual_row_length
    (R : Nat → List Nat) (h : Right228 R 0) :
    ∀ t : Nat,t<228 → (R t).length=(R 0).length := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have ht0 : t<228 := by omega
    have step := actual_row_step_length R h t ht0
    have hm : (t+1)%228=t+1 := Nat.mod_eq_of_lt ht
    rw [hm] at step
    exact step.symm.trans (ih ht0)

private theorem zero_inlet_one_forces_width
    (V : List Nat) (j : Nat) (one : exitCarry (V.drop j).reverse 0=1) :
    j+1≤V.length := by
  by_cases enough : j+1≤V.length
  · exact enough
  · have len : (V.drop j).length=0 := by
      simp only [List.length_drop]
      omega
    have empty : V.drop j=[] := List.length_eq_zero_iff.mp len
    rw [empty] at one
    change 0=1 at one
    omega

private theorem fourth_exit
    (V : List Nat) (hv : 4≤V.length) (hi : Nat) :
    exitCarry (V.drop 3).reverse hi=
      (coeff V 3+exitCarry (V.drop 4).reverse hi)/10 := by
  have row := split_four V hv
  have suffix : V.drop 3=coeff V 3::V.drop 4 := by
    rw [row]
    rfl
  rw [suffix,reverse_exit]

/-- The original phase57 prefix [16,16,11] fixes both later actual drop3 carries. -/
theorem right228_phase57_prefix161611_actual_carries
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a57 : coeff (R 57) 0=16) (b57 : coeff (R 57) 1=16)
    (c57 : coeff (R 57) 2=11) :
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    K 57=1 ∧ K 59=1 ∧
    (coeff (R 58) 0=14 ∧ coeff (R 58) 1=14 ∧ coeff (R 58) 2=4) ∧
    (coeff (R 59) 0=10 ∧ coeff (R 59) 1=10 ∧ coeff (R 59) 2=9) ∧
    (coeff (R 60) 0=2 ∧ coeff (R 60) 1=2 ∧ coeff (R 60) 2=0) := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  change K 57=1 ∧ K 59=1 ∧
    (coeff (R 58) 0=14 ∧ coeff (R 58) 1=14 ∧ C 58=4) ∧
    (coeff (R 59) 0=10 ∧ coeff (R 59) 1=10 ∧ C 59=9) ∧
    (coeff (R 60) 0=2 ∧ coeff (R 60) 1=2 ∧ C 60=0)
  have hk57 : K 57≤1 := actual_suffix_bound R h (57 : Fin 228) 3
  have hk58 : K 58≤1 := actual_suffix_bound R h (58 : Fin 228) 3
  have hk59 : K 59≤1 := actual_suffix_bound R h (59 : Fin 228) 3
  have row57 := split_three (R 57) (hw (57 : Fin 228))
  rw [a57,b57,c57] at row57
  have edge57 := h 57 (by decide)
  change Accept (rightFrame (tableFrame 57) 1 7 14)
    ([16,16]++R 57) ([14,14]++R 58) at edge57
  rw [row57] at edge57
  have out58 := low_three (tableFrame 57) 16 16 16 11 1 7 14
    (S 57) (R 58) rfl rfl (hw (58 : Fin 228)) edge57
  change lowJointValue 16 16 1 ((11+K 57)/10)=
      (coeff (R 58) 0,coeff (R 58) 1) ∧
    lowJointValue 16 11 1 (K 57)=(coeff (R 58) 1,C 58) at out58
  have q57 : (11+K 57)/10=1 := by omega
  have pair58 : (14,14)=(coeff (R 58) 0,coeff (R 58) 1) := by
    simpa only [q57,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using out58.1
  have a58 : coeff (R 58) 0=14 := (congrArg Prod.fst pair58).symm
  have b58 : coeff (R 58) 1=14 := (congrArg Prod.snd pair58).symm
  have third58 := congrArg Prod.snd out58.2
  change (11+1)%10+(11+K 57)%10=C 58 at third58
  have rem57 : (11+K 57)%10=1+K 57 := by omega
  have c58eq : C 58=3+K 57 := by
    simp only [rem57,Nat.reduceAdd,Nat.reduceMod] at third58
    omega
  clear edge57 out58 pair58 third58 row57

  have row58 := split_three (R 58) (hw (58 : Fin 228))
  rw [a58,b58] at row58
  change R 58=14::14::C 58::S 58 at row58
  have edge58 := h 58 (by decide)
  change Accept (rightFrame (tableFrame 58) 1 5 10)
    ([14,14]++R 58) ([10,10]++R 59) at edge58
  rw [row58] at edge58
  have out59 := high_three (tableFrame 58) 14 14 14 (C 58) 1 5 10
    (S 58) (R 59) rfl rfl (hw (59 : Fin 228)) edge58
  change highPairValue 14 14 1 ((14+(C 58+K 58)/10)/10)=coeff (R 59) 0 ∧
    highPairValue 14 14 1 ((C 58+K 58)/10)=coeff (R 59) 1 ∧
    highPairValue 14 (C 58) 1 (K 58)=C 59 at out59
  have q58 : (C 58+K 58)/10=0 := by omega
  have a59 : coeff (R 59) 0=10 := by
    simpa only [q58,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using out59.1.symm
  have b59 : coeff (R 59) 1=10 := by
    simpa only [q58,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using out59.2.1.symm
  have third59 := out59.2.2
  change (C 58+1)%10+(14+(C 58+K 58)/10)%10=C 59 at third59
  have rem58 : (C 58+1)%10=C 58+1 := Nat.mod_eq_of_lt (by omega)
  have c59eq : C 59=8+K 57 := by
    simp only [q58,rem58,Nat.reduceAdd,Nat.reduceMod] at third59
    omega
  clear edge58 out59 row58 third59

  have row59 := split_three (R 59) (hw (59 : Fin 228))
  rw [a59,b59] at row59
  change R 59=10::10::C 59::S 59 at row59
  have edge59 := h 59 (by decide)
  change Accept (rightFrame (tableFrame 59) 1 1 2)
    ([10,10]++R 59) ([2,2]++R 60) at edge59
  rw [row59] at edge59
  have out60 := low_three (tableFrame 59) 10 10 10 (C 59) 1 1 2
    (S 59) (R 60) rfl rfl (hw (60 : Fin 228)) edge59
  change lowJointValue 10 10 1 ((C 59+K 59)/10)=
      (coeff (R 60) 0,coeff (R 60) 1) ∧
    lowJointValue 10 (C 59) 1 (K 59)=(coeff (R 60) 1,C 60) at out60
  have q59bound : (C 59+K 59)/10≤1 := by omega
  have q59cases : (C 59+K 59)/10=0 ∨ (C 59+K 59)/10=1 := by omega
  have q59 : (C 59+K 59)/10=1 := by
    rcases q59cases with zero|one
    · have pair60 : (2,1)=(coeff (R 60) 0,coeff (R 60) 1) := by
        simpa only [zero,lowJointValue,N76RightLowPairProjection.lowPairValue,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using out60.1
      have a60 : coeff (R 60) 0=2 := (congrArg Prod.fst pair60).symm
      have b60 : coeff (R 60) 1=1 := (congrArg Prod.snd pair60).symm
      have ret := returning_right R h
      have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
      have firstCap : (capA 0 R ret (60 : Fin 228) : Nat)=2 := by
        change (R 60).headD 0=2
        simpa only [coeff_zero] using a60
      have secondCap : (capB 0 R ret (60 : Fin 228) : Nat)=1 := by
        change (R 60).tail.headD 0=1
        simpa only [coeff_one] using b60
      exact False.elim (N76RightPhaseFiftySevenPrefix1616ThirdCut.prefix_orbit_phase60_ne_2_1 (capA 0 R ret) (capB 0 R ret)
        orbit firstCap secondCap)
    · exact one
  have one57 : K 57=1 := by omega
  have one59 : K 59=1 := by omega
  have c58 : C 58=4 := by omega
  have c59 : C 59=9 := by omega
  have pair60 : (2,2)=(coeff (R 60) 0,coeff (R 60) 1) := by
    simpa only [q59,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using out60.1
  have third60 := congrArg Prod.snd out60.2
  have c60 : C 60=0 := by
    simpa only [c59,one59,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using third60.symm
  exact ⟨one57,one59,⟨a58,b58,c58⟩,⟨a59,b59,c59⟩,
    (congrArg Prod.fst pair60).symm,(congrArg Prod.snd pair60).symm,c60⟩

private theorem actual55_prefix4816_trace_width
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a55 : coeff (R 55) 0=4) (b55 : coeff (R 55) 1=8)
    (c55 : coeff (R 55) 2=16) :
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    (coeff (R 56) 0=8 ∧ coeff (R 56) 1=17 ∧ coeff (R 56) 2=12+K 55) ∧
    (coeff (R 57) 0=16 ∧ coeff (R 57) 1=16 ∧ coeff (R 57) 2=11+K 55) ∧
    (∀ p : Fin 228,4≤(R p).length) := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  change
    (coeff (R 56) 0=8 ∧ coeff (R 56) 1=17 ∧ C 56=12+K 55) ∧
    (coeff (R 57) 0=16 ∧ coeff (R 57) 1=16 ∧ C 57=11+K 55) ∧
    (∀ p : Fin 228,4≤(R p).length)
  have hk55 : K 55≤1 := actual_suffix_bound R h (55 : Fin 228) 3
  have hk56 : K 56≤1 := actual_suffix_bound R h (56 : Fin 228) 3
  have row55 := split_three (R 55) (hw (55 : Fin 228))
  rw [a55,b55,c55] at row55
  have edge55 := h 55 (by decide)
  change Accept (rightFrame (tableFrame 55) 0 4 8)
    ([4,4]++R 55) ([8,8]++R 56) at edge55
  rw [row55] at edge55
  have out56 := low_three (tableFrame 55) 4 4 8 16 0 4 8
    (S 55) (R 56) rfl rfl (hw (56 : Fin 228)) edge55
  change lowJointValue 4 8 0 ((16+K 55)/10)=
      (coeff (R 56) 0,coeff (R 56) 1) ∧
    lowJointValue 8 16 0 (K 55)=(coeff (R 56) 1,C 56) at out56
  have q55 : (16+K 55)/10=1 := by omega
  have pair56 : (8,17)=(coeff (R 56) 0,coeff (R 56) 1) := by
    simpa only [q55,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
      using out56.1
  have a56 : coeff (R 56) 0=8 := (congrArg Prod.fst pair56).symm
  have b56 : coeff (R 56) 1=17 := (congrArg Prod.snd pair56).symm
  have third56 := congrArg Prod.snd out56.2
  change 16%10+(16+K 55)%10=C 56 at third56
  have rem55 : (16+K 55)%10=6+K 55 := by omega
  have c56eq : C 56=12+K 55 := by
    simp only [rem55,Nat.reduceMod] at third56
    omega
  clear edge55 out56 row55 third56 pair56

  have row56 := split_three (R 56) (hw (56 : Fin 228))
  rw [a56,b56] at row56
  change R 56=8::17::C 56::S 56 at row56
  have edge56 := h 56 (by decide)
  change Accept (rightFrame (tableFrame 56) 0 8 16)
    ([8,8]++R 56) ([16,16]++R 57) at edge56
  rw [row56] at edge56
  have out57 := high_three (tableFrame 56) 8 8 17 (C 56) 0 8 16
    (S 56) (R 57) rfl rfl (hw (57 : Fin 228)) edge56
  change
    highPairValue 8 8 0 ((17+(C 56+K 56)/10)/10)=coeff (R 57) 0 ∧
    highPairValue 8 17 0 ((C 56+K 56)/10)=coeff (R 57) 1 ∧
    highPairValue 17 (C 56) 0 (K 56)=C 57 at out57
  have q56 : (C 56+K 56)/10=1 := by omega
  have a57 : coeff (R 57) 0=16 := by
    simpa only [q56,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out57.1.symm
  have b57 : coeff (R 57) 1=16 := by
    simpa only [q56,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out57.2.1.symm
  have third57 := out57.2.2
  change (C 56+1)%10+(17+(C 56+K 56)/10)%10=C 57 at third57
  have rem56 : (C 56+1)%10=3+K 55 := by omega
  have c57eq : C 57=11+K 55 := by
    simp only [q56,rem56,Nat.reduceAdd,Nat.reduceMod] at third57
    omega
  clear edge56 out57 row56 third57
  have width : 4≤(R 55).length := by
    have cases55 : K 55=0 ∨ K 55=1 := by omega
    rcases cases55 with zero|one
    · have c57 : coeff (R 57) 2=11 := by change C 57=11; omega
      have forced := right228_phase57_prefix161611_actual_carries R h hw a57 b57 c57
      have one57 : exitCarry ((R 57).drop 3).reverse 0=1 := forced.1
      have w57 := zero_inlet_one_forces_width (R 57) 3 one57
      have len55 := actual_row_length R h 55 (by decide)
      have len57 := actual_row_length R h 57 (by decide)
      omega
    · exact zero_inlet_one_forces_width (R 55) 3 one
  have allWidth : ∀ p : Fin 228,4≤(R p).length := by
    intro p
    have len55 := actual_row_length R h 55 (by decide)
    have lenp := actual_row_length R h p p.isLt
    omega
  exact ⟨⟨a56,b56,c56eq⟩,⟨a57,b57,c57eq⟩,allWidth⟩

private theorem fourth55_zero_carry
    (d55 d56 d57 d58 d59 e55 e56 e57 e58 e59 : Nat)
    (hd55 : d55≤9)
    (he55 : e55≤1) (he56 : e56≤1) (he57 : e57≤1)
    (he58 : e58≤1) (he59 : e59≤1)
    (zero55 : (d55+e55)/10=0)
    (one57 : (d57+e57)/10=1) (one59 : (d59+e59)/10=1)
    (row56 : (d55+1)%10+(d55+e55)%10=d56)
    (row57 : (d56+1)%10+2+(d56+e56)/10=d57)
    (row58 : (d57+1)%10+(d57+e57)%10=d58)
    (row59 : d58%10+4+(d58+e58)/10=d59) :
    d55=8 ∧ e55=1 := by
  have d56bound : d56≤18 := by omega
  have q56bound : (d56+e56)/10≤1 := by omega
  have d57range : 9≤d57 ∧ d57≤12 := by omega
  have d57twelve : d57=12 := by
    by_cases twelve : d57=12
    · exact twelve
    · have cases57 : d57=9 ∨ d57=10 ∨ d57=11 := by omega
      have ecases57 : e57=0 ∨ e57=1 := by omega
      rcases cases57 with rfl|rfl|rfl <;> rcases ecases57 with rfl|rfl
      all_goals
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at one57 row58
      all_goals omega
  have q56cases : (d56+e56)/10=0 ∨ (d56+e56)/10=1 := by omega
  have d56eighteen : d56=18 := by
    rcases q56cases with zero|one
    · rw [zero,d57twelve] at row57
      omega
    · rw [one,d57twelve] at row57
      omega
  have short55 : d55+e55≤9 := by omega
  have small55 : d55≤8 := by
    by_cases nine : d55=9
    · have e : e55=0 := by omega
      simp only [nine,e,Nat.reduceAdd,Nat.reduceMod] at row56
      omega
    · omega
  have first55 : (d55+1)%10=d55+1 := Nat.mod_eq_of_lt (by omega)
  have second55 : (d55+e55)%10=d55+e55 := Nat.mod_eq_of_lt (by omega)
  rw [first55,second55,d56eighteen] at row56
  constructor <;> omega

private theorem actual55_prefix4816_small_fourth
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a55 : coeff (R 55) 0=4) (b55 : coeff (R 55) 1=8)
    (c55 : coeff (R 55) 2=16) (small55 : coeff (R 55) 3≤9) :
    let D := fun t : Nat => coeff (R t) 3
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    (D 55=8 ∧ E 55=1 ∧ K 55=0) ∨ (D 55=9 ∧ E 55=1 ∧ K 55=1) := by
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let T := fun t : Nat => (R t).drop 4
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  let E := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  change D 55≤9 at small55
  change (D 55=8 ∧ E 55=1 ∧ K 55=0) ∨ (D 55=9 ∧ E 55=1 ∧ K 55=1)
  rcases actual55_prefix4816_trace_width R h hw a55 b55 c55 with
    ⟨⟨a56,b56,c56eq⟩,⟨a57,b57,c57eq⟩,hw4⟩
  change C 56=12+K 55 at c56eq
  change C 57=11+K 55 at c57eq
  have hk55 : K 55≤1 := actual_suffix_bound R h (55 : Fin 228) 3
  have he55 : E 55≤1 := actual_suffix_bound R h (55 : Fin 228) 4
  have carry55 : K 55=(D 55+E 55)/10 :=
    fourth_exit (R 55) (hw4 (55 : Fin 228)) (tableFrame 55).highIn
  have cases55 : K 55=0 ∨ K 55=1 := by omega
  rcases cases55 with zero55|one55
  · have c56 : coeff (R 56) 2=12 := by change C 56=12; omega
    have c57 : coeff (R 57) 2=11 := by change C 57=11; omega
    rcases right228_phase57_prefix161611_actual_carries R h hw a57 b57 c57 with
      ⟨one57,one59,⟨a58,b58,c58⟩,_,_⟩
    change K 57=1 at one57
    change K 59=1 at one59
    have hk56 : K 56≤1 := actual_suffix_bound R h (56 : Fin 228) 3
    have hk58 : K 58≤1 := actual_suffix_bound R h (58 : Fin 228) 3
    have he56 : E 56≤1 := actual_suffix_bound R h (56 : Fin 228) 4
    have he57 : E 57≤1 := actual_suffix_bound R h (57 : Fin 228) 4
    have he58 : E 58≤1 := actual_suffix_bound R h (58 : Fin 228) 4
    have he59 : E 59≤1 := actual_suffix_bound R h (59 : Fin 228) 4
    have carry56 : K 56=(D 56+E 56)/10 :=
      fourth_exit (R 56) (hw4 (56 : Fin 228)) (tableFrame 56).highIn
    have carry57 : K 57=(D 57+E 57)/10 :=
      fourth_exit (R 57) (hw4 (57 : Fin 228)) (tableFrame 57).highIn
    have carry58 : K 58=(D 58+E 58)/10 :=
      fourth_exit (R 58) (hw4 (58 : Fin 228)) (tableFrame 58).highIn
    have carry59 : K 59=(D 59+E 59)/10 :=
      fourth_exit (R 59) (hw4 (59 : Fin 228)) (tableFrame 59).highIn

    have row55 := split_four (R 55) (hw4 (55 : Fin 228))
    rw [a55,b55,c55] at row55
    change R 55=4::8::16::D 55::T 55 at row55
    have edge55 := h 55 (by decide)
    change Accept (rightFrame (tableFrame 55) 0 4 8)
      ([4,4]++R 55) ([8,8]++R 56) at edge55
    rw [row55] at edge55
    have long56 : 5<([8,8]++R (56 : Nat)).length := by
      have width : 4≤(R (56 : Nat)).length := hw4 (56 : Fin 228)
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    have out56 := actual_low_value (tableFrame 55) [4,4,4,8] (T 55)
      ([8,8]++R 56) 16 (D 55) 0 4 8 4 rfl rfl long56 edge55
    change lowJointValue 16 (D 55) 0 (E 55)=(C 56,D 56) at out56
    have fourth56 := congrArg Prod.snd out56
    change (D 55+1)%10+(D 55+E 55)%10=D 56 at fourth56
    clear edge55 out56 row55

    have row56 := split_four (R 56) (hw4 (56 : Fin 228))
    rw [a56,b56,c56] at row56
    change R 56=8::17::12::D 56::T 56 at row56
    have edge56 := h 56 (by decide)
    change Accept (rightFrame (tableFrame 56) 0 8 16)
      ([8,8]++R 56) ([16,16]++R 57) at edge56
    rw [row56] at edge56
    have long57 : 5<([16,16]++R (57 : Nat)).length := by
      have width : 4≤(R (57 : Nat)).length := hw4 (57 : Fin 228)
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    have fourth57 := actual_high_value (tableFrame 56) [8,8,8,17] (T 56)
      ([16,16]++R 57) 12 (D 56) 0 8 16 5 rfl rfl long57 edge56
    change (D 56+1)%10+(12+(D 56+E 56)/10)%10=D 57 at fourth57
    have rem56 : (12+K 56)%10=2+K 56 := by omega
    rw [←carry56,rem56,carry56] at fourth57
    clear edge56 row56

    have row57 := split_four (R 57) (hw4 (57 : Fin 228))
    rw [a57,b57,c57] at row57
    change R 57=16::16::11::D 57::T 57 at row57
    have edge57 := h 57 (by decide)
    change Accept (rightFrame (tableFrame 57) 1 7 14)
      ([16,16]++R 57) ([14,14]++R 58) at edge57
    rw [row57] at edge57
    have long58 : 5<([14,14]++R (58 : Nat)).length := by
      have width : 4≤(R (58 : Nat)).length := hw4 (58 : Fin 228)
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    have out58 := actual_low_value (tableFrame 57) [16,16,16,16] (T 57)
      ([14,14]++R 58) 11 (D 57) 1 7 14 4 rfl rfl long58 edge57
    change lowJointValue 11 (D 57) 1 (E 57)=(C 58,D 58) at out58
    have fourth58 := congrArg Prod.snd out58
    change (D 57+1)%10+(D 57+E 57)%10=D 58 at fourth58
    clear edge57 out58 row57

    have row58 := split_four (R 58) (hw4 (58 : Fin 228))
    rw [a58,b58,c58] at row58
    change R 58=14::14::4::D 58::T 58 at row58
    have edge58 := h 58 (by decide)
    change Accept (rightFrame (tableFrame 58) 1 5 10)
      ([14,14]++R 58) ([10,10]++R 59) at edge58
    rw [row58] at edge58
    have long59 : 5<([10,10]++R (59 : Nat)).length := by
      have width : 4≤(R (59 : Nat)).length := hw4 (59 : Fin 228)
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    have fourth59 := actual_high_value (tableFrame 58) [14,14,14,14] (T 58)
      ([10,10]++R 59) 4 (D 58) 1 5 10 5 rfl rfl long59 edge58
    change (D 58+0)%10+(4+(D 58+E 58)/10)%10=D 59 at fourth59
    have rem58 : (4+K 58)%10=4+K 58 := Nat.mod_eq_of_lt (by omega)
    rw [←carry58,rem58,carry58,Nat.add_zero] at fourth59
    clear edge58 row58
    have selected := fourth55_zero_carry
      (D 55) (D 56) (D 57) (D 58) (D 59)
      (E 55) (E 56) (E 57) (E 58) (E 59)
      small55 he55 he56 he57 he58 he59
      (by omega) (by omega) (by omega)
      fourth56 (by simpa only [Nat.add_assoc] using fourth57)
      fourth58 (by simpa only [Nat.add_assoc] using fourth59)
    exact Or.inl ⟨selected.1,selected.2,zero55⟩
  · have d55 : D 55=9 := by omega
    have e55 : E 55=1 := by omega
    exact Or.inr ⟨d55,e55,one55⟩

private theorem fifth53_options
    (f g d : Nat) (hg : g≤1) (zero : (f+g)/10=0)
    (casesD : d=9 ∨ d=18)
    (row : (f+1)%10+(f+g)%10=d) :
    (f=4 ∧ g=0 ∧ d=9) ∨ (f=8 ∧ g=1 ∧ d=18) ∨
      (f=9 ∧ g=0 ∧ d=9) := by
  have small : f+g≤9 := by omega
  by_cases nine : f=9
  · have gzero : g=0 := by omega
    simp only [nine,gzero,Nat.reduceAdd,Nat.reduceMod] at row
    exact Or.inr (Or.inr ⟨nine,gzero,by omega⟩)
  · have left : (f+1)%10=f+1 := Nat.mod_eq_of_lt (by omega)
    have right : (f+g)%10=f+g := Nat.mod_eq_of_lt (by omega)
    rw [left,right] at row
    omega

/-- The actual fourth53 value 14 leaves three correlated fifth53 cases. -/
theorem right228_phase49_fourth53_fourteen_fifth_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) (d53 : coeff (R 53) 3=14) :
    let C := fun t : Nat => coeff (R t) 2
    let D := fun t : Nat => coeff (R t) 3
    let F := fun t : Nat => coeff (R t) 4
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    let G := fun t : Nat =>
      exitCarry ((R t).drop 5).reverse (tableFrame t).highIn
    E 53=0 ∧ K 54=1 ∧ C 54=9 ∧ C 55=16 ∧
    (∀ p : Fin 228,5≤(R p).length) ∧
    ((F 53=4 ∧ G 53=0 ∧ D 54=9 ∧ D 55=9 ∧ E 55=1 ∧ K 55=1) ∨
     (F 53=8 ∧ G 53=1 ∧ D 54=18 ∧ D 55=8 ∧ E 55=1 ∧ K 55=0) ∨
     (F 53=9 ∧ G 53=0 ∧ D 54=9 ∧ D 55=9 ∧ E 55=1 ∧ K 55=1)) := by
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let T := fun t : Nat => (R t).drop 4
  let U := fun t : Nat => (R t).drop 5
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  let E := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  let G := fun t : Nat => exitCarry (U t).reverse (tableFrame t).highIn
  change E 53=0 ∧ K 54=1 ∧ C 54=9 ∧ C 55=16 ∧
    (∀ p : Fin 228,5≤(R p).length) ∧
    ((F 53=4 ∧ G 53=0 ∧ D 54=9 ∧ D 55=9 ∧ E 55=1 ∧ K 55=1) ∨
     (F 53=8 ∧ G 53=1 ∧ D 54=18 ∧ D 55=8 ∧ E 55=1 ∧ K 55=0) ∨
     (F 53=9 ∧ G 53=0 ∧ D 54=9 ∧ D 55=9 ∧ E 55=1 ∧ K 55=1))
  rcases N76RightPhaseFortyNinePrefix8149One51One53.right228_phase49_prefix8149_actual_carry_strip R h hw a49 b49 c49 with
    ⟨_,_,_,_,⟨a53,b53,c53⟩,⟨a54,b54⟩,_,_⟩
  rcases N76RightPhaseFortyNinePrefix8149FourthOptions.right228_phase49_prefix8149_fourth_options R h hw a49 b49 c49 with
    ⟨_,_,_,_,_,_,⟨third54,third55⟩,_⟩
  change (D 53+1)%10+(D 53+E 53)%10=C 54 at third54
  change C 54%10+(6+(C 54+K 54)/10)%10=C 55 at third55
  have late := N76RightPhaseFortyNineFourthLateCarryOptions.right228_phase49_prefix8149_late_fourth_carry_options R h hw a49 b49 c49
  obtain ⟨zero53,one54⟩ := late.2.2.1 d53
  change E 53=0 at zero53
  change K 54=1 at one54
  change D 53=14 at d53
  have c54 : C 54=9 := by
    simpa only [d53,zero53,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero]
      using third54.symm
  have c55 : C 55=16 := by
    simpa only [c54,one54,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using third55.symm
  obtain ⟨a55,b55⟩ := actual54_pair26_next_pair R h hw a54 b54
  have hw4 := (actual55_prefix4816_trace_width R h hw a55 b55 c55).2.2
  have carry54 : K 54=(D 54+E 54)/10 :=
    fourth_exit (R 54) (hw4 (54 : Fin 228)) (tableFrame 54).highIn

  have row54 := split_four (R 54) (hw4 (54 : Fin 228))
  rw [a54,b54] at row54
  change R 54=2::6::C 54::D 54::T 54 at row54
  rw [c54] at row54
  have d54bound : D 54≤18 :=
    (h 54 (by decide)).1 (D 54) (by rw [row54]; simp)
  have edge54 := h 54 (by decide)
  change Accept (rightFrame (tableFrame 54) 0 2 4)
    ([2,2]++R 54) ([4,4]++R 55) at edge54
  rw [row54] at edge54
  have long55 : 5<([4,4]++R (55 : Nat)).length := by
    have width : 4≤(R (55 : Nat)).length := hw4 (55 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fourth55 := actual_high_value (tableFrame 54) [2,2,2,6] (T 54)
    ([4,4]++R 55) 9 (D 54) 0 2 4 5 rfl rfl long55 edge54
  change (D 54+0)%10+(9+(D 54+E 54)/10)%10=D 55 at fourth55
  rw [←carry54,one54] at fourth55
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at fourth55
  have small55 : D 55≤9 := by omega
  have fourthCases := actual55_prefix4816_small_fourth R h hw a55 b55 c55 small55
  change (D 55=8 ∧ E 55=1 ∧ K 55=0) ∨
    (D 55=9 ∧ E 55=1 ∧ K 55=1) at fourthCases
  have d54cases : D 54=9 ∨ D 54=18 := by
    have e54bound : E 54≤1 := actual_suffix_bound R h (54 : Fin 228) 4
    omega
  clear edge54 row54

  have row53 := split_four (R 53) (hw4 (53 : Fin 228))
  rw [a53,b53,c53,show coeff (R 53) 3=14 from d53] at row53
  change R 53=10::10::12::14::T 53 at row53
  have width53 : 5≤(R (53 : Nat)).length := by
    cases tail : T 53 with
    | nil =>
      have edge53 := h 53 (by decide)
      change Accept (rightFrame (tableFrame 53) 1 1 2)
        ([10,10]++R 53) ([2,2]++R 54) at edge53
      have literal : R 53=[10,10,12,14] := by
        simpa only [tail] using row53
      rw [literal] at edge53
      have whole := edge53.2.2.1
      change [2,2,2,2,6,9,11]=([2,2,2]++R 54)++[] at whole
      simp only [List.append_nil] at whole
      have boundary := congrArg (fun V : List Nat => coeff V 6) whole
      change 11=D 54 at boundary
      omega
    | cons _f _V =>
      have lengths := congrArg List.length row53
      simp only [tail,List.length_cons] at lengths
      omega
  have hw5 : ∀ p : Fin 228,5≤(R p).length := by
    intro p
    have len53 := actual_row_length R h 53 (by decide)
    have lenp := actual_row_length R h p p.isLt
    omega
  have five53 := split_five (R 53) width53
  rw [a53,b53,c53,show coeff (R 53) 3=14 from d53] at five53
  change R 53=10::10::12::14::F 53::U 53 at five53
  have drop53 : T 53=F 53::U 53 := by
    change (R 53).drop 4=coeff (R 53) 4::(R 53).drop 5
    rw [five53]
    rfl
  have zeroF : (F 53+G 53)/10=0 := by
    have zero := zero53
    change exitCarry (T 53).reverse 0=0 at zero
    rw [drop53,reverse_exit] at zero
    exact zero
  have hg53 : G 53≤1 := actual_suffix_bound R h (53 : Fin 228) 5
  have edge53 := h 53 (by decide)
  change Accept (rightFrame (tableFrame 53) 1 1 2)
    ([10,10]++R 53) ([2,2]++R 54) at edge53
  rw [five53] at edge53
  have long54 : 5<([2,2]++R (54 : Nat)).length := by
    have width : 4≤(R (54 : Nat)).length := hw4 (54 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have out54 := actual_low_value (tableFrame 53) [10,10,10,10,12] (U 53)
    ([2,2]++R 54) 14 (F 53) 1 1 2 4 rfl rfl long54 edge53
  change lowJointValue 14 (F 53) 1 (G 53)=(C 54,D 54) at out54
  have fourth54 := congrArg Prod.snd out54
  change (F 53+1)%10+(F 53+G 53)%10=D 54 at fourth54
  have options := fifth53_options (F 53) (G 53) (D 54)
    hg53 zeroF d54cases fourth54
  refine ⟨zero53,one54,c54,c55,hw5,?_⟩
  rcases options with first|second|third
  · exact Or.inl ⟨first.1,first.2.1,first.2.2,by omega,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨second.1,second.2.1,second.2.2,
      by omega,by omega,by omega⟩)
  · exact Or.inr (Or.inr ⟨third.1,third.2.1,third.2.2,
      by omega,by omega,by omega⟩)

/-- The original high52 row couples the fourth and fifth target cells. -/
private theorem actual52_fourth14_fifth_lower
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw5 : ∀ p : Fin 228,5≤(R p).length)
    (a52 : coeff (R 52) 0=14) (b52 : coeff (R 52) 1=14)
    (c52 : coeff (R 52) 2=16) (d53 : coeff (R 53) 3=14) :
    (coeff (R 52) 3=7 ∨ coeff (R 52) 3=16) ∧
      6≤coeff (R 53) 4 := by
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let S := fun t : Nat => (R t).drop 5
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
  let G := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  change D 53=14 at d53
  change (D 52=7 ∨ D 52=16) ∧ 6≤F 53
  have e52upper : E 52≤1 := actual_suffix_bound R h (52 : Fin 228) 4
  have row52 := split_five (R 52) (hw5 (52 : Fin 228))
  rw [a52,b52,c52] at row52
  change R 52=14::14::16::D 52::F 52::S 52 at row52
  have d52upper : D 52≤18 :=
    (h 52 (by decide)).1 (D 52) (by rw [row52]; simp)
  have drop52 : (R 52).drop 4=F 52::S 52 := by
    rw [row52] <;> rfl
  have e52eq : E 52=(F 52+G 52)/10 := by
    change exitCarry ((R 52).drop 4).reverse 0=
      (F 52+exitCarry (S 52).reverse 0)/10
    rw [drop52,reverse_exit]
  have edge52 := h 52 (by decide)
  change Accept (rightFrame (tableFrame 52) 1 5 10)
    ([14,14]++R 52) ([10,10]++R 53) at edge52
  rw [row52] at edge52
  have long53 : 6<([10,10]++R (53 : Nat)).length := by
    have width : 5≤(R (53 : Nat)).length := hw5 (53 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fourth53 := actual_high_value (tableFrame 52) [14,14,14,14]
    (F 52::S 52) ([10,10]++R 53) 16 (D 52) 1 5 10 5
    rfl rfl (by omega) edge52
  rw [reverse_exit] at fourth53
  change (D 52+1)%10+(16+(D 52+(F 52+G 52)/10)/10)%10=D 53 at fourth53
  rw [←e52eq,d53] at fourth53
  have fifth53 := actual_high_value (tableFrame 52) [14,14,14,14,16]
    (S 52) ([10,10]++R 53) (D 52) (F 52) 1 5 10 6
    rfl rfl long53 edge52
  change (F 52+(D 52+1)/10)%10+
    (D 52+(F 52+G 52)/10)%10=F 53 at fifth53
  rw [←e52eq] at fifth53
  clear edge52 row52 drop52 e52eq
  have quotient52 : (D 52+E 52)/10=0 ∨ (D 52+E 52)/10=1 := by omega
  have d52cases : D 52=7 ∨ D 52=16 := by
    rcases quotient52 with zero|one
    · rw [zero] at fourth53
      simp only [Nat.add_zero,Nat.reduceMod] at fourth53
      omega
    · rw [one] at fourth53
      simp only [Nat.reduceAdd,Nat.reduceMod] at fourth53
      omega
  refine ⟨d52cases,?_⟩
  have e52cases : E 52=0 ∨ E 52=1 := by omega
  rcases d52cases with d|d <;> rcases e52cases with e|e <;>
    simp only [d,e,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
      at fifth53 <;> omega

/-- The actual high52 predecessor excludes the fifth53 value4 from the original branch. -/
theorem right228_phase49_fourth53_fourteen_fifth_eight_or_nine
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) (d53 : coeff (R 53) 3=14) :
    let C := fun t : Nat => coeff (R t) 2
    let D := fun t : Nat => coeff (R t) 3
    let F := fun t : Nat => coeff (R t) 4
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    let G := fun t : Nat =>
      exitCarry ((R t).drop 5).reverse (tableFrame t).highIn
    E 53=0 ∧ K 54=1 ∧ C 54=9 ∧ C 55=16 ∧
    (∀ p : Fin 228,5≤(R p).length) ∧ (D 52=7 ∨ D 52=16) ∧
    ((F 53=8 ∧ G 53=1 ∧ D 54=18 ∧ D 55=8 ∧ E 55=1 ∧ K 55=0) ∨
     (F 53=9 ∧ G 53=0 ∧ D 54=9 ∧ D 55=9 ∧ E 55=1 ∧ K 55=1)) := by
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame t).highIn
  change E 53=0 ∧ K 54=1 ∧ C 54=9 ∧ C 55=16 ∧
    (∀ p : Fin 228,5≤(R p).length) ∧ (D 52=7 ∨ D 52=16) ∧
    ((F 53=8 ∧ G 53=1 ∧ D 54=18 ∧ D 55=8 ∧ E 55=1 ∧ K 55=0) ∨
     (F 53=9 ∧ G 53=0 ∧ D 54=9 ∧ D 55=9 ∧ E 55=1 ∧ K 55=1))
  rcases right228_phase49_fourth53_fourteen_fifth_options
      R h hw a49 b49 c49 d53 with
    ⟨zero53,one54,c54,c55,hw5,casesF⟩
  rcases N76RightPhaseFortyNinePrefix8149One51One53.right228_phase49_prefix8149_actual_carry_strip R h hw a49 b49 c49 with
    ⟨_,_,_,⟨a52,b52,c52⟩,_,_,_,_⟩
  have cut := actual52_fourth14_fifth_lower R h hw5 a52 b52 c52 d53
  refine ⟨zero53,one54,c54,c55,hw5,cut.1,?_⟩
  rcases casesF with four|eight|nine
  · have lower : 6≤F 53 := cut.2
    have small : F 53=4 := four.1
    omega
  · exact Or.inl eight
  · exact Or.inr nine

end N76RightPhaseFortyNineFourthFourteenFifth

#print axioms N76RightPhaseFortyNineFourthFourteenFifth.right228_phase57_prefix161611_actual_carries
#print axioms N76RightPhaseFortyNineFourthFourteenFifth.right228_phase49_fourth53_fourteen_fifth_options

#print axioms N76RightPhaseFortyNineFourthFourteenFifth.right228_phase49_fourth53_fourteen_fifth_eight_or_nine
