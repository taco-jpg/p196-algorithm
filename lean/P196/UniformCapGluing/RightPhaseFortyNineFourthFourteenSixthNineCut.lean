import P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenFifth

/-!
Source-only restriction of the actual phase49[8,14,9] branch.
When fourth53=14 and fifth53=8, sixth53 cannot equal9.
The proof keeps the original moving53 and high54 rows and their shared
suffix exits. Width seven is derived from the actual phase53 exit.
Copied supports receive zero repeated mathematical credit.
No full-cap exclusion or native acceptance is claimed.
-/
namespace N76RightPhaseFortyNineFourthFourteenSixthNineCut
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

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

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

private theorem fifth_exit
    (V : List Nat) (hv : 5≤V.length) (hi : Nat) :
    exitCarry (V.drop 4).reverse hi=
      (coeff V 4+exitCarry (V.drop 5).reverse hi)/10 := by
  have row := split_five V hv
  have suffix : V.drop 4=coeff V 4::V.drop 5 := by
    rw [row]
    rfl
  rw [suffix,reverse_exit]

private theorem sixth_exit
    (V : List Nat) (hv : 6≤V.length) (hi : Nat) :
    exitCarry (V.drop 5).reverse hi=
      (coeff V 5+exitCarry (V.drop 6).reverse hi)/10 := by
  have row := split_six V hv
  have suffix : V.drop 5=coeff V 5::V.drop 6 := by
    rw [row]
    rfl
  rw [suffix,reverse_exit]

private theorem split_seven (V : List Nat) (hv : 7≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::coeff V 5::
      coeff V 6::V.drop 7 := by
  match V with
  | a::b::c::d::e::f::g::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv
  | [_,_,_,_,_] => simp at hv
  | [_,_,_,_,_,_] => simp at hv

private theorem seventh_exit
    (V : List Nat) (hv : 7≤V.length) (hi : Nat) :
    exitCarry (V.drop 6).reverse hi=
      (coeff V 6+exitCarry (V.drop 7).reverse hi)/10 := by
  have row := split_seven V hv
  have suffix : V.drop 6=coeff V 6::V.drop 7 := by
    rw [row]
    rfl
  rw [suffix,reverse_exit]

private theorem aligned_one_upper
    (y j x : Nat) (yupper : y≤18) (jupper : j≤1)
    (one : (y+j)/10=1)
    (row : y%10+(y+j)%10=x) : x≤17 := by
  have ylower : 9≤y := by omega
  by_cases nine : y=9
  · have jone : j=1 := by omega
    rw [nine,jone] at row
    simp only [Nat.reduceAdd,Nat.reduceMod] at row
    omega
  · have yten : 10≤y := by omega
    have ydiv : y/10=1 := by omega
    omega

private theorem fifth55_one_forces_both
    (g54 g55 f55 : Nat) (g54upper : g54≤1) (g55upper : g55≤1)
    (row : (18+(9+g54)/10)%10=f55)
    (one55 : (f55+g55)/10=1) :
    g54=1 ∧ f55=9 ∧ g55=1 := by
  have choices : g54=0 ∨ g54=1 := by omega
  rcases choices with zero|one
  · have f : f55=8 := by
      simpa only [zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using row.symm
    omega
  · have f : f55=9 := by
      simpa only [one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using row.symm
    exact ⟨one,f,by omega⟩

private theorem shifted_one_impossible
    (x y i j : Nat) (xupper : x≤17) (iupper : i≤1) (jupper : j≤1)
    (one54 : (x+i)/10=1)
    (row : (x+1)%10=y)
    (one55 : (y+j)/10=1) : False := by
  have xlower : 9≤x := by omega
  have xdiv : (x+1)/10=1 := by omega
  have yupper : y≤8 := by omega
  omega

private theorem actual53_sixth9_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw7 : ∀ p : Fin 228,7≤(R p).length)
    (a53 : coeff (R 53) 0=10) (b53 : coeff (R 53) 1=10)
    (c53 : coeff (R 53) 2=12) (d53 : coeff (R 53) 3=14)
    (f53 : coeff (R 53) 4=8) (x53 : coeff (R 53) 5=9)
    (a54 : coeff (R 54) 0=2) (b54 : coeff (R 54) 1=6)
    (c54 : coeff (R 54) 2=9) (d54 : coeff (R 54) 3=18)
    (one53 : exitCarry ((R 53).drop 6).reverse (tableFrame 53).highIn=1)
    (one55 : exitCarry ((R 55).drop 4).reverse (tableFrame 55).highIn=1) :
    False := by
  let F := fun t : Nat => coeff (R t) 4
  let X := fun t : Nat => coeff (R t) 5
  let Y := fun t : Nat => coeff (R t) 6
  let T := fun t : Nat => (R t).drop 6
  let U := fun t : Nat => (R t).drop 7
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame t).highIn
  let I := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  let J := fun t : Nat => exitCarry (U t).reverse (tableFrame t).highIn
  change I 53=1 at one53
  have hw6 : ∀ p : Fin 228,6≤(R p).length := by
    intro p
    have width : 7≤(R p).length := hw7 p
    omega
  have hw5 : ∀ p : Fin 228,5≤(R p).length := by
    intro p
    have width : 7≤(R p).length := hw7 p
    omega
  have row53 := split_seven (R 53) (hw7 (53 : Fin 228))
  rw [a53,b53,c53,d53,f53,x53] at row53
  change R 53=10::10::12::14::8::9::Y 53::U 53 at row53
  have y53upper : Y 53≤18 :=
    (h 53 (by decide)).1 (Y 53) (by rw [row53]; simp)
  have j53upper : J 53≤1 := actual_suffix_bound R h (53 : Fin 228) 7
  have carry53 : I 53=(Y 53+J 53)/10 :=
    seventh_exit (R 53) (hw7 (53 : Fin 228)) (tableFrame 53).highIn
  have long54 : 8<([2,2]++R (54 : Nat)).length := by
    have width : 7≤(R (54 : Nat)).length := hw7 (54 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have long55 : 8<([4,4]++R (55 : Nat)).length := by
    have width : 7≤(R (55 : Nat)).length := hw7 (55 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

  have edge53 := h 53 (by decide)
  change Accept (rightFrame (tableFrame 53) 1 1 2)
    ([10,10]++R 53) ([2,2]++R 54) at edge53
  rw [row53] at edge53
  have fifthPair54 := actual_low_value (tableFrame 53) [10,10,10,10,12,14]
    (Y 53::U 53) ([2,2]++R 54) 8 9 1 1 2 5
    rfl rfl (by omega) edge53
  rw [reverse_exit] at fifthPair54
  change lowJointValue 8 9 1 ((Y 53+J 53)/10)=
    (coeff (R 54) 3,F 54) at fifthPair54
  rw [←carry53,one53] at fifthPair54
  have f54nine : F 54=9 := by
    have snd := congrArg Prod.snd fifthPair54
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
      using snd.symm
  have sixthPair54 := actual_low_value (tableFrame 53) [10,10,10,10,12,14,8]
    (U 53) ([2,2]++R 54) 9 (Y 53) 1 1 2 6
    rfl rfl (by omega) edge53
  have sixth54 := congrArg Prod.snd sixthPair54
  change Y 53%10+(Y 53+J 53)%10=X 54 at sixth54
  have x54upper : X 54≤17 :=
    aligned_one_upper (Y 53) (J 53) (X 54) y53upper j53upper
      (carry53.symm.trans one53) sixth54

  have row54 := split_six (R 54) (hw6 (54 : Fin 228))
  rw [a54,b54,c54,d54] at row54
  change R 54=2::6::9::18::F 54::X 54::T 54 at row54
  rw [f54nine] at row54
  have g54upper : G 54≤1 := actual_suffix_bound R h (54 : Fin 228) 5
  have g55upper : G 55≤1 := actual_suffix_bound R h (55 : Fin 228) 5
  have i54upper : I 54≤1 := actual_suffix_bound R h (54 : Fin 228) 6
  have i55upper : I 55≤1 := actual_suffix_bound R h (55 : Fin 228) 6
  have carry54 : G 54=(X 54+I 54)/10 :=
    sixth_exit (R 54) (hw6 (54 : Fin 228)) (tableFrame 54).highIn
  have carry55 : G 55=(X 55+I 55)/10 :=
    sixth_exit (R 55) (hw6 (55 : Fin 228)) (tableFrame 55).highIn
  have fifthCarry55 :
      exitCarry ((R 55).drop 4).reverse (tableFrame 55).highIn=
        (F 55+G 55)/10 :=
    fifth_exit (R 55) (hw5 (55 : Fin 228)) (tableFrame 55).highIn
  have fifthOne55 : (F 55+G 55)/10=1 := fifthCarry55.symm.trans one55

  have edge54 := h 54 (by decide)
  change Accept (rightFrame (tableFrame 54) 0 2 4)
    ([2,2]++R 54) ([4,4]++R 55) at edge54
  rw [row54] at edge54
  have fifth55 := actual_high_value (tableFrame 54) [2,2,2,6,9]
    (X 54::T 54) ([4,4]++R 55) 18 9 0 2 4 6
    rfl rfl (by omega) edge54
  rw [reverse_exit] at fifth55
  change 0+(18+(9+(X 54+I 54)/10)/10)%10=F 55 at fifth55
  simp only [Nat.zero_add] at fifth55
  rw [←carry54] at fifth55
  obtain ⟨g54one,_f55nine,g55one⟩ :=
    fifth55_one_forces_both (G 54) (G 55) (F 55)
      g54upper g55upper fifth55 fifthOne55
  have sixth55 := actual_high_value (tableFrame 54) [2,2,2,6,9,18]
    (T 54) ([4,4]++R 55) 9 (X 54) 0 2 4 7
    rfl rfl (by omega) edge54
  change (X 54+1)%10+(9+(X 54+I 54)/10)%10=X 55 at sixth55
  rw [←carry54,g54one] at sixth55
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at sixth55
  exact shifted_one_impossible (X 54) (X 55) (I 54) (I 55)
    x54upper i54upper i55upper (carry54.symm.trans g54one)
    sixth55 (carry55.symm.trans g55one)

/-- The original fourth53=14, fifth53=8 branch cannot have sixth53=9. -/
theorem right228_phase49_fourth53_fourteen_fifth_eight_sixth_nine_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) (d53 : coeff (R 53) 3=14)
    (f53 : coeff (R 53) 4=8) (x53 : coeff (R 53) 5=9) : False := by
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame t).highIn
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame t).highIn
  rcases N76RightPhaseFortyNineFourthFourteenFifth.right228_phase49_fourth53_fourteen_fifth_eight_or_nine
      R h hw a49 b49 c49 d53 with
    ⟨_,_,c54,_,_,_,casesF⟩
  have picked : G 53=1 ∧ coeff (R 54) 3=18 ∧
      exitCarry ((R 55).drop 4).reverse (tableFrame 55).highIn=1 := by
    rcases casesF with eight|nine
    · rcases eight with ⟨_,one,d54,_,one55,_⟩
      exact ⟨one,d54,one55⟩
    · have bad : coeff (R 53) 4=9 := nine.1
      omega
  rcases picked with ⟨g53one,d54,one55⟩
  have zeroInletOne : exitCarry ((R 53).drop 5).reverse 0=1 := g53one
  have width53six : 6≤(R (53 : Nat)).length :=
    zero_inlet_one_forces_width (R 53) 5 zeroInletOne
  have carry53 : G 53=(coeff (R 53) 5+I 53)/10 :=
    sixth_exit (R 53) width53six (tableFrame 53).highIn
  rw [x53] at carry53
  have i53upper : I 53≤1 := actual_suffix_bound R h (53 : Fin 228) 6
  have i53one : I 53=1 := by omega
  have zeroInletNext : exitCarry ((R 53).drop 6).reverse 0=1 := i53one
  have width53seven : 7≤(R (53 : Nat)).length :=
    zero_inlet_one_forces_width (R 53) 6 zeroInletNext
  have length53 := actual_row_length R h 53 (by decide)
  have hw7 : ∀ p : Fin 228,7≤(R p).length := by
    intro p
    have lengthp := actual_row_length R h p.val p.isLt
    change 7≤(R p.val).length
    omega
  rcases N76RightPhaseFortyNinePrefix8149One51One53.right228_phase49_prefix8149_actual_carry_strip R h hw a49 b49 c49 with
    ⟨_,_,_,_,⟨a53,b53,c53⟩,⟨a54,b54⟩,_,_⟩
  exact actual53_sixth9_impossible R h hw7
    a53 b53 c53 d53 f53 x53 a54 b54 c54 d54 i53one one55

end N76RightPhaseFortyNineFourthFourteenSixthNineCut

#print axioms N76RightPhaseFortyNineFourthFourteenSixthNineCut.right228_phase49_fourth53_fourteen_fifth_eight_sixth_nine_impossible
