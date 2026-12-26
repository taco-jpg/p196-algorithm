import P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenFifthEightStrip
import P196.UniformCapGluing.RightPhaseFortyNineFourthEightFifthTwo

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.

The original fourth53=14, fifth53=8 alternative is excluded using the
same actual rows at48,49,50 and51. The full high48 equations force the
sixth49 coefficient to be at least8. Its actual suffix carry zero
restricts it to8 or9; the original low49 and high50 edges then force
the sixth51 coefficient to be at least10, contradicting its actual
suffix carry zero. No fixed width or independent suffix port is
introduced. Existing copied supports receive zero repeated credit.
The predecessor adapter and fifth-strip theorem remain explicit dependencies.
-/
namespace N76RightPhaseFortyNineFourthFourteenFifthEightCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightSpatialFifthCoherence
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

private theorem sixth_exit
    (V : List Nat) (hv : 6≤V.length) (hi : Nat) :
    exitCarry (V.drop 5).reverse hi=
      (coeff V 5+exitCarry (V.drop 6).reverse hi)/10 := by
  have row := split_six V hv
  have suffix : V.drop 5=coeff V 5::V.drop 6 := by
    rw [row]
    rfl
  rw [suffix,reverse_exit]

private theorem prefixed_six_length
    (V : List Nat) (a b : Nat) (hv : 6≤V.length) :
    7<([a,b]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem predecessor_fifth_cases
    (d f g l : Nat) (dcase : d=2 ∨ d=11)
    (fupper : f≤18) (gupper : g≤1) (lupper : l≤1)
    (row : (f+(d+l)/10)%10+(d+(f+g)/10)%10=11) :
    (d=2 ∧ f=9 ∧ g=0) ∨ f=18 := by
  have carryBound : (f+g)/10≤1 := by omega
  have carryCases : (f+g)/10=0 ∨ (f+g)/10=1 := by omega
  rcases dcase with two|eleven
  · subst d
    have low : (2+l)/10=0 := by omega
    rw [low] at row
    simp only [Nat.add_zero] at row
    rcases carryCases with zero|one
    · rw [zero] at row
      simp only [Nat.reduceAdd,Nat.reduceMod] at row
      omega
    · rw [one] at row
      simp only [Nat.reduceAdd,Nat.reduceMod] at row
      omega
  · subst d
    have low : (11+l)/10=1 := by omega
    rw [low] at row
    rcases carryCases with zero|one
    · rw [zero] at row
      simp only [Nat.reduceAdd,Nat.reduceMod] at row
      omega
    · rw [one] at row
      simp only [Nat.reduceAdd,Nat.reduceMod] at row
      omega

private theorem predecessor_sixth_lower
    (d f g l x y : Nat) (dcase : d=2 ∨ d=11)
    (fupper : f≤18) (gupper : g≤1) (lupper : l≤1)
    (fifth : (f+(d+l)/10)%10+(d+(f+g)/10)%10=11)
    (sixth : (x+(f+(d+l)/10)/10)%10+(f+g)%10=y) :
    8≤y := by
  rcases predecessor_fifth_cases d f g l dcase fupper gupper lupper fifth
      with nine|eighteen
  · rcases nine with ⟨hd,hf,hg⟩
    subst d
    subst f
    subst g
    have low : (9+(2+l)/10)/10=0 := by omega
    rw [low] at sixth
    simp only [Nat.add_zero,Nat.reduceMod] at sixth
    omega
  · subst f
    have choices : g=0 ∨ g=1 := by omega
    rcases choices with zero|one
    · rw [zero] at sixth
      simp only [Nat.add_zero,Nat.reduceMod] at sixth
      omega
    · rw [one] at sixth
      simp only [Nat.reduceAdd,Nat.reduceMod] at sixth
      omega

private theorem low49_high50_impossible
    (x49 x50 x51 i49 i50 i51 : Nat)
    (lower49 : 8≤x49)
    (i49upper : i49≤1) (i50upper : i50≤1) (i51upper : i51≤1)
    (zero49 : (x49+i49)/10=0)
    (low49 : (x49+1)%10+(x49+i49)%10=x50)
    (high50 : x50%10+(2+(x50+i50)/10)%10=x51)
    (zero51 : (x51+i51)/10=0) : False := by
  have choices : x49=8 ∨ x49=9 := by omega
  rcases choices with eight|nine
  · subst x49
    have ichoices : i49=0 ∨ i49=1 := by omega
    rcases ichoices with zero|one
    · subst i49
      have value50 : x50=17 := by
        simpa only [Nat.reduceAdd,Nat.reduceMod] using low49.symm
      subst x50
      have carry50 : (17+i50)/10=1 := by omega
      rw [carry50] at high50
      simp only [Nat.reduceAdd,Nat.reduceMod] at high50
      omega
    · subst i49
      have value50 : x50=18 := by
        simpa only [Nat.reduceAdd,Nat.reduceMod] using low49.symm
      subst x50
      have carry50 : (18+i50)/10=1 := by omega
      rw [carry50] at high50
      simp only [Nat.reduceAdd,Nat.reduceMod] at high50
      omega
  · subst x49
    have izero : i49=0 := by omega
    subst i49
    have value50 : x50=9 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using low49.symm
    subst x50
    have carry50upper : (9+i50)/10≤1 := by omega
    have carrycases : (9+i50)/10=0 ∨ (9+i50)/10=1 := by omega
    rcases carrycases with zero|one
    · rw [zero] at high50
      simp only [Nat.reduceAdd,Nat.reduceMod] at high50
      omega
    · rw [one] at high50
      simp only [Nat.reduceAdd,Nat.reduceMod] at high50
      omega

private theorem actual48_to51_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw6 : ∀ p : Fin 228,6≤(R p).length)
    (d48cases : coeff (R 48) 3=2 ∨ coeff (R 48) 3=11)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) (d49 : coeff (R 49) 3=3)
    (f49 : coeff (R 49) 4=11)
    (zero49 : exitCarry ((R 49).drop 5).reverse (tableFrame 49).highIn=0)
    (a50 : coeff (R 50) 0=17) (b50 : coeff (R 50) 1=8)
    (c50 : coeff (R 50) 2=9) (d50 : coeff (R 50) 3=8)
    (f50 : coeff (R 50) 4=2)
    (zero51 : exitCarry ((R 51).drop 5).reverse (tableFrame 51).highIn=0) :
    False := by
  let A := fun t : Nat => coeff (R t) 0
  let B := fun t : Nat => coeff (R t) 1
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let X := fun t : Nat => coeff (R t) 5
  let T := fun t : Nat => (R t).drop 6
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame t).highIn
  let I := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  let P : List Nat := [2,2,A 48,B 48,C 48]
  let L : Nat := exitCarry P 0
  change D 48=2 ∨ D 48=11 at d48cases
  change G 49=0 at zero49
  change G 51=0 at zero51
  have long49 : 7<([4,4]++R (49 : Nat)).length :=
    prefixed_six_length (R 49) 4 4 (hw6 (49 : Fin 228))
  have long50 : 7<([8,8]++R (50 : Nat)).length :=
    prefixed_six_length (R 50) 8 8 (hw6 (50 : Fin 228))
  have long51 : 7<([16,16]++R (51 : Nat)).length :=
    prefixed_six_length (R 51) 16 16 (hw6 (51 : Fin 228))
  have row48 := split_six (R 48) (hw6 (48 : Fin 228))
  change R 48=A 48::B 48::C 48::D 48::F 48::X 48::T 48 at row48
  have row49 := split_six (R 49) (hw6 (49 : Fin 228))
  rw [a49,b49,c49,d49,f49] at row49
  change R 49=8::14::9::3::11::X 49::T 49 at row49
  have row50 := split_six (R 50) (hw6 (50 : Fin 228))
  rw [a50,b50,c50,d50,f50] at row50
  change R 50=17::8::9::8::2::X 50::T 50 at row50

  have g48upper : G 48≤1 := actual_suffix_bound R h (48 : Fin 228) 5
  have i49upper : I 49≤1 := actual_suffix_bound R h (49 : Fin 228) 6
  have i50upper : I 50≤1 := actual_suffix_bound R h (50 : Fin 228) 6
  have i51upper : I 51≤1 := actual_suffix_bound R h (51 : Fin 228) 6
  have carry48 : G 48=(X 48+I 48)/10 :=
    sixth_exit (R 48) (hw6 (48 : Fin 228)) (tableFrame 48).highIn
  have carry49 : G 49=(X 49+I 49)/10 :=
    sixth_exit (R 49) (hw6 (49 : Fin 228)) (tableFrame 49).highIn
  have carry51 : G 51=(X 51+I 51)/10 :=
    sixth_exit (R 51) (hw6 (51 : Fin 228)) (tableFrame 51).highIn

  have edge48 := h 48 (by decide)
  change Accept (rightFrame (tableFrame 48) 0 2 4)
    ([2,2]++R 48) ([4,4]++R 49) at edge48
  rw [row48] at edge48
  have f48upper : F 48≤18 := edge48.1 (F 48) (by simp)
  have pbounded : bounded P := by
    intro q hq
    apply edge48.1 q
    change q∈P++D 48::F 48::X 48::T 48
    exact List.mem_append.mpr (Or.inl hq)
  have lupper : L≤1 := exit_bound P 0 (by decide) pbounded
  have fifth49eq := actual_high_value (tableFrame 48) P
    (X 48::T 48) ([4,4]++R 49) (D 48) (F 48) 0 2 4 6
    rfl rfl (Nat.lt_trans (by decide : 6<7) long49) edge48
  rw [reverse_exit] at fifth49eq
  change (F 48+(D 48+L)/10)%10+
    (D 48+(F 48+(X 48+I 48)/10)/10)%10=coeff (R 49) 4 at fifth49eq
  rw [←carry48,f49] at fifth49eq
  have sixth49eq := actual_high_value (tableFrame 48)
    [2,2,A 48,B 48,C 48,D 48] (T 48) ([4,4]++R 49)
    (F 48) (X 48) 0 2 4 7 rfl rfl long49 edge48
  have lowPrefix :
      exitCarry [2,2,A 48,B 48,C 48,D 48] 0=(D 48+L)/10 := by
    change exitCarry (P++[D 48]) 0=(D 48+L)/10
    rw [exit_append]
    rfl
  change highPairValue (F 48) (X 48)
    (exitCarry [2,2,A 48,B 48,C 48,D 48] 0) (I 48)=X 49 at sixth49eq
  rw [lowPrefix] at sixth49eq
  change (X 48+(F 48+(D 48+L)/10)/10)%10+
    (F 48+(X 48+I 48)/10)%10=X 49 at sixth49eq
  rw [←carry48] at sixth49eq
  have lower49 : 8≤X 49 :=
    predecessor_sixth_lower (D 48) (F 48) (G 48) L (X 48) (X 49)
      d48cases f48upper g48upper lupper fifth49eq sixth49eq

  have edge49 := h 49 (by decide)
  change Accept (rightFrame (tableFrame 49) 0 4 8)
    ([4,4]++R 49) ([8,8]++R 50) at edge49
  rw [row49] at edge49
  have sixthPair50 := actual_low_value (tableFrame 49) [4,4,8,14,9,3]
    (T 49) ([8,8]++R 50) 11 (X 49) 0 4 8 6
    rfl rfl long50 edge49
  have sixth50eq := congrArg Prod.snd sixthPair50
  change (X 49+1)%10+(X 49+I 49)%10=X 50 at sixth50eq

  have edge50 := h 50 (by decide)
  change Accept (rightFrame (tableFrame 50) 0 8 16)
    ([8,8]++R 50) ([16,16]++R 51) at edge50
  rw [row50] at edge50
  have sixth51eq := actual_high_value (tableFrame 50) [8,8,17,8,9,8]
    (T 50) ([16,16]++R 51) 2 (X 50) 0 8 16 7
    rfl rfl long51 edge50
  change X 50%10+(2+(X 50+I 50)/10)%10=X 51 at sixth51eq
  exact low49_high50_impossible (X 49) (X 50) (X 51) (I 49) (I 50) (I 51)
    lower49 i49upper i50upper i51upper (carry49.symm.trans zero49)
    sixth50eq sixth51eq (carry51.symm.trans zero51)

/-- The original fourth53=14, fifth53=8 alternative is impossible. -/
theorem right228_phase49_fourth53_fourteen_fifth_eight_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) (d53 : coeff (R 53) 3=14)
    (f53 : coeff (R 53) 4=8) : False := by
  obtain ⟨_d52sixteen,d50eight,_one51⟩ :=
    N76RightPhaseFortyNineFourthFourteenEightPredecessor.right228_phase49_fourth53_fourteen_fifth_eight_forces_fourth50_eight
        R h hw a49 b49 c49 d53 f53
  obtain ⟨f50cases,_f51ten,zero51,_f52one,_x53cases⟩ :=
    N76RightPhaseFortyNineFourthFourteenFifthEightStrip.right228_phase49_fourth53_fourteen_fifth_eight_strip
        R h hw a49 b49 c49 d53 f53
  rcases N76RightPhaseFortyNineFourthEightFifthTwo.right228_phase49_prefix8149_fourth_eight_fifth_two
        R h hw a49 b49 c49 d50eight f50cases with
    ⟨d49,_one49,f49,zero49,f50,_a48cases,_b48cases,_c48cases,d48cases⟩
  rcases N76RightPhaseFortyNineFourthFourteenFifth.right228_phase49_fourth53_fourteen_fifth_eight_or_nine
        R h hw a49 b49 c49 d53 with
    ⟨_,_,_,_,_,_,casesF⟩
  have one53 :
      exitCarry ((R 53).drop 5).reverse (tableFrame 53).highIn=1 := by
    rcases casesF with eight|nine
    · exact eight.2.1
    · exact False.elim ((by decide : (8 : Nat)≠9) (f53.symm.trans nine.1))
  have zeroInletOne : exitCarry ((R 53).drop 5).reverse 0=1 := one53
  have width53 : 6≤(R (53 : Nat)).length :=
    zero_inlet_one_forces_width (R 53) 5 zeroInletOne
  have length53 := actual_row_length R h 53 (by decide)
  have hw6 : ∀ p : Fin 228,6≤(R p).length := by
    intro p
    have lengthp := actual_row_length R h p.val p.isLt
    change 6≤(R p.val).length
    simpa only [lengthp,length53] using width53
  rcases N76RightPhaseFortyNinePrefix8149One51One53.right228_phase49_prefix8149_actual_carry_strip R h hw a49 b49 c49 with
    ⟨_,⟨a50,b50,c50⟩,_,_,_,_,_,_⟩
  exact actual48_to51_impossible R h hw6 d48cases a49 b49 c49 d49 f49 zero49
    a50 b50 c50 d50eight f50 zero51

end N76RightPhaseFortyNineFourthFourteenFifthEightCut
#print axioms N76RightPhaseFortyNineFourthFourteenFifthEightCut.right228_phase49_fourth53_fourteen_fifth_eight_impossible
