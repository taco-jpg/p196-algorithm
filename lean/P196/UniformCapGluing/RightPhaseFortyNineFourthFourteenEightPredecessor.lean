import P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenFifth

/-!
Source-only restriction of the actual phase49[8,14,9] branch with
fourth53=14 and fifth53=8. The actual fifth and sixth columns at
phases50--52 exclude fourth52=7, leaving fourth50=8 and fourth52=16.
All suffix exits retain the original frame inlets. Width six is derived
from the actual phase53 exit; empty shorter rows are not assumed away.
Copied supports and previously proved strips receive zero repeated
mathematical credit. No full-cap exclusion or native acceptance is claimed.
-/
namespace N76RightPhaseFortyNineFourthFourteenEightPredecessor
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

private theorem fifth_strip
    (f50 f51 f52 g50 g51 g52 : Nat)
    (g51upper : g51≤1) (g52upper : g52≤1)
    (zero51 : (f51+g51)/10=0)
    (row51 : f50%10+(4+(f50+g50)/10)=f51)
    (row52 : (f51+1)%10+(f51+g51)%10=f52)
    (row53 : f52%10+(7+(f52+g52)/10)=8) :
    f50=0 ∧ f51=4 ∧ g51=1 ∧ f52=10 := by
  have f51upper : f51≤9 := by omega
  have f51lower : 4≤f51 := by omega
  have rem1 := Nat.mod_lt (f51+1) (by decide : 0<10)
  have rem2 := Nat.mod_lt (f51+g51) (by decide : 0<10)
  have f52upper : f52≤18 := by omega
  have q52cases : (f52+g52)/10=0 ∨ (f52+g52)/10=1 := by omega
  have f52cases : f52=1 ∨ f52=10 := by
    rcases q52cases with zero|one
    · rw [zero] at row53
      simp only [Nat.add_zero] at row53
      omega
    · rw [one] at row53
      simp only [Nat.reduceAdd] at row53
      omega
  have f51small : f51<9 := by
    by_cases nine : f51=9
    · have g51zero : g51=0 := by omega
      rw [nine,g51zero] at row52
      simp only [Nat.reduceAdd,Nat.reduceMod] at row52
      omega
    · omega
  have firstmod : (f51+1)%10=f51+1 := Nat.mod_eq_of_lt (by omega)
  have secondmod : (f51+g51)%10=f51+g51 := Nat.mod_eq_of_lt (by omega)
  rw [firstmod,secondmod] at row52
  have f52ten : f52=10 := by omega
  have f51four : f51=4 := by omega
  have g51one : g51=1 := by omega
  have quotient50zero : (f50+g50)/10=0 := by omega
  have f50small : f50<10 := by omega
  rw [Nat.mod_eq_of_lt f50small,quotient50zero] at row51
  exact ⟨by omega,f51four,g51one,f52ten⟩

private theorem sixth_strip_impossible
    (u v w i j k : Nat)
    (uupper : u≤10) (iupper : i≤1) (jupper : j≤1) (kupper : k≤1)
    (one51 : (u+i)/10=1)
    (row52 : u%10+(u+i)%10=v)
    (row53 : (v+1)%10+(v+j)/10=w)
    (one53 : (w+k)/10=1) : False := by
  have ucases : u=9 ∨ u=10 := by omega
  rcases ucases with nine|ten
  · have ione : i=1 := by omega
    have vnine : v=9 := by
      simpa only [nine,ione,Nat.reduceAdd,Nat.reduceMod] using row52.symm
    rw [vnine] at row53
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at row53
    omega
  · have icases : i=0 ∨ i=1 := by omega
    rcases icases with zero|one
    · have vzero : v=0 := by
        simpa only [ten,zero,Nat.reduceAdd,Nat.reduceMod] using row52.symm
      rw [vzero] at row53
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at row53
      omega
    · have vone : v=1 := by
        simpa only [ten,one,Nat.reduceAdd,Nat.reduceMod] using row52.symm
      rw [vone] at row53
      simp only [Nat.reduceAdd,Nat.reduceMod] at row53
      omega

private theorem actual_seven_eight_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw6 : ∀ p : Fin 228,6≤(R p).length)
    (a50 : coeff (R 50) 0=17) (b50 : coeff (R 50) 1=8)
    (c50 : coeff (R 50) 2=9) (d50 : coeff (R 50) 3=4)
    (a51 : coeff (R 51) 0=16) (b51 : coeff (R 51) 1=16)
    (c51 : coeff (R 51) 2=17) (d51 : coeff (R 51) 3=13)
    (a52 : coeff (R 52) 0=14) (b52 : coeff (R 52) 1=14)
    (c52 : coeff (R 52) 2=16) (d52 : coeff (R 52) 3=7)
    (zero51 : exitCarry ((R 51).drop 4).reverse (tableFrame 51).highIn=0)
    (f53 : coeff (R 53) 4=8)
    (one53 : exitCarry ((R 53).drop 5).reverse (tableFrame 53).highIn=1) :
    False := by
  let F := fun t : Nat => coeff (R t) 4
  let X := fun t : Nat => coeff (R t) 5
  let S := fun t : Nat => (R t).drop 5
  let T := fun t : Nat => (R t).drop 6
  let G := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  let I := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  change F 53=8 at f53
  change G 53=1 at one53
  have hw5 : ∀ p : Fin 228,5≤(R p).length := by
    intro p
    have width : 6≤(R p).length := hw6 p
    omega
  have g50upper : G 50≤1 := actual_suffix_bound R h (50 : Fin 228) 5
  have g51upper : G 51≤1 := actual_suffix_bound R h (51 : Fin 228) 5
  have g52upper : G 52≤1 := actual_suffix_bound R h (52 : Fin 228) 5

  have row50 := split_five (R 50) (hw5 (50 : Fin 228))
  rw [a50,b50,c50,d50] at row50
  change R 50=17::8::9::4::F 50::S 50 at row50
  have row51 := split_five (R 51) (hw5 (51 : Fin 228))
  rw [a51,b51,c51,d51] at row51
  change R 51=16::16::17::13::F 51::S 51 at row51
  have row52 := split_five (R 52) (hw5 (52 : Fin 228))
  rw [a52,b52,c52,d52] at row52
  change R 52=14::14::16::7::F 52::S 52 at row52
  have f50upper : F 50≤18 :=
    (h 50 (by decide)).1 (F 50) (by rw [row50]; simp)
  have f52upper : F 52≤18 :=
    (h 52 (by decide)).1 (F 52) (by rw [row52]; simp)
  have fifthCarry51 :
      exitCarry ((R 51).drop 4).reverse (tableFrame 51).highIn=
        (F 51+G 51)/10 :=
    fifth_exit (R 51) (hw5 (51 : Fin 228)) (tableFrame 51).highIn
  have zero51eq : (F 51+G 51)/10=0 := fifthCarry51.symm.trans zero51

  have long51 : 7<([16,16]++R (51 : Nat)).length := by
    have width : 6≤(R (51 : Nat)).length := hw6 (51 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have long52 : 7<([14,14]++R (52 : Nat)).length := by
    have width : 6≤(R (52 : Nat)).length := hw6 (52 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have long53 : 7<([10,10]++R (53 : Nat)).length := by
    have width : 6≤(R (53 : Nat)).length := hw6 (53 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

  have edge50 := h 50 (by decide)
  change Accept (rightFrame (tableFrame 50) 0 8 16)
    ([8,8]++R 50) ([16,16]++R 51) at edge50
  rw [row50] at edge50
  have fifth51 := actual_high_value (tableFrame 50) [8,8,17,8,9]
    (S 50) ([16,16]++R 51) 4 (F 50) 0 8 16 6
    rfl rfl (by omega) edge50
  change F 50%10+(4+(F 50+G 50)/10)%10=F 51 at fifth51
  have quotient50upper : (F 50+G 50)/10≤1 := by omega
  have mod50 : (4+(F 50+G 50)/10)%10=4+(F 50+G 50)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [mod50] at fifth51

  have edge51 := h 51 (by decide)
  change Accept (rightFrame (tableFrame 51) 1 7 14)
    ([16,16]++R 51) ([14,14]++R 52) at edge51
  rw [row51] at edge51
  have fifthPair52 := actual_low_value (tableFrame 51) [16,16,16,16,17]
    (S 51) ([14,14]++R 52) 13 (F 51) 1 7 14 5
    rfl rfl (by omega) edge51
  have fifth52 := congrArg Prod.snd fifthPair52
  change (F 51+1)%10+(F 51+G 51)%10=F 52 at fifth52

  have edge52 := h 52 (by decide)
  change Accept (rightFrame (tableFrame 52) 1 5 10)
    ([14,14]++R 52) ([10,10]++R 53) at edge52
  rw [row52] at edge52
  have fifth53 := actual_high_value (tableFrame 52) [14,14,14,14,16]
    (S 52) ([10,10]++R 53) 7 (F 52) 1 5 10 6
    rfl rfl (by omega) edge52
  change F 52%10+(7+(F 52+G 52)/10)%10=F 53 at fifth53
  have quotient52upper : (F 52+G 52)/10≤1 := by omega
  have mod52 : (7+(F 52+G 52)/10)%10=7+(F 52+G 52)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [mod52,f53] at fifth53
  obtain ⟨f50zero,f51four,g51one,f52ten⟩ :=
    fifth_strip (F 50) (F 51) (F 52) (G 50) (G 51) (G 52)
      g51upper g52upper zero51eq fifth51 fifth52 fifth53
  clear edge50 edge51 edge52 fifth51 fifthPair52 fifth52 fifth53
    row50 row51 row52 fifthCarry51 zero51eq

  have row50six := split_six (R 50) (hw6 (50 : Fin 228))
  rw [a50,b50,c50,d50] at row50six
  change R 50=17::8::9::4::F 50::X 50::T 50 at row50six
  rw [f50zero] at row50six
  have row51six := split_six (R 51) (hw6 (51 : Fin 228))
  rw [a51,b51,c51,d51] at row51six
  change R 51=16::16::17::13::F 51::X 51::T 51 at row51six
  rw [f51four] at row51six
  have row52six := split_six (R 52) (hw6 (52 : Fin 228))
  rw [a52,b52,c52,d52] at row52six
  change R 52=14::14::16::7::F 52::X 52::T 52 at row52six
  rw [f52ten] at row52six
  have carry50 : G 50=(X 50+I 50)/10 :=
    sixth_exit (R 50) (hw6 (50 : Fin 228)) (tableFrame 50).highIn
  have carry51 : G 51=(X 51+I 51)/10 :=
    sixth_exit (R 51) (hw6 (51 : Fin 228)) (tableFrame 51).highIn
  have carry52 : G 52=(X 52+I 52)/10 :=
    sixth_exit (R 52) (hw6 (52 : Fin 228)) (tableFrame 52).highIn
  have carry53 : G 53=(X 53+I 53)/10 :=
    sixth_exit (R 53) (hw6 (53 : Fin 228)) (tableFrame 53).highIn
  have i51upper : I 51≤1 := actual_suffix_bound R h (51 : Fin 228) 6
  have i52upper : I 52≤1 := actual_suffix_bound R h (52 : Fin 228) 6
  have i53upper : I 53≤1 := actual_suffix_bound R h (53 : Fin 228) 6

  have edge50six := h 50 (by decide)
  change Accept (rightFrame (tableFrame 50) 0 8 16)
    ([8,8]++R 50) ([16,16]++R 51) at edge50six
  rw [row50six] at edge50six
  have sixth51 := actual_high_value (tableFrame 50) [8,8,17,8,9,4]
    (T 50) ([16,16]++R 51) 0 (X 50) 0 8 16 7
    rfl rfl long51 edge50six
  change X 50%10+(0+(X 50+I 50)/10)%10=X 51 at sixth51
  simp only [Nat.zero_add] at sixth51
  rw [←carry50,Nat.mod_eq_of_lt (by omega : G 50<10)] at sixth51
  have x51upper : X 51≤10 := by
    have rem := Nat.mod_lt (X 50) (by decide : 0<10)
    omega

  have edge51six := h 51 (by decide)
  change Accept (rightFrame (tableFrame 51) 1 7 14)
    ([16,16]++R 51) ([14,14]++R 52) at edge51six
  rw [row51six] at edge51six
  have sixthPair52 := actual_low_value (tableFrame 51) [16,16,16,16,17,13]
    (T 51) ([14,14]++R 52) 4 (X 51) 1 7 14 6
    rfl rfl long52 edge51six
  have sixth52 := congrArg Prod.snd sixthPair52
  change X 51%10+(X 51+I 51)%10=X 52 at sixth52

  have edge52six := h 52 (by decide)
  change Accept (rightFrame (tableFrame 52) 1 5 10)
    ([14,14]++R 52) ([10,10]++R 53) at edge52six
  rw [row52six] at edge52six
  have sixth53 := actual_high_value (tableFrame 52) [14,14,14,14,16,7]
    (T 52) ([10,10]++R 53) 10 (X 52) 1 5 10 7
    rfl rfl long53 edge52six
  change (X 52+1)%10+(10+(X 52+I 52)/10)%10=X 53 at sixth53
  rw [←carry52] at sixth53
  have modCarry52 : (10+G 52)%10=G 52 := by omega
  rw [modCarry52,carry52] at sixth53
  exact sixth_strip_impossible (X 51) (X 52) (X 53) (I 51) (I 52) (I 53)
    x51upper i51upper i52upper i53upper
    (carry51.symm.trans g51one) sixth52 sixth53 (carry53.symm.trans one53)

/-- The actual fifth53 value8 removes fourth52=7 and fixes its earlier actual predecessor. -/
theorem right228_phase49_fourth53_fourteen_fifth_eight_forces_fourth50_eight
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) (d53 : coeff (R 53) 3=14)
    (f53 : coeff (R 53) 4=8) :
    coeff (R 52) 3=16 ∧ coeff (R 50) 3=8 ∧
      exitCarry ((R 51).drop 4).reverse (tableFrame 51).highIn=1 := by
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame t).highIn
  change F 53=8 at f53
  change D 52=16 ∧ D 50=8 ∧ E 51=1
  rcases N76RightPhaseFortyNineFourthFourteenFifth.right228_phase49_fourth53_fourteen_fifth_eight_or_nine
      R h hw a49 b49 c49 d53 with
    ⟨_,_,_,_,_,d52cases,casesF⟩
  change D 52=7 ∨ D 52=16 at d52cases
  have one53 : G 53=1 := by
    rcases casesF with eight|nine
    · exact eight.2.1
    · have bad : F 53=9 := nine.1
      omega
  have zeroInletOne : exitCarry ((R 53).drop 5).reverse 0=1 := one53
  have width53 : 6≤(R (53 : Nat)).length :=
    zero_inlet_one_forces_width (R 53) 5 zeroInletOne
  have length53 := actual_row_length R h 53 (by decide)
  have hw6 : ∀ p : Fin 228,6≤(R p).length := by
    intro p
    have lengthp := actual_row_length R h p.val p.isLt
    change 6≤(R p.val).length
    omega
  rcases N76RightPhaseFortyNinePrefix8149One51One53.right228_phase49_prefix8149_actual_carry_strip R h hw a49 b49 c49 with
    ⟨_,⟨a50,b50,c50⟩,⟨a51,b51,c51⟩,⟨a52,b52,c52⟩,
      _,_,⟨_,_,d51eq⟩,_⟩
  change D 51=D 50+9 at d51eq
  rcases N76RightPhaseFortyNinePrefix8149FourthOptions.right228_phase49_prefix8149_fourth_options R h hw a49 b49 c49 with
    ⟨_,_,_,_,_,⟨d52eq,_⟩,_,_⟩
  change D 52+1=2*D 50+E 51 at d52eq
  have e51upper : E 51≤1 := actual_suffix_bound R h (51 : Fin 228) 4
  have d52sixteen : D 52=16 := by
    rcases d52cases with seven|sixteen
    · have d50four : D 50=4 := by omega
      have zero51 : E 51=0 := by omega
      have d51thirteen : D 51=13 := by omega
      exact False.elim (actual_seven_eight_impossible R h hw6
        a50 b50 c50 d50four a51 b51 c51 d51thirteen
        a52 b52 c52 seven zero51 f53 one53)
    · exact sixteen
  have d50eight : D 50=8 := by omega
  have e51one : E 51=1 := by omega
  exact ⟨d52sixteen,d50eight,e51one⟩

end N76RightPhaseFortyNineFourthFourteenEightPredecessor

#print axioms N76RightPhaseFortyNineFourthFourteenEightPredecessor.right228_phase49_fourth53_fourteen_fifth_eight_forces_fourth50_eight
