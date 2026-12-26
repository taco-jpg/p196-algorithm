import P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenEightPredecessor
import P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenSixthNineCut

/-!
Source only, uncompiled and unselected. The original phase49[8,14,9]
branch with fourth53=14 and fifth53=8 has only the fifth-strip values
(fifth51,drop5-exit51,fifth52)=(10,0,1). The alternative (14,1,10)
contradicts the actual sixth-column equations and the prior sixth53=9
exclusion. Original widths remain independent; width six is derived.
This reduction was independently identified in cap_construct's prior
offline notes and by root before its first Lean source was authored.
Twelve exact routine supports and consumed prior results receive zero
repeated mathematical credit. No full-cap or original196 claim is made.
-/
namespace N76RightPhaseFortyNineFourthFourteenFifthEightStrip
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

private def fifth51 (f g : Nat) : Nat :=
  f%10+(8+(f+g)/10)%10

private def fifth52 (f g h : Nat) : Nat :=
  (fifth51 f g+1)%10+(fifth51 f g+h)%10

private theorem fifth_certificate :
    ∀ (f : Fin 19) (g h k : Fin 2),
      (fifth51 f g+h)/10=1 →
      (fifth52 f g h+1)%10+(16+(fifth52 f g h+k)/10)%10=8 →
      (((f.val=2 ∨ f.val=11) ∧ fifth51 f g=10 ∧ h.val=0 ∧ fifth52 f g h=1) ∨
       ((f.val=6 ∨ f.val=15) ∧ fifth51 f g=14 ∧ h.val=1 ∧ fifth52 f g h=10)) := by
  decide +kernel

private theorem fifth_strip_options
    (f50 f51 f52 g50 g51 g52 : Nat)
    (f50upper : f50≤18) (g50upper : g50≤1)
    (g51upper : g51≤1) (g52upper : g52≤1)
    (one51 : (f51+g51)/10=1)
    (row51 : f50%10+(8+(f50+g50)/10)%10=f51)
    (row52 : (f51+1)%10+(f51+g51)%10=f52)
    (row53 : (f52+1)%10+(16+(f52+g52)/10)%10=8) :
    (((f50=2 ∨ f50=11) ∧ f51=10 ∧ g51=0 ∧ f52=1) ∨
     ((f50=6 ∨ f50=15) ∧ f51=14 ∧ g51=1 ∧ f52=10)) := by
  have h51 : fifth51 f50 g50=f51 := row51
  have h52 : fifth52 f50 g50 g51=f52 := by
    simpa only [fifth52,h51] using row52
  have cert := fifth_certificate
    ⟨f50,Nat.lt_succ_of_le f50upper⟩ ⟨g50,Nat.lt_succ_of_le g50upper⟩
    ⟨g51,Nat.lt_succ_of_le g51upper⟩ ⟨g52,Nat.lt_succ_of_le g52upper⟩
  have picked := cert
    (by simpa only [h51] using one51)
    (by simpa only [h52] using row53)
  simpa only [h51,h52] using picked

private theorem high50_sixth_upper
    (f x y g : Nat) (hf : f=6 ∨ f=15) (hg : g≤1)
    (row : (x+f/10)%10+(f+g)%10=y) : y≤16 := by
  have gcases : g=0 ∨ g=1 := by omega
  rcases hf with rfl|rfl
  · rcases gcases with rfl|rfl
    · have rem := Nat.mod_lt x (by decide : 0<10)
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at row
      omega
    · have rem := Nat.mod_lt x (by decide : 0<10)
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at row
      omega
  · rcases gcases with rfl|rfl
    · have rem := Nat.mod_lt (x+1) (by decide : 0<10)
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at row
      omega
    · have rem := Nat.mod_lt (x+1) (by decide : 0<10)
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at row
      omega

private theorem ten_carry_remainder (g : Nat) (hg : g≤1) :
    (10+g)%10=g := by
  omega

private theorem sixth_second_branch_impossible
    (u v w i j k : Nat)
    (uupper : u≤16) (iupper : i≤1) (jupper : j≤1) (kupper : k≤1)
    (one51 : (u+i)/10=1)
    (row52 : (u+1)%10+(u+i)%10=v)
    (row53 : (v+1)%10+(v+j)/10=w)
    (one53 : (w+k)/10=1) (wne : w≠9) : False := by
  have rem1 := Nat.mod_lt (u+1) (by decide : 0<10)
  have rem2 := Nat.mod_lt (u+i) (by decide : 0<10)
  have vupper : v≤18 := by omega
  have q52 : (v+j)/10≤1 := by omega
  have rem3 := Nat.mod_lt (v+1) (by decide : 0<10)
  have wupper : w≤10 := by omega
  have wten : w=10 := by omega
  have qone : (v+j)/10=1 := by omega
  have veighteen : v=18 := by omega
  have ulower : 9≤u := by omega
  by_cases unine : u=9
  · have ione : i=1 := by omega
    rw [unine,ione] at row52
    simp only [Nat.reduceAdd,Nat.reduceMod] at row52
    omega
  · have uten : 10≤u := by omega
    have udiv : (u+1)/10=1 := by omega
    omega

private theorem sixth_first_branch_options
    (v w j k : Nat) (vupper : v≤18) (jupper : j≤1) (kupper : k≤1)
    (row : v%10+(1+(v+j)/10)%10=w)
    (one : (w+k)/10=1) (wne : w≠9) : w=10 ∨ w=11 := by
  have q : (v+j)/10≤1 := by omega
  have inner : (1+(v+j)/10)%10=1+(v+j)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [inner] at row
  have rem := Nat.mod_lt v (by decide : 0<10)
  omega

private theorem prefixed_six_length
    (V : List Nat) (a b : Nat) (hv : 6≤V.length) :
    7<([a,b]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem actual_eight_strip
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw6 : ∀ p : Fin 228,6≤(R p).length)
    (a50 : coeff (R 50) 0=17) (b50 : coeff (R 50) 1=8)
    (c50 : coeff (R 50) 2=9) (d50 : coeff (R 50) 3=8)
    (a51 : coeff (R 51) 0=16) (b51 : coeff (R 51) 1=16)
    (c51 : coeff (R 51) 2=17) (d51 : coeff (R 51) 3=17)
    (a52 : coeff (R 52) 0=14) (b52 : coeff (R 52) 1=14)
    (c52 : coeff (R 52) 2=16) (d52 : coeff (R 52) 3=16)
    (one51 : exitCarry ((R 51).drop 4).reverse (tableFrame 51).highIn=1)
    (f53 : coeff (R 53) 4=8)
    (one53 : exitCarry ((R 53).drop 5).reverse (tableFrame 53).highIn=1)
    (x53ne : coeff (R 53) 5≠9) :
    (coeff (R 50) 4=2 ∨ coeff (R 50) 4=11) ∧
    coeff (R 51) 4=10 ∧
    exitCarry ((R 51).drop 5).reverse (tableFrame 51).highIn=0 ∧
    coeff (R 52) 4=1 ∧
    (coeff (R 53) 5=10 ∨ coeff (R 53) 5=11) := by
  let F := fun t : Nat => coeff (R t) 4
  let X := fun t : Nat => coeff (R t) 5
  let S := fun t : Nat => (R t).drop 5
  let T := fun t : Nat => (R t).drop 6
  let G := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  let I := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  change F 53=8 at f53
  change G 53=1 at one53
  change X 53≠9 at x53ne
  change (F 50=2 ∨ F 50=11) ∧ F 51=10 ∧ G 51=0 ∧ F 52=1 ∧
    (X 53=10 ∨ X 53=11)
  have hw5 : ∀ p : Fin 228,5≤(R p).length := by
    intro p
    exact Nat.le_trans (by decide : 5≤6) (hw6 p)
  have g50upper : G 50≤1 := actual_suffix_bound R h (50 : Fin 228) 5
  have g51upper : G 51≤1 := actual_suffix_bound R h (51 : Fin 228) 5
  have g52upper : G 52≤1 := actual_suffix_bound R h (52 : Fin 228) 5
  have row50 := split_five (R 50) (hw5 (50 : Fin 228))
  rw [a50,b50,c50,d50] at row50
  change R 50=17::8::9::8::F 50::S 50 at row50
  have row51 := split_five (R 51) (hw5 (51 : Fin 228))
  rw [a51,b51,c51,d51] at row51
  change R 51=16::16::17::17::F 51::S 51 at row51
  have row52 := split_five (R 52) (hw5 (52 : Fin 228))
  rw [a52,b52,c52,d52] at row52
  change R 52=14::14::16::16::F 52::S 52 at row52
  have f50upper : F 50≤18 :=
    (h 50 (by decide)).1 (F 50) (by rw [row50]; simp)
  have fifthCarry51 :
      exitCarry ((R 51).drop 4).reverse (tableFrame 51).highIn=
        (F 51+G 51)/10 :=
    fifth_exit (R 51) (hw5 (51 : Fin 228)) (tableFrame 51).highIn
  have one51eq : (F 51+G 51)/10=1 := fifthCarry51.symm.trans one51
  have long51 : 7<([16,16]++R (51 : Nat)).length :=
    prefixed_six_length (R 51) 16 16 (hw6 (51 : Fin 228))
  have long52 : 7<([14,14]++R (52 : Nat)).length :=
    prefixed_six_length (R 52) 14 14 (hw6 (52 : Fin 228))
  have long53 : 7<([10,10]++R (53 : Nat)).length :=
    prefixed_six_length (R 53) 10 10 (hw6 (53 : Fin 228))

  have edge50 := h 50 (by decide)
  change Accept (rightFrame (tableFrame 50) 0 8 16)
    ([8,8]++R 50) ([16,16]++R 51) at edge50
  rw [row50] at edge50
  have fifth51eq := actual_high_value (tableFrame 50) [8,8,17,8,9]
    (S 50) ([16,16]++R 51) 8 (F 50) 0 8 16 6
    rfl rfl (Nat.lt_trans (by decide : 6<7) long51) edge50
  change F 50%10+(8+(F 50+G 50)/10)%10=F 51 at fifth51eq

  have edge51 := h 51 (by decide)
  change Accept (rightFrame (tableFrame 51) 1 7 14)
    ([16,16]++R 51) ([14,14]++R 52) at edge51
  rw [row51] at edge51
  have fifthPair52 := actual_low_value (tableFrame 51) [16,16,16,16,17]
    (S 51) ([14,14]++R 52) 17 (F 51) 1 7 14 5
    rfl rfl (Nat.lt_trans (by decide : 6<7) long52) edge51
  have fifth52eq := congrArg Prod.snd fifthPair52
  change (F 51+1)%10+(F 51+G 51)%10=F 52 at fifth52eq

  have edge52 := h 52 (by decide)
  change Accept (rightFrame (tableFrame 52) 1 5 10)
    ([14,14]++R 52) ([10,10]++R 53) at edge52
  rw [row52] at edge52
  have fifth53eq := actual_high_value (tableFrame 52) [14,14,14,14,16]
    (S 52) ([10,10]++R 53) 16 (F 52) 1 5 10 6
    rfl rfl (Nat.lt_trans (by decide : 6<7) long53) edge52
  change (F 52+1)%10+(16+(F 52+G 52)/10)%10=F 53 at fifth53eq
  rw [f53] at fifth53eq
  have casesF := fifth_strip_options (F 50) (F 51) (F 52) (G 50) (G 51) (G 52)
    f50upper g50upper g51upper g52upper one51eq fifth51eq fifth52eq fifth53eq
  clear edge50 edge51 edge52 fifth51eq fifthPair52 fifth52eq fifth53eq
    row50 row51 row52 fifthCarry51 one51eq

  have row50six := split_six (R 50) (hw6 (50 : Fin 228))
  rw [a50,b50,c50,d50] at row50six
  change R 50=17::8::9::8::F 50::X 50::T 50 at row50six
  have row51six := split_six (R 51) (hw6 (51 : Fin 228))
  rw [a51,b51,c51,d51] at row51six
  change R 51=16::16::17::17::F 51::X 51::T 51 at row51six
  have row52six := split_six (R 52) (hw6 (52 : Fin 228))
  rw [a52,b52,c52,d52] at row52six
  change R 52=14::14::16::16::F 52::X 52::T 52 at row52six
  have x52upper : X 52≤18 :=
    (h 52 (by decide)).1 (X 52) (by rw [row52six]; simp)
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
  have sixth51eq := actual_high_value (tableFrame 50) [8,8,17,8,9,8]
    (T 50) ([16,16]++R 51) (F 50) (X 50) 0 8 16 7
    rfl rfl long51 edge50six
  change (X 50+F 50/10)%10+(F 50+(X 50+I 50)/10)%10=X 51 at sixth51eq
  rw [←carry50] at sixth51eq

  have edge51six := h 51 (by decide)
  change Accept (rightFrame (tableFrame 51) 1 7 14)
    ([16,16]++R 51) ([14,14]++R 52) at edge51six
  rw [row51six] at edge51six
  have sixthPair52 := actual_low_value (tableFrame 51) [16,16,16,16,17,17]
    (T 51) ([14,14]++R 52) (F 51) (X 51) 1 7 14 6
    rfl rfl long52 edge51six
  have sixth52eq := congrArg Prod.snd sixthPair52
  change (X 51+(F 51+1)/10)%10+(X 51+I 51)%10=X 52 at sixth52eq

  have edge52six := h 52 (by decide)
  change Accept (rightFrame (tableFrame 52) 1 5 10)
    ([14,14]++R 52) ([10,10]++R 53) at edge52six
  rw [row52six] at edge52six
  have sixth53eq := actual_high_value (tableFrame 52) [14,14,14,14,16,16]
    (T 52) ([10,10]++R 53) (F 52) (X 52) 1 5 10 7
    rfl rfl long53 edge52six
  change (X 52+(F 52+1)/10)%10+(F 52+(X 52+I 52)/10)%10=X 53 at sixth53eq
  clear edge50six edge51six edge52six sixthPair52 row50six row51six row52six

  rcases casesF with first|second
  · rcases first with ⟨f50cases,f51ten,g51zero,f52one⟩
    have last : X 52%10+(1+(X 52+I 52)/10)%10=X 53 := by
      simpa only [f52one,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using sixth53eq
    have x53cases := sixth_first_branch_options (X 52) (X 53) (I 52) (I 53)
      x52upper i52upper i53upper last (carry53.symm.trans one53) x53ne
    exact ⟨f50cases,f51ten,g51zero,f52one,x53cases⟩
  · rcases second with ⟨f50cases,f51fourteen,g51one,f52ten⟩
    have x51upper : X 51≤16 :=
      high50_sixth_upper (F 50) (X 50) (X 51) (G 50) f50cases g50upper sixth51eq
    have middle : (X 51+1)%10+(X 51+I 51)%10=X 52 := by
      simpa only [f51fourteen,Nat.reduceAdd,Nat.reduceDiv] using sixth52eq
    have last : (X 52+1)%10+(10+(X 52+I 52)/10)%10=X 53 := by
      simpa only [f52ten,Nat.reduceAdd,Nat.reduceDiv] using sixth53eq
    rw [←carry52,ten_carry_remainder (G 52) g52upper,carry52] at last
    exact False.elim (sixth_second_branch_impossible (X 51) (X 52) (X 53)
      (I 51) (I 52) (I 53) x51upper i51upper i52upper i53upper
      (carry51.symm.trans g51one) middle last (carry53.symm.trans one53) x53ne)

/-- In the original fourth53=14,fifth53=8 branch, the alternative fifth strip
(14,1,10) is impossible for every width. The surviving strip fixes the
actual fifth values at50--52 and restricts the actual sixth value at53. -/
theorem right228_phase49_fourth53_fourteen_fifth_eight_strip
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) (d53 : coeff (R 53) 3=14)
    (f53 : coeff (R 53) 4=8) :
    (coeff (R 50) 4=2 ∨ coeff (R 50) 4=11) ∧
    coeff (R 51) 4=10 ∧
    exitCarry ((R 51).drop 5).reverse (tableFrame 51).highIn=0 ∧
    coeff (R 52) 4=1 ∧
    (coeff (R 53) 5=10 ∨ coeff (R 53) 5=11) := by
  obtain ⟨d52sixteen,d50eight,one51⟩ :=
    N76RightPhaseFortyNineFourthFourteenEightPredecessor.right228_phase49_fourth53_fourteen_fifth_eight_forces_fourth50_eight
        R h hw a49 b49 c49 d53 f53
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
    ⟨_,⟨a50,b50,c50⟩,⟨a51,b51,c51⟩,⟨a52,b52,c52⟩,
      _,_,⟨_,_,d51eq⟩,_⟩
  rw [d50eight] at d51eq
  have d51seventeen : coeff (R 51) 3=17 := by
    simpa only [Nat.reduceAdd] using d51eq
  have x53ne : coeff (R 53) 5≠9 := by
    intro nine
    exact N76RightPhaseFortyNineFourthFourteenSixthNineCut.right228_phase49_fourth53_fourteen_fifth_eight_sixth_nine_impossible
        R h hw a49 b49 c49 d53 f53 nine
  exact actual_eight_strip R h hw6
    a50 b50 c50 d50eight a51 b51 c51 d51seventeen
    a52 b52 c52 d52sixteen one51 f53 one53 x53ne

end N76RightPhaseFortyNineFourthFourteenFifthEightStrip

#print axioms N76RightPhaseFortyNineFourthFourteenFifthEightStrip.right228_phase49_fourth53_fourteen_fifth_eight_strip
