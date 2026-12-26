import P196.UniformCapGluing.RightPhaseFortyNinePair814Carry
import P196.UniformCapGluing.RightHighPairProjection

/-!
Uncompiled actual high48/low49 adapter for the phase49 fourth-eight branch.
The original phase53 fifth-eight application is supplied separately by its owner.
All carries are exact suffix exits of the displayed original rows.
Nineteen copied private supports receive zero repeated discovery credit.
-/
namespace N76RightPhaseFortyNineFourthEightFifthTwo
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

private theorem fourth_exit (V : List Nat) (hv : 4≤V.length) (hi : Nat) :
    exitCarry (V.drop 3).reverse hi=
      (coeff V 3+exitCarry (V.drop 4).reverse hi)/10 := by
  have tail : V.drop 3=coeff V 3::V.drop 4 := by
    rw [split_four V hv]
    rfl
  rw [tail,reverse_exit]

private theorem fifth_exit (V : List Nat) (hv : 5≤V.length) (hi : Nat) :
    exitCarry (V.drop 4).reverse hi=
      (coeff V 4+exitCarry (V.drop 5).reverse hi)/10 := by
  have tail : V.drop 4=coeff V 4::V.drop 5 := by
    rw [split_five V hv]
    rfl
  rw [tail,reverse_exit]

private theorem five_bounds
    (R : Nat → List Nat) (h : Right228 R 0) (p : Fin 228)
    (hw : 5≤(R p).length) :
    coeff (R p) 0≤18 ∧ coeff (R p) 1≤18 ∧ coeff (R p) 2≤18 ∧
      coeff (R p) 3≤18 ∧ coeff (R p) 4≤18 := by
  have row := split_five (R p) hw
  have hb : bounded (R p) := by
    intro x hx
    exact (h p p.isLt).1 x (by simp [hx])
  rw [row] at hb
  exact ⟨hb _ (by simp),hb _ (by simp),hb _ (by simp),
    hb _ (by simp),hb _ (by simp)⟩

private theorem quotient_bound
    (a k : Nat) (ha : a≤18) (hk : k≤1) : (a+k)/10≤1 := by omega

private theorem padded_five_bound
    (u : Nat) (V : List Nat) (hw : 5≤V.length) :
    6<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem high48_first_cases
    (a k : Nat) (ha : a≤18) (hk : k≤1)
    (he : highPairValue 2 a 0 k=8) : a=6 ∨ a=15 := by
  simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at he
  have q : (a+k)/10≤1 := by omega
  have small : (2+(a+k)/10)%10=2+(a+k)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [small] at he
  omega

private theorem high48_second_cases
    (a b k : Nat) (ha : a=6 ∨ a=15) (hb : b≤18) (hk : k≤1)
    (he : highPairValue a b 0 k=14) : b=8 ∨ b=17 := by
  rcases ha with rfl|rfl <;>
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at he <;>
    omega

private theorem high48_third_cases
    (a b c k : Nat) (ha : a=6 ∨ a=15) (hb : b=8 ∨ b=17)
    (hc : c≤18) (hk : k≤1)
    (he : highPairValue b c (a/10) k=9) : c=1 ∨ c=10 := by
  have qcases : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases qcases with q|q <;>
    simp only [highPairValue,q,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] at he <;>
    omega

private theorem shape_right (f : CapFrame) (hf : Shape f)
    (l d v : Nat) (hl : l≤1) : Shape (rightFrame f l d v) := by
  refine ⟨hl,hf.highIn,hf.lowHead0,hf.lowHead1,?_,hf.highRight,?_,?_⟩
  · simp only [rightFrame,List.length_replicate]
  · simpa only [rightFrame,List.length_replicate] using hf.highSum
  · simpa only [rightFrame,List.length_replicate] using hf.targetSum

private theorem accepted_length (f : CapFrame) (hf : Shape f)
    (Q Z : List Nat) (h : Accept f Q Z) : Q.length=Z.length := by
  have lowLength : (lowOperand f Q).length=Q.length+1 := by
    simp only [lowOperand,List.length_append,digits_length,selected_lo_length f Q hf]
  have highLength : (highOperand f Q).length=Q.length+1 := by
    simp only [highOperand,List.length_append,List.length_reverse,digits_length,
      selected_hi_length f Q hf,selected_end_length f Q hf]
    have hs := hf.highSum
    omega
  have lengths := congrArg List.length h.2.2.1
  rw [frameWindow_operands] at lengths
  simp only [List.length_zipWith,lowLength,highLength,Nat.min_self,
    List.length_append] at lengths
  have hs := hf.targetSum
  omega

private theorem right_width_next
    (R : Nat → List Nat) (h : Right228 R 0) (t : Nat) (ht : t<228) :
    (R ((t+1)%228)).length=(R t).length := by
  have low : sixCarry 0 t≤1 := by
    have bound := six_bound 0 t
    unfold sixCarry
    omega
  have shape := shape_right (tableFrame (t%76))
    (table_shape _ (Nat.mod_lt _ (by decide)))
    (sixCarry 0 t) (sixDigit 0 t) (sixValue 0 ((t+1)%228)) low
  have lengths := accepted_length _ shape _ _ (h t ht)
  simp only [List.length_append,List.length_cons,List.length_nil] at lengths
  omega


private theorem fifth_options_length (V : List Nat)
    (h : coeff V 4=2 ∨ coeff V 4=11) : 5≤V.length := by
  match V with
  | _::_::_::_::_::T =>
    simp only [List.length_cons]
    omega
  | [] =>
    change 0=2 ∨ 0=11 at h
    omega
  | [_] =>
    change 0=2 ∨ 0=11 at h
    omega
  | [_,_] =>
    change 0=2 ∨ 0=11 at h
    omega
  | [_,_,_] =>
    change 0=2 ∨ 0=11 at h
    omega
  | [_,_,_,_] =>
    change 0=2 ∨ 0=11 at h
    omega

private theorem nine_exit_zero (k : Nat)
    (h : (9+k)/10=0) : k=0 := by omega

private theorem low49_fourth_eight
    (d e : Nat) (he : e≤1) (zero : (d+e)/10=0)
    (eq : (d+1)%10+(d+e)%10=8) : d=3 ∧ e=1 := by
  have small : d+e<10 := by omega
  have rem : (d+e)%10=d+e := Nat.mod_eq_of_lt small
  rw [rem] at eq
  constructor <;> omega

private theorem low49_fifth_cases
    (f g v : Nat) (hg : g≤1) (one : (f+g)/10=1)
    (hv : v=2 ∨ v=11) (eq : f%10+(f+g)%10=v) :
    (f=11 ∧ g=0 ∧ v=2) ∨ (f=15 ∧ g=1 ∧ v=11) := by
  rcases hv with rfl|rfl <;> omega

private theorem high48_fourth_three
    (c d l e : Nat) (hc : c=1 ∨ c=10)
    (hd : d≤18) (hl : l≤1) (he : e≤1)
    (eq : highPairValue c d l e=3) : d=2 ∨ d=11 := by
  have qb := quotient_bound d e hd he
  rcases hc with rfl|rfl
  · have left : (1+l)/10=0 := by omega
    have right : (1+(d+e)/10)%10=1+(d+e)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [highPairValue,left,right,Nat.add_zero] at eq
    have qcases : (d+e)/10=0 ∨ (d+e)/10=1 := by omega
    rcases qcases with q|q <;> rw [q] at eq <;> omega
  · have left : (10+l)/10=1 := by omega
    have right : (10+(d+e)/10)%10=(d+e)/10 := by omega
    simp only [highPairValue,left,right] at eq
    have qcases : (d+e)/10=0 ∨ (d+e)/10=1 := by omega
    rcases qcases with q|q <;> rw [q] at eq <;> omega

private theorem high48_fifth_upper
    (d f l g v : Nat) (hd : d=2 ∨ d=11)
    (hf : f≤18) (hl : l≤1) (hg : g≤1)
    (eq : highPairValue d f l g=v) : v≤12 := by
  have qb := quotient_bound f g hf hg
  rcases hd with rfl|rfl
  · have left : (2+l)/10=0 := by omega
    have right : (2+(f+g)/10)%10=2+(f+g)/10 :=
      Nat.mod_eq_of_lt (by omega)
    have small : f%10<10 := Nat.mod_lt f (by decide)
    simp only [highPairValue,left,right,Nat.add_zero] at eq
    omega
  · have left : (11+l)/10=1 := by omega
    have right : (11+(f+g)/10)%10=1+(f+g)/10 := by omega
    have small : (f+1)%10<10 := Nat.mod_lt (f+1) (by decide)
    simp only [highPairValue,left,right] at eq
    omega

/-- Actual high48 and low49 force the fifth coefficient at50 to2.
No width bound above3 or independently chosen carry port is assumed. -/
theorem right228_phase49_prefix8149_fourth_eight_fifth_two
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) (d50eight : coeff (R 50) 3=8)
    (f50cases : coeff (R 50) 4=2 ∨ coeff (R 50) 4=11) :
    let K := fun p j : Nat =>
      exitCarry ((R p).drop j).reverse (tableFrame p).highIn
    coeff (R 49) 3=3 ∧ K 49 4=1 ∧ coeff (R 49) 4=11 ∧
    K 49 5=0 ∧ coeff (R 50) 4=2 ∧
    (coeff (R 48) 0=6 ∨ coeff (R 48) 0=15) ∧
    (coeff (R 48) 1=8 ∨ coeff (R 48) 1=17) ∧
    (coeff (R 48) 2=1 ∨ coeff (R 48) 2=10) ∧
    (coeff (R 48) 3=2 ∨ coeff (R 48) 3=11) := by
  let A := fun p : Nat => coeff (R p) 0
  let B := fun p : Nat => coeff (R p) 1
  let C := fun p : Nat => coeff (R p) 2
  let D := fun p : Nat => coeff (R p) 3
  let F := fun p : Nat => coeff (R p) 4
  let K := fun p j : Nat =>
    exitCarry ((R p).drop j).reverse (tableFrame p).highIn
  have long50 : 5≤(R (50 : Nat)).length :=
    fifth_options_length (R 50) f50cases
  have lengths49 := right_width_next R h 49 (by decide)
  change (R 50).length=(R 49).length at lengths49
  have long49 : 5≤(R (49 : Nat)).length := by
    rw [← lengths49]
    exact long50
  have lengths48 := right_width_next R h 48 (by decide)
  change (R 49).length=(R 48).length at lengths48
  have long48 : 5≤(R (48 : Nat)).length := by
    rw [← lengths48]
    exact long49
  have target49 := padded_five_bound 4 (R 49) long49
  have target50 := padded_five_bound 8 (R 50) long50
  obtain ⟨a48b,b48b,c48b,d48b,f48b⟩ :=
    five_bounds R h (48 : Fin 228) long48
  change A 48≤18 at a48b
  change B 48≤18 at b48b
  change C 48≤18 at c48b
  change D 48≤18 at d48b
  change F 48≤18 at f48b
  have k483b : K 48 3≤1 := actual_suffix_bound R h (48 : Fin 228) 3
  have k484b : K 48 4≤1 := actual_suffix_bound R h (48 : Fin 228) 4
  have k485b : K 48 5≤1 := actual_suffix_bound R h (48 : Fin 228) 5
  have k494b : K 49 4≤1 := actual_suffix_bound R h (49 : Fin 228) 4
  have k495b : K 49 5≤1 := actual_suffix_bound R h (49 : Fin 228) 5

  have zero492 := N76RightPhaseFortyNinePair814Carry.right228_phase49_prefix814_actual_carry_zero R h hw a49 b49
  have row49three := split_three (R 49) (Nat.le_trans (by decide : 3≤5) long49)
  rw [c49] at row49three
  have tail49 : (R 49).drop 2=9::(R 49).drop 3 := by
    rw [row49three]
    rfl
  change exitCarry ((R 49).drop 2).reverse 0=0 at zero492
  rw [tail49,reverse_exit] at zero492
  change (9+K 49 3)/10=0 at zero492
  have zero493 : K 49 3=0 := nine_exit_zero (K 49 3) zero492
  have rel493 : K 49 3=(D 49+K 49 4)/10 :=
    fourth_exit (R 49) (Nat.le_trans (by decide : 4≤5) long49) 0
  have row49four := split_four (R 49) (Nat.le_trans (by decide : 4≤5) long49)
  rw [a49,b49,c49] at row49four
  change R 49=8::14::9::D 49::(R 49).drop 4 at row49four
  have edge49four := h 49 (by decide)
  change Accept (rightFrame (tableFrame 49) 0 4 8)
    ([4,4]++R 49) ([8,8]++R 50) at edge49four
  rw [row49four] at edge49four
  have fourth49 := congrArg Prod.snd (actual_low_value (tableFrame 49)
    [4,4,8,14] ((R 49).drop 4) ([8,8]++R 50)
    9 (D 49) 0 4 8 4 rfl rfl
    (Nat.lt_trans (by decide : 5<6) target50) edge49four)
  change (D 49+1)%10+(D 49+K 49 4)%10=coeff (R 50) 3 at fourth49
  rw [d50eight] at fourth49
  obtain ⟨d49,one494⟩ := low49_fourth_eight (D 49) (K 49 4)
    k494b (rel493.symm.trans zero493) fourth49
  have rel495 : K 49 4=(F 49+K 49 5)/10 := fifth_exit (R 49) long49 0
  have row49five := split_five (R 49) long49
  rw [a49,b49,c49] at row49five
  change R 49=8::14::9::D 49::F 49::(R 49).drop 5 at row49five
  have edge49five := h 49 (by decide)
  change Accept (rightFrame (tableFrame 49) 0 4 8)
    ([4,4]++R 49) ([8,8]++R 50) at edge49five
  rw [row49five] at edge49five
  have fifth49 := congrArg Prod.snd (actual_low_value (tableFrame 49)
    [4,4,8,14,9] ((R 49).drop 5) ([8,8]++R 50)
    (D 49) (F 49) 0 4 8 5 rfl rfl target50 edge49five)
  change (F 49+(D 49+1)/10)%10+(F 49+K 49 5)%10=F 50 at fifth49
  rw [d49] at fifth49
  change F 49%10+(F 49+K 49 5)%10=F 50 at fifth49
  have fifthCases := low49_fifth_cases (F 49) (K 49 5) (F 50)
    k495b (rel495.symm.trans one494) f50cases fifth49
  clear zero492 zero493 rel493 rel495 row49three row49four row49five
    edge49four edge49five fourth49 fifth49

  have row48three := split_three (R 48) (Nat.le_trans (by decide : 3≤5) long48)
  change R 48=A 48::B 48::C 48::(R 48).drop 3 at row48three
  have edge48three := h 48 (by decide)
  change Accept (rightFrame (tableFrame 48) 0 2 4)
    ([2,2]++R 48) ([4,4]++R 49) at edge48three
  rw [row48three] at edge48three
  have out48 := high_three (tableFrame 48) 2 (A 48) (B 48) (C 48)
    0 2 4 ((R 48).drop 3) (R 49) rfl rfl
    (Nat.le_trans (by decide : 3≤5) long49) edge48three
  have first48 := out48.1
  have second48 := out48.2.1
  have third48 := out48.2.2
  change highPairValue 2 (A 48) 0
    ((B 48+(C 48+K 48 3)/10)/10)=coeff (R 49) 0 at first48
  change highPairValue (A 48) (B 48) 0
    ((C 48+K 48 3)/10)=coeff (R 49) 1 at second48
  change highPairValue (B 48) (C 48) (A 48/10)
    (K 48 3)=coeff (R 49) 2 at third48
  rw [a49] at first48
  rw [b49] at second48
  rw [c49] at third48
  have q482b := quotient_bound (C 48) (K 48 3) c48b k483b
  have q481b := quotient_bound (B 48) ((C 48+K 48 3)/10) b48b q482b
  have a48cases := high48_first_cases (A 48)
    ((B 48+(C 48+K 48 3)/10)/10) a48b q481b first48
  have b48cases := high48_second_cases (A 48) (B 48)
    ((C 48+K 48 3)/10) a48cases b48b q482b second48
  have c48cases := high48_third_cases (A 48) (B 48) (C 48)
    (K 48 3) a48cases b48cases c48b k483b third48
  clear out48 edge48three first48 second48 third48 q481b q482b

  have row48four := split_four (R 48) (Nat.le_trans (by decide : 4≤5) long48)
  change R 48=A 48::B 48::C 48::D 48::(R 48).drop 4 at row48four
  have edge48four := h 48 (by decide)
  change Accept (rightFrame (tableFrame 48) 0 2 4)
    ([2,2]++R 48) ([4,4]++R 49) at edge48four
  rw [row48four] at edge48four
  have fourth48 := actual_high_value (tableFrame 48)
    [2,2,A 48,B 48] ((R 48).drop 4) ([4,4]++R 49)
    (C 48) (D 48) 0 2 4 5 rfl rfl
    (Nat.lt_trans (by decide : 5<6) target49) edge48four
  change highPairValue (C 48) (D 48)
    (exitCarry [2,2,A 48,B 48] 0) (K 48 4)=D 49 at fourth48
  rw [d49] at fourth48
  have low48four : exitCarry [2,2,A 48,B 48] 0≤1 := by
    rcases a48cases with ha|ha <;> rcases b48cases with hb|hb <;>
      simp only [ha,hb,exitCarry,Nat.reduceAdd,Nat.reduceDiv] <;> decide
  have d48cases := high48_fourth_three
    (C 48) (D 48) (exitCarry [2,2,A 48,B 48] 0) (K 48 4)
    c48cases d48b low48four k484b fourth48
  have row48five := split_five (R 48) long48
  change R 48=A 48::B 48::C 48::D 48::F 48::(R 48).drop 5 at row48five
  have edge48five := h 48 (by decide)
  change Accept (rightFrame (tableFrame 48) 0 2 4)
    ([2,2]++R 48) ([4,4]++R 49) at edge48five
  rw [row48five] at edge48five
  have fifth48 := actual_high_value (tableFrame 48)
    [2,2,A 48,B 48,C 48] ((R 48).drop 5) ([4,4]++R 49)
    (D 48) (F 48) 0 2 4 6 rfl rfl target49 edge48five
  change highPairValue (D 48) (F 48)
    (exitCarry [2,2,A 48,B 48,C 48] 0) (K 48 5)=F 49 at fifth48
  have low48five : exitCarry [2,2,A 48,B 48,C 48] 0≤1 := by
    rcases a48cases with ha|ha <;> rcases b48cases with hb|hb <;>
      rcases c48cases with hc|hc <;>
      simp only [ha,hb,hc,exitCarry,Nat.reduceAdd,Nat.reduceDiv] <;> decide
  have upper49 := high48_fifth_upper (D 48) (F 48)
    (exitCarry [2,2,A 48,B 48,C 48] 0) (K 48 5) (F 49)
    d48cases f48b low48five k485b fifth48
  have selected : F 49=11 ∧ K 49 5=0 ∧ F 50=2 := by
    rcases fifthCases with good|bad
    · exact good
    · rcases bad with ⟨badF,_badG,_badV⟩
      rw [badF] at upper49
      exact False.elim ((by decide : ¬(15≤12)) upper49)
  exact ⟨d49,one494,selected.1,selected.2.1,selected.2.2,
    a48cases,b48cases,c48cases,d48cases⟩

end N76RightPhaseFortyNineFourthEightFifthTwo

#print axioms N76RightPhaseFortyNineFourthEightFifthTwo.right228_phase49_prefix8149_fourth_eight_fifth_two
