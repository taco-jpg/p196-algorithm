import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original phase55 prefix[4,8,10,3,9], actual G55=G57=0 and G59=1
force a correlated sixth strip: X55=4,H55=1,X56=9,H56=G56=0,X57=8.
The original phase57--60 equations then give F61=3+2*H57+H59 in3..6.
All row widths remain arbitrary; width>=6 is derived from actual G59=1.
Twenty-one private supports and the phase57 proof packaging are exact reuse
from the preceding source-only packet and receive zero repeated credit.
-/
namespace N76RightPhaseFiftyFivePrefix481039SixthCarry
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

private theorem fourth_exit
    (V : List Nat) (hv : 4≤V.length) (hi : Nat) :
    exitCarry (V.drop 3).reverse hi=
      (coeff V 3+exitCarry (V.drop 4).reverse hi)/10 := by
  have row := split_four V hv
  have suffix : V.drop 3=coeff V 3::V.drop 4 := by
    rw [row]
    rfl
  rw [suffix,reverse_exit]

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem fifth_exit (V : List Nat) (hv : 5≤V.length) (hi : Nat) :
    exitCarry (V.drop 4).reverse hi=
      (coeff V 4+exitCarry (V.drop 5).reverse hi)/10 := by
  have tail : V.drop 4=coeff V 4::V.drop 5 := by
    rw [split_five V hv]
    rfl
  rw [tail,reverse_exit]

private theorem padded_five_bound
    (u : Nat) (V : List Nat) (hw : 5≤V.length) :
    6<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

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

private theorem zero_inlet_width_all
    (R : Nat → List Nat) (h : Right228 R 0) (t j : Nat)
    (ht : t<228) (one : exitCarry ((R t).drop j).reverse 0=1) :
    ∀ p : Fin 228,j+1≤(R p).length := by
  have own := zero_inlet_one_forces_width (R t) j one
  intro p
  have localLength := actual_row_length R h p p.isLt
  have sourceLength := actual_row_length R h t ht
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

private theorem padded_six_bound
    (u : Nat) (V : List Nat) (hw : 6≤V.length) :
    7<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem sixth_exit (V : List Nat) (hv : 6≤V.length) (hi : Nat) :
    exitCarry (V.drop 5).reverse hi=
      (coeff V 5+exitCarry (V.drop 6).reverse hi)/10 := by
  have suffix : V.drop 5=coeff V 5::V.drop 6 := by
    rw [split_six V hv]
    rfl
  rw [suffix,reverse_exit]

private theorem sixth57_terminal_cases
    (x57 x58 x59 x60 h57 h58 h59 g58 : Nat)
    (b57 : x57≤18) (b58 : x58≤18) (b59 : x59≤18)
    (bh57 : h57≤1) (bh58 : h58≤1) (bh59 : h59≤1) (bg58 : g58≤1)
    (zero57 : (x57+h57)/10=0)
    (rel58 : g58=(x58+h58)/10)
    (one59 : (x59+h59)/10=1)
    (step57 : x58=(x57+1)%10+(x57+h57)%10)
    (step58 : x59=(x58+1)%10+2+g58)
    (step59 : x60=(x59+1)%10+(x59+h59)%10) :
    (x57=2 ∨ x57=3 ∨ x57=7 ∨ x57=8) ∧
    (x57=2 → h57=1) ∧
    ((6≤x58 ∧ x58≤8) ∨ (15≤x58 ∧ x58≤18)) ∧
    9≤x59 ∧ x59≤12 ∧ x60≤6 := by
  have lower59 : 9≤x59 := by omega
  have selected58 :
      ((6≤x58 ∧ x58≤8) ∨ (15≤x58 ∧ x58≤18)) ∧ x59≤12 := by
    by_cases low58 : x58≤8
    · have zero58 : g58=0 := by omega
      have rem58 : (x58+1)%10=x58+1 := Nat.mod_eq_of_lt (by omega)
      have step := step58
      rw [zero58,rem58] at step
      exact ⟨Or.inl ⟨by omega,low58⟩,by omega⟩
    · by_cases nine58 : x58=9
      · have step := step58
        rw [nine58] at step
        simp only [Nat.reduceAdd,Nat.reduceMod] at step
        omega
      · have one58 : g58=1 := by omega
        have rem58 : (x58+1)%10=x58-9 := by omega
        have step := step58
        rw [one58,rem58] at step
        exact ⟨Or.inr ⟨by omega,b58⟩,by omega⟩
  have options57 : x57=2 ∨ x57=3 ∨ x57=7 ∨ x57=8 := by
    rcases selected58.1 with low58|high58 <;> omega
  have two57 : x57=2 → h57=1 := by
    intro two
    rcases selected58.1 with low58|high58 <;> omega
  have upper60 : x60≤6 := by
    by_cases nine59 : x59=9
    · have oneH59 : h59=1 := by omega
      have step := step59
      rw [nine59,oneH59] at step
      simp only [Nat.reduceAdd,Nat.reduceMod] at step
      omega
    · have rem59a : (x59+1)%10=x59-9 := by omega
      have rem59b : (x59+h59)%10=x59+h59-10 := by omega
      have step := step59
      rw [rem59a,rem59b] at step
      omega
  exact ⟨options57,two57,selected58.1,lower59,selected58.2,upper60⟩

private theorem phase57_sixth_strip_with_equations
    (R : Nat → List Nat) (h : Right228 R 0)
    (a57 : coeff (R 57) 0=16) (b57 : coeff (R 57) 1=16)
    (c57 : coeff (R 57) 2=8) (d57 : coeff (R 57) 3=7)
    (f57 : coeff (R 57) 4=16)
    (zero57 : exitCarry ((R 57).drop 5).reverse (tableFrame 57).highIn=0)
    (one59 : exitCarry ((R 59).drop 5).reverse (tableFrame 59).highIn=1) :
    let X := fun t : Nat => coeff (R t) 5
    let G := fun t : Nat =>
      exitCarry ((R t).drop 5).reverse (tableFrame t).highIn
    let H := fun t : Nat =>
      exitCarry ((R t).drop 6).reverse (tableFrame t).highIn
    (∀ p : Fin 228,6≤(R p).length) ∧
    (X 57=2 ∨ X 57=3 ∨ X 57=7 ∨ X 57=8) ∧
    (X 57=2 → H 57=1) ∧
    ((6≤X 58 ∧ X 58≤8) ∨ (15≤X 58 ∧ X 58≤18)) ∧
    9≤X 59 ∧ X 59≤12 ∧ X 60≤6 ∧ G 60=0 ∧
    coeff (R 61) 4=X 60 ∧
    exitCarry ((R 61).drop 4).reverse (tableFrame 61).highIn=0 ∧
    X 58=(X 57+1)%10+(X 57+H 57)%10 ∧
    X 59=(X 58+1)%10+2+G 58 ∧
    X 60=(X 59+1)%10+(X 59+H 59)%10 := by
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let X := fun t : Nat => coeff (R t) 5
  let S := fun t : Nat => (R t).drop 3
  let U := fun t : Nat => (R t).drop 5
  let V := fun t : Nat => (R t).drop 6
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
  let G := fun t : Nat => exitCarry (U t).reverse (tableFrame t).highIn
  let H := fun t : Nat => exitCarry (V t).reverse (tableFrame t).highIn
  change G 57=0 at zero57
  change G 59=1 at one59
  change (∀ p : Fin 228,6≤(R p).length) ∧
    (X 57=2 ∨ X 57=3 ∨ X 57=7 ∨ X 57=8) ∧
    (X 57=2 → H 57=1) ∧
    ((6≤X 58 ∧ X 58≤8) ∨ (15≤X 58 ∧ X 58≤18)) ∧
    9≤X 59 ∧ X 59≤12 ∧ X 60≤6 ∧ G 60=0 ∧ F 61=X 60 ∧ E 61=0 ∧
    X 58=(X 57+1)%10+(X 57+H 57)%10 ∧
    X 59=(X 58+1)%10+2+G 58 ∧
    X 60=(X 59+1)%10+(X 59+H 59)%10
  have actualOne59 : exitCarry ((R 59).drop 5).reverse 0=1 := one59
  have hw6 : ∀ p : Fin 228,6≤(R p).length :=
    zero_inlet_width_all R h 59 5 (by decide) actualOne59
  have hw5 (p : Fin 228) : 5≤(R p).length :=
    Nat.le_trans (by decide : 5≤6) (hw6 p)
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤6) (hw6 p)
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤6) (hw6 p)
  have e57b : E 57≤1 := actual_suffix_bound R h (57 : Fin 228) 4
  have e58b : E 58≤1 := actual_suffix_bound R h (58 : Fin 228) 4
  have e59b : E 59≤1 := actual_suffix_bound R h (59 : Fin 228) 4
  have g58b : G 58≤1 := actual_suffix_bound R h (58 : Fin 228) 5
  have g60b : G 60≤1 := actual_suffix_bound R h (60 : Fin 228) 5
  have g61b : G 61≤1 := actual_suffix_bound R h (61 : Fin 228) 5
  have h57b : H 57≤1 := actual_suffix_bound R h (57 : Fin 228) 6
  have h58b : H 58≤1 := actual_suffix_bound R h (58 : Fin 228) 6
  have h59b : H 59≤1 := actual_suffix_bound R h (59 : Fin 228) 6
  have h60b : H 60≤1 := actual_suffix_bound R h (60 : Fin 228) 6
  have rel57 : G 57=(X 57+H 57)/10 :=
    sixth_exit (R 57) (hw6 (57 : Fin 228)) _
  have rel58 : G 58=(X 58+H 58)/10 :=
    sixth_exit (R 58) (hw6 (58 : Fin 228)) _
  have rel59 : G 59=(X 59+H 59)/10 :=
    sixth_exit (R 59) (hw6 (59 : Fin 228)) _
  have rel60 : G 60=(X 60+H 60)/10 :=
    sixth_exit (R 60) (hw6 (60 : Fin 228)) _
  have relK57 : K 57=(D 57+E 57)/10 :=
    fourth_exit (R 57) (hw4 (57 : Fin 228)) _
  have d57eq : D 57=7 := d57
  have zeroK57 : K 57=0 := by omega

  have row57 := split_three (R 57) (hw3 (57 : Fin 228))
  rw [a57,b57,c57] at row57
  change R 57=16::16::8::S 57 at row57
  have edge57 := h 57 (by decide)
  change Accept (rightFrame (tableFrame 57) 1 7 14)
    ([16,16]++R 57) ([14,14]++R 58) at edge57
  rw [row57] at edge57
  have out58 := low_three (tableFrame 57) 16 16 16 8 1 7 14
    (S 57) (R 58) rfl rfl (hw3 (58 : Fin 228)) edge57
  change lowJointValue 16 16 1 ((8+K 57)/10)=
      (coeff (R 58) 0,coeff (R 58) 1) ∧
    lowJointValue 16 8 1 (K 57)=(coeff (R 58) 1,coeff (R 58) 2) at out58
  have a58 : coeff (R 58) 0=14 := by
    simpa only [zeroK57,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out58.1).symm
  have b58 : coeff (R 58) 1=13 := by
    simpa only [zeroK57,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using (congrArg Prod.snd out58.1).symm
  have c58 : coeff (R 58) 2=17 := by
    simpa only [zeroK57,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using (congrArg Prod.snd out58.2).symm
  clear edge57 row57 out58

  have five57 := split_five (R 57) (hw5 (57 : Fin 228))
  rw [a57,b57,c57,d57,f57] at five57
  change R 57=16::16::8::7::16::U 57 at five57
  have full57 := h 57 (by decide)
  change Accept (rightFrame (tableFrame 57) 1 7 14)
    ([16,16]++R 57) ([14,14]++R 58) at full57
  rw [five57] at full57
  have out58five := actual_low_value (tableFrame 57) [16,16,16,16,8] (U 57)
    ([14,14]++R 58) 7 16 1 7 14 5 rfl rfl
    (padded_five_bound 14 (R 58) (hw5 (58 : Fin 228))) full57
  change lowJointValue 7 16 0 (G 57)=(D 58,F 58) at out58five
  have d58 : D 58=15 := by
    simpa only [zero57,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out58five).symm
  have f58 : F 58=12 := by
    simpa only [zero57,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using (congrArg Prod.snd out58five).symm
  clear full57 five57 out58five

  have six57 := split_six (R 57) (hw6 (57 : Fin 228))
  rw [a57,b57,c57,d57,f57] at six57
  change R 57=16::16::8::7::16::X 57::V 57 at six57
  have x57b : X 57≤18 := (h 57 (by decide)).1 (X 57) (by rw [six57]; simp)
  have full57six := h 57 (by decide)
  change Accept (rightFrame (tableFrame 57) 1 7 14)
    ([16,16]++R 57) ([14,14]++R 58) at full57six
  rw [six57] at full57six
  have sixth58 := congrArg Prod.snd
    (actual_low_value (tableFrame 57) [16,16,16,16,8,7] (V 57)
      ([14,14]++R 58) 16 (X 57) 1 7 14 6 rfl rfl
      (padded_six_bound 14 (R 58) (hw6 (58 : Fin 228))) full57six)
  change (X 57+1)%10+(X 57+H 57)%10=X 58 at sixth58
  clear full57six six57

  have relK58 : K 58=(D 58+E 58)/10 :=
    fourth_exit (R 58) (hw4 (58 : Fin 228)) _
  have oneK58 : K 58=1 := by omega
  have row58 := split_three (R 58) (hw3 (58 : Fin 228))
  rw [a58,b58,c58] at row58
  change R 58=14::13::17::S 58 at row58
  have edge58 := h 58 (by decide)
  change Accept (rightFrame (tableFrame 58) 1 5 10)
    ([14,14]++R 58) ([10,10]++R 59) at edge58
  rw [row58] at edge58
  have out59 := high_three (tableFrame 58) 14 14 13 17 1 5 10
    (S 58) (R 59) rfl rfl (hw3 (59 : Fin 228)) edge58
  change highPairValue 14 14 1 ((13+(17+K 58)/10)/10)=coeff (R 59) 0 ∧
    highPairValue 14 13 1 ((17+K 58)/10)=coeff (R 59) 1 ∧
    highPairValue 13 17 1 (K 58)=coeff (R 59) 2 at out59
  have a59 : coeff (R 59) 0=10 := by
    simpa only [oneK58,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out59.1.symm
  have b59 : coeff (R 59) 1=9 := by
    simpa only [oneK58,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out59.2.1.symm
  have c59 : coeff (R 59) 2=12 := by
    simpa only [oneK58,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out59.2.2.symm
  clear edge58 row58 out59

  have five58 := split_five (R 58) (hw5 (58 : Fin 228))
  rw [a58,b58,c58,show coeff (R 58) 3=15 from d58,
    show coeff (R 58) 4=12 from f58] at five58
  change R 58=14::13::17::15::12::U 58 at five58
  have full58 := h 58 (by decide)
  change Accept (rightFrame (tableFrame 58) 1 5 10)
    ([14,14]++R 58) ([10,10]++R 59) at full58
  rw [five58] at full58
  have q58fifth : (12+G 58)/10=1 := by omega
  have fourth59 := actual_high_value (tableFrame 58) [14,14,14,13] (12::U 58)
    ([10,10]++R 59) 17 15 1 5 10 5 rfl rfl
    (by have hb := padded_five_bound 10 (R 59) (hw5 (59 : Fin 228)); omega) full58
  rw [reverse_exit] at fourth59
  change highPairValue 17 15 1 ((12+G 58)/10)=D 59 at fourth59
  have d59 : D 59=14 := by
    simpa only [q58fifth,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth59.symm
  have fifth59 := actual_high_value (tableFrame 58) [14,14,14,13,17] (U 58)
    ([10,10]++R 59) 15 12 1 5 10 6 rfl rfl
    (padded_five_bound 10 (R 59) (hw5 (59 : Fin 228))) full58
  change highPairValue 15 12 1 (G 58)=F 59 at fifth59
  have f59 : F 59=9 := by
    simpa only [highPairValue,q58fifth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fifth59.symm
  clear full58 five58 fourth59 fifth59

  have six58 := split_six (R 58) (hw6 (58 : Fin 228))
  rw [a58,b58,c58,show coeff (R 58) 3=15 from d58,
    show coeff (R 58) 4=12 from f58] at six58
  change R 58=14::13::17::15::12::X 58::V 58 at six58
  have x58b : X 58≤18 := (h 58 (by decide)).1 (X 58) (by rw [six58]; simp)
  have full58six := h 58 (by decide)
  change Accept (rightFrame (tableFrame 58) 1 5 10)
    ([14,14]++R 58) ([10,10]++R 59) at full58six
  rw [six58] at full58six
  have sixth59 := actual_high_value (tableFrame 58) [14,14,14,13,17,15] (V 58)
    ([10,10]++R 59) 12 (X 58) 1 5 10 7 rfl rfl
    (padded_six_bound 10 (R 59) (hw6 (59 : Fin 228))) full58six
  change highPairValue 12 (X 58) 1 (H 58)=X 59 at sixth59
  unfold highPairValue at sixth59
  rw [←rel58] at sixth59
  have rem12 : (12+G 58)%10=2+G 58 := by omega
  simp only [Nat.reduceAdd,Nat.reduceDiv,rem12] at sixth59
  have step58 : X 59=(X 58+1)%10+2+G 58 := by omega
  clear full58six six58 sixth59

  have relK59 : K 59=(D 59+E 59)/10 :=
    fourth_exit (R 59) (hw4 (59 : Fin 228)) _
  have oneK59 : K 59=1 := by omega
  have row59 := split_three (R 59) (hw3 (59 : Fin 228))
  rw [a59,b59,c59] at row59
  change R 59=10::9::12::S 59 at row59
  have edge59 := h 59 (by decide)
  change Accept (rightFrame (tableFrame 59) 1 1 2)
    ([10,10]++R 59) ([2,2]++R 60) at edge59
  rw [row59] at edge59
  have out60 := low_three (tableFrame 59) 10 10 9 12 1 1 2
    (S 59) (R 60) rfl rfl (hw3 (60 : Fin 228)) edge59
  change lowJointValue 10 9 1 ((12+K 59)/10)=
      (coeff (R 60) 0,coeff (R 60) 1) ∧
    lowJointValue 9 12 1 (K 59)=(coeff (R 60) 1,coeff (R 60) 2) at out60
  have a60 : coeff (R 60) 0=2 := by
    simpa only [oneK59,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out60.1).symm
  have b60 : coeff (R 60) 1=0 := by
    simpa only [oneK59,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using (congrArg Prod.snd out60.1).symm
  have c60 : coeff (R 60) 2=6 := by
    simpa only [oneK59,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using (congrArg Prod.snd out60.2).symm
  clear edge59 row59 out60

  have five59 := split_five (R 59) (hw5 (59 : Fin 228))
  rw [a59,b59,c59,show coeff (R 59) 3=14 from d59,
    show coeff (R 59) 4=9 from f59] at five59
  change R 59=10::9::12::14::9::U 59 at five59
  have full59 := h 59 (by decide)
  change Accept (rightFrame (tableFrame 59) 1 1 2)
    ([10,10]++R 59) ([2,2]++R 60) at full59
  rw [five59] at full59
  have out60five := actual_low_value (tableFrame 59) [10,10,10,9,12] (U 59)
    ([2,2]++R 60) 14 9 1 1 2 5 rfl rfl
    (padded_five_bound 2 (R 60) (hw5 (60 : Fin 228))) full59
  change lowJointValue 14 9 1 (G 59)=(D 60,F 60) at out60five
  have d60 : D 60=10 := by
    simpa only [one59,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out60five).symm
  have f60 : F 60=0 := by
    simpa only [one59,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using (congrArg Prod.snd out60five).symm
  clear full59 five59 out60five

  have six59 := split_six (R 59) (hw6 (59 : Fin 228))
  rw [a59,b59,c59,show coeff (R 59) 3=14 from d59,
    show coeff (R 59) 4=9 from f59] at six59
  change R 59=10::9::12::14::9::X 59::V 59 at six59
  have x59b : X 59≤18 := (h 59 (by decide)).1 (X 59) (by rw [six59]; simp)
  have full59six := h 59 (by decide)
  change Accept (rightFrame (tableFrame 59) 1 1 2)
    ([10,10]++R 59) ([2,2]++R 60) at full59six
  rw [six59] at full59six
  have sixth60 := congrArg Prod.snd
    (actual_low_value (tableFrame 59) [10,10,10,9,12,14] (V 59)
      ([2,2]++R 60) 9 (X 59) 1 1 2 6 rfl rfl
      (padded_six_bound 2 (R 60) (hw6 (60 : Fin 228))) full59six)
  change (X 59+1)%10+(X 59+H 59)%10=X 60 at sixth60
  clear full59six six59
  have zero57eq : (X 57+H 57)/10=0 := by omega
  have one59eq : (X 59+H 59)/10=1 := by omega
  rcases sixth57_terminal_cases (X 57) (X 58) (X 59) (X 60)
      (H 57) (H 58) (H 59) (G 58) x57b x58b x59b
      h57b h58b h59b g58b zero57eq rel58 one59eq sixth58.symm step58 sixth60.symm with
    ⟨options57,two57,options58,lower59,upper59,upper60⟩
  have zeroG60 : G 60=0 := by omega

  have six60 := split_six (R 60) (hw6 (60 : Fin 228))
  rw [a60,b60,c60,show coeff (R 60) 3=10 from d60,
    show coeff (R 60) 4=0 from f60] at six60
  change R 60=2::0::6::10::0::X 60::V 60 at six60
  have full60 := h 60 (by decide)
  change Accept (rightFrame (tableFrame 60) 0 2 4)
    ([2,2]++R 60) ([4,4]++R 61) at full60
  rw [six60] at full60
  have fifth61 := actual_high_value (tableFrame 60) [2,2,2,0,6,10] (V 60)
    ([4,4]++R 61) 0 (X 60) 0 2 4 6 rfl rfl
    (padded_five_bound 4 (R 61) (hw5 (61 : Fin 228))) full60
  change highPairValue 0 (X 60) 1 (H 60)=F 61 at fifth61
  have q60 : (X 60+H 60)/10=0 := by omega
  have rem60 : (X 60)%10=X 60 := Nat.mod_eq_of_lt (by omega)
  have fifth61eq : F 61=X 60 := by
    simpa only [highPairValue,q60,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,rem60] using fifth61.symm
  have relE61 : E 61=(F 61+G 61)/10 :=
    fifth_exit (R 61) (hw5 (61 : Fin 228)) _
  have zeroE61 : E 61=0 := by omega
  exact ⟨hw6,options57,two57,options58,lower59,upper59,upper60,
    zeroG60,fifth61eq,zeroE61,sixth58.symm,step58,sixth60.symm⟩

theorem right228_phase55_prefix481039_sixth_carry_strip
    (R : Nat → List Nat) (h : Right228 R 0)
    (a55 : coeff (R 55) 0=4) (b55 : coeff (R 55) 1=8)
    (c55 : coeff (R 55) 2=10) (d55 : coeff (R 55) 3=3)
    (f55 : coeff (R 55) 4=9)
    (zero55 : exitCarry ((R 55).drop 5).reverse (tableFrame 55).highIn=0)
    (zero57 : exitCarry ((R 57).drop 5).reverse (tableFrame 57).highIn=0)
    (one59 : exitCarry ((R 59).drop 5).reverse (tableFrame 59).highIn=1) :
    let X := fun t : Nat => coeff (R t) 5
    let G := fun t : Nat =>
      exitCarry ((R t).drop 5).reverse (tableFrame t).highIn
    let H := fun t : Nat =>
      exitCarry ((R t).drop 6).reverse (tableFrame t).highIn
    (∀ p : Fin 228,6≤(R p).length) ∧
    X 55=4 ∧ H 55=1 ∧ X 56=9 ∧ G 56=0 ∧ H 56=0 ∧ X 57=8 ∧
    X 58=17+H 57 ∧ X 59=11+H 57 ∧ X 60=3+2*H 57+H 59 ∧
    coeff (R 61) 4=X 60 ∧
    3≤coeff (R 61) 4 ∧ coeff (R 61) 4≤6 ∧
    exitCarry ((R 61).drop 4).reverse (tableFrame 61).highIn=0 := by
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let X := fun t : Nat => coeff (R t) 5
  let S := fun t : Nat => (R t).drop 3
  let U := fun t : Nat => (R t).drop 5
  let V := fun t : Nat => (R t).drop 6
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
  let G := fun t : Nat => exitCarry (U t).reverse (tableFrame t).highIn
  let H := fun t : Nat => exitCarry (V t).reverse (tableFrame t).highIn
  change G 55=0 at zero55
  change G 57=0 at zero57
  change G 59=1 at one59
  change (∀ p : Fin 228,6≤(R p).length) ∧
    X 55=4 ∧ H 55=1 ∧ X 56=9 ∧ G 56=0 ∧ H 56=0 ∧ X 57=8 ∧
    X 58=17+H 57 ∧ X 59=11+H 57 ∧ X 60=3+2*H 57+H 59 ∧
    F 61=X 60 ∧ 3≤F 61 ∧ F 61≤6 ∧ E 61=0
  have actualOne59 : exitCarry ((R 59).drop 5).reverse 0=1 := one59
  have hw6 : ∀ p : Fin 228,6≤(R p).length :=
    zero_inlet_width_all R h 59 5 (by decide) actualOne59
  have hw5 (p : Fin 228) : 5≤(R p).length :=
    Nat.le_trans (by decide : 5≤6) (hw6 p)
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤6) (hw6 p)
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤6) (hw6 p)
  have d55three : D 55=3 := d55
  have f55nine : F 55=9 := f55
  have e55b : E 55≤1 := actual_suffix_bound R h (55 : Fin 228) 4
  have e56b : E 56≤1 := actual_suffix_bound R h (56 : Fin 228) 4
  have g56b : G 56≤1 := actual_suffix_bound R h (56 : Fin 228) 5
  have g58b : G 58≤1 := actual_suffix_bound R h (58 : Fin 228) 5
  have h55b : H 55≤1 := actual_suffix_bound R h (55 : Fin 228) 6
  have h56b : H 56≤1 := actual_suffix_bound R h (56 : Fin 228) 6
  have h57b : H 57≤1 := actual_suffix_bound R h (57 : Fin 228) 6
  have h58b : H 58≤1 := actual_suffix_bound R h (58 : Fin 228) 6
  have h59b : H 59≤1 := actual_suffix_bound R h (59 : Fin 228) 6
  have relE55 : E 55=(F 55+G 55)/10 :=
    fifth_exit (R 55) (hw5 (55 : Fin 228)) _
  have relK55 : K 55=(D 55+E 55)/10 :=
    fourth_exit (R 55) (hw4 (55 : Fin 228)) _
  have zeroE55 : E 55=0 := by omega
  have zeroK55 : K 55=0 := by omega
  have rel55 : G 55=(X 55+H 55)/10 :=
    sixth_exit (R 55) (hw6 (55 : Fin 228)) _
  have rel56 : G 56=(X 56+H 56)/10 :=
    sixth_exit (R 56) (hw6 (56 : Fin 228)) _
  have rel58 : G 58=(X 58+H 58)/10 :=
    sixth_exit (R 58) (hw6 (58 : Fin 228)) _

  have row55 := split_three (R 55) (hw3 (55 : Fin 228))
  rw [a55,b55,c55] at row55
  change R 55=4::8::10::S 55 at row55
  have edge55 := h 55 (by decide)
  change Accept (rightFrame (tableFrame 55) 0 4 8)
    ([4,4]++R 55) ([8,8]++R 56) at edge55
  rw [row55] at edge55
  have out56 := low_three (tableFrame 55) 4 4 8 10 0 4 8
    (S 55) (R 56) rfl rfl (hw3 (56 : Fin 228)) edge55
  change lowJointValue 4 8 0 ((10+K 55)/10)=
      (coeff (R 56) 0,coeff (R 56) 1) ∧
    lowJointValue 8 10 0 (K 55)=(coeff (R 56) 1,coeff (R 56) 2) at out56
  have a56 : coeff (R 56) 0=8 := by
    simpa only [zeroK55,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out56.1).symm
  have b56 : coeff (R 56) 1=17 := by
    simpa only [zeroK55,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using (congrArg Prod.snd out56.1).symm
  have c56 : coeff (R 56) 2=0 := by
    simpa only [zeroK55,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using (congrArg Prod.snd out56.2).symm
  clear edge55 row55 out56

  have five55 := split_five (R 55) (hw5 (55 : Fin 228))
  rw [a55,b55,c55,d55,f55] at five55
  change R 55=4::8::10::3::9::U 55 at five55
  have full55 := h 55 (by decide)
  change Accept (rightFrame (tableFrame 55) 0 4 8)
    ([4,4]++R 55) ([8,8]++R 56) at full55
  rw [five55] at full55
  have out56five := actual_low_value (tableFrame 55) [4,4,4,8,10] (U 55)
    ([8,8]++R 56) 3 9 0 4 8 5 rfl rfl
    (padded_five_bound 8 (R 56) (hw5 (56 : Fin 228))) full55
  change lowJointValue 3 9 1 (G 55)=(D 56,F 56) at out56five
  have d56 : D 56=7 := by
    simpa only [zero55,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out56five).symm
  have f56 : F 56=18 := by
    simpa only [zero55,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using (congrArg Prod.snd out56five).symm
  clear full55 five55 out56five

  have six55 := split_six (R 55) (hw6 (55 : Fin 228))
  rw [a55,b55,c55,d55,f55] at six55
  change R 55=4::8::10::3::9::X 55::V 55 at six55
  have full55six := h 55 (by decide)
  change Accept (rightFrame (tableFrame 55) 0 4 8)
    ([4,4]++R 55) ([8,8]++R 56) at full55six
  rw [six55] at full55six
  have sixth56 := congrArg Prod.snd
    (actual_low_value (tableFrame 55) [4,4,4,8,10,3] (V 55)
      ([8,8]++R 56) 9 (X 55) 0 4 8 6 rfl rfl
      (padded_six_bound 8 (R 56) (hw6 (56 : Fin 228))) full55six)
  change (X 55)%10+(X 55+H 55)%10=X 56 at sixth56
  have rem55a : (X 55)%10=X 55 := Nat.mod_eq_of_lt (by omega)
  have rem55b : (X 55+H 55)%10=X 55+H 55 := Nat.mod_eq_of_lt (by omega)
  rw [rem55a,rem55b] at sixth56
  have eq56 : X 56=2*X 55+H 55 := by omega
  clear full55six six55
  have relK56 : K 56=(D 56+E 56)/10 :=
    fourth_exit (R 56) (hw4 (56 : Fin 228)) _
  have zeroK56 : K 56=0 := by omega

  have row56 := split_three (R 56) (hw3 (56 : Fin 228))
  rw [a56,b56,c56] at row56
  change R 56=8::17::0::S 56 at row56
  have edge56 := h 56 (by decide)
  change Accept (rightFrame (tableFrame 56) 0 8 16)
    ([8,8]++R 56) ([16,16]++R 57) at edge56
  rw [row56] at edge56
  have out57 := high_three (tableFrame 56) 8 8 17 0 0 8 16
    (S 56) (R 57) rfl rfl (hw3 (57 : Fin 228)) edge56
  change highPairValue 8 8 0 ((17+(0+K 56)/10)/10)=coeff (R 57) 0 ∧
    highPairValue 8 17 0 ((0+K 56)/10)=coeff (R 57) 1 ∧
    highPairValue 17 0 0 (K 56)=coeff (R 57) 2 at out57
  have a57 : coeff (R 57) 0=16 := by
    simpa only [zeroK56,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out57.1.symm
  have b57 : coeff (R 57) 1=16 := by
    simpa only [zeroK56,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out57.2.1.symm
  have c57 : coeff (R 57) 2=8 := by
    simpa only [zeroK56,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out57.2.2.symm
  clear edge56 row56 out57

  have five56 := split_five (R 56) (hw5 (56 : Fin 228))
  rw [a56,b56,c56,show coeff (R 56) 3=7 from d56,
    show coeff (R 56) 4=18 from f56] at five56
  change R 56=8::17::0::7::18::U 56 at five56
  have full56 := h 56 (by decide)
  change Accept (rightFrame (tableFrame 56) 0 8 16)
    ([8,8]++R 56) ([16,16]++R 57) at full56
  rw [five56] at full56
  have q56 : (18+G 56)/10=1 := by omega
  have fourth57 := actual_high_value (tableFrame 56) [8,8,8,17] (18::U 56)
    ([16,16]++R 57) 0 7 0 8 16 5 rfl rfl
    (by have hb := padded_five_bound 16 (R 57) (hw5 (57 : Fin 228)); omega) full56
  rw [reverse_exit] at fourth57
  change highPairValue 0 7 1 ((18+G 56)/10)=D 57 at fourth57
  have d57 : coeff (R 57) 3=7 := by
    change D 57=7
    simpa only [q56,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth57.symm
  have fifth57 := actual_high_value (tableFrame 56) [8,8,8,17,0] (U 56)
    ([16,16]++R 57) 7 18 0 8 16 6 rfl rfl
    (padded_five_bound 16 (R 57) (hw5 (57 : Fin 228))) full56
  change highPairValue 7 18 0 (G 56)=F 57 at fifth57
  have f57 : coeff (R 57) 4=16 := by
    change F 57=16
    simpa only [highPairValue,q56,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fifth57.symm
  clear full56 five56 fourth57 fifth57

  have six56 := split_six (R 56) (hw6 (56 : Fin 228))
  rw [a56,b56,c56,show coeff (R 56) 3=7 from d56,
    show coeff (R 56) 4=18 from f56] at six56
  change R 56=8::17::0::7::18::X 56::V 56 at six56
  have x56b : X 56≤18 := (h 56 (by decide)).1 (X 56) (by rw [six56]; simp)
  have full56six := h 56 (by decide)
  change Accept (rightFrame (tableFrame 56) 0 8 16)
    ([8,8]++R 56) ([16,16]++R 57) at full56six
  rw [six56] at full56six
  have sixth57 := actual_high_value (tableFrame 56) [8,8,8,17,0,7] (V 56)
    ([16,16]++R 57) 18 (X 56) 0 8 16 7 rfl rfl
    (padded_six_bound 16 (R 57) (hw6 (57 : Fin 228))) full56six
  change highPairValue 18 (X 56) 0 (H 56)=X 57 at sixth57
  unfold highPairValue at sixth57
  rw [←rel56] at sixth57
  have rem18 : (18+G 56)%10=8+G 56 := by omega
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,rem18] at sixth57
  have eq57 : X 57=(X 56+1)%10+8+G 56 := by omega
  clear full56six six56 sixth57
  rcases phase57_sixth_strip_with_equations R h a57 b57 c57 d57 f57 zero57 one59 with
    ⟨_widths,options57,_two57,_options58,_lower59,_upper59,_upper60,
      _zero60,f61eq,zeroE61,eq58,eq59,eq60⟩
  change F 61=X 60 at f61eq
  change E 61=0 at zeroE61
  change X 58=(X 57+1)%10+(X 57+H 57)%10 at eq58
  change X 59=(X 58+1)%10+2+G 58 at eq59
  change X 60=(X 59+1)%10+(X 59+H 59)%10 at eq60
  have eight57 : X 57=8 := by
    change X 57=2 ∨ X 57=3 ∨ X 57=7 ∨ X 57=8 at options57
    omega
  have zeroG56 : G 56=0 := by omega
  have nine56 : X 56=9 := by omega
  have zeroH56 : H 56=0 := by omega
  have four55 : X 55=4 := by omega
  have oneH55 : H 55=1 := by omega
  have rem57 : (8+H 57)%10=8+H 57 := Nat.mod_eq_of_lt (by omega)
  rw [eight57] at eq58
  simp only [Nat.reduceAdd,Nat.reduceMod,rem57] at eq58
  have value58 : X 58=17+H 57 := by omega
  have oneG58 : G 58=1 := by omega
  have rem58 : (X 58+1)%10=8+H 57 := by omega
  have value59 : X 59=11+H 57 := by omega
  have rem59a : (X 59+1)%10=2+H 57 := by omega
  have rem59b : (X 59+H 59)%10=1+H 57+H 59 := by omega
  have value60 : X 60=3+2*H 57+H 59 := by omega
  have lower61 : 3≤F 61 := by omega
  have upper61 : F 61≤6 := by omega
  exact ⟨hw6,four55,oneH55,nine56,zeroG56,zeroH56,eight57,
    value58,value59,value60,f61eq,lower61,upper61,zeroE61⟩

end N76RightPhaseFiftyFivePrefix481039SixthCarry

#print axioms N76RightPhaseFiftyFivePrefix481039SixthCarry.right228_phase55_prefix481039_sixth_carry_strip
