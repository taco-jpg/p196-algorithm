import P196.UniformCapGluing.RightPhaseFortyNinePrefix8149FourthOptions
import P196.UniformCapGluing.RightPhaseFiftySevenThirdTwelveFourthOptions

/-!
Source-only, uncompiled and unselected.
Original D53=12 with actual E53=1 and K55=0 has five correlated
fifth-column alternatives. The actual K57=0 branch is kept explicitly.
The K57=1 branch uses the corrected phase57 fourth-column theorem.
All carries are exits of the original shared suffixes; width5 is derived.
Nineteen unchanged generic supports receive zero repeated credit.
The withdrawn phase57 K57=0 assertion is neither imported nor assumed.
This is not a full D53=12 exclusion or a P196 resolution.
-/
namespace N76RightPhaseFortyNineFourthTwelveOneZeroFifthOptions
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

private theorem fourth_exit
    (V : List Nat) (hv : 4≤V.length) (hi : Nat) :
    exitCarry (V.drop 3).reverse hi=
      (coeff V 3+exitCarry (V.drop 4).reverse hi)/10 := by
  have row := split_four V hv
  have suffix : V.drop 3=coeff V 3::V.drop 4 := by
    rw [row]
    rfl
  rw [suffix,reverse_exit]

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

private theorem padded_five_bound
    (u : Nat) (V : List Nat) (hw : 5≤V.length) :
    6<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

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

private theorem zero_inlet_width_all
    (R : Nat → List Nat) (h : Right228 R 0) (t j : Nat)
    (ht : t<228) (one : exitCarry ((R t).drop j).reverse 0=1) :
    ∀ p : Fin 228,j+1≤(R p).length := by
  have own := zero_inlet_one_forces_width (R t) j one
  intro p
  have localLength := actual_row_length R h p p.isLt
  have sourceLength := actual_row_length R h t ht
  omega

private theorem fifth_options_from_actual57
    (f g d54 e54 k54 d55 e55 d56 e56 k56 d57 e57 k57 : Nat)
    (fb : f≤18) (gb : g≤1) (e54b : e54≤1)
    (e55b : e55≤1) (e56b : e56≤1) (e57b : e57≤1)
    (k54b : k54≤1) (k56b : k56≤1) (k57b : k57≤1)
    (one53 : (f+g)/10=1)
    (low53 : (f+1)%10+(f+g)%10=d54)
    (rel54 : k54=(d54+e54)/10)
    (high54 : d54%10+6+k54=d55)
    (zero55 : (d55+e55)/10=0)
    (low55 : (d55+1)%10+(d55+e55)%10=d56)
    (rel56 : k56=(d56+e56)/10)
    (high56 : d56%10+4+k56=d57)
    (rel57 : k57=(d57+e57)/10)
    (late57 : k57=0 ∨ d57=12 ∨ d57=13 ∨ d57=17 ∨ d57=18) :
    (k57=0 ∧ f=9 ∧ g=1 ∧ d54=0 ∧ k54=0 ∧ d55=6) ∨
    (k57=1 ∧ f=10 ∧ g=1 ∧ d54=2 ∧ k54=0 ∧ d55=8) ∨
    (k57=1 ∧ f=11 ∧ g=0 ∧ d54=3 ∧ k54=0 ∧ d55=9) ∨
    (k57=1 ∧ f=15 ∧ g=0 ∧ d54=11 ∧ k54=1 ∧ d55=8) ∨
    (k57=1 ∧ f=15 ∧ g=1 ∧ d54=12 ∧ k54=1 ∧ d55=9) := by
  omega

private theorem actual_twelve_one_zero_fifth_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw5 : ∀ p : Fin 228,5≤(R p).length)
    (a53 : coeff (R 53) 0=10) (b53 : coeff (R 53) 1=10)
    (c53 : coeff (R 53) 2=12) (d53 : coeff (R 53) 3=12)
    (one53 : exitCarry ((R 53).drop 4).reverse (tableFrame 53).highIn=1)
    (a54 : coeff (R 54) 0=2) (b54 : coeff (R 54) 1=6)
    (c54 : coeff (R 54) 2=6) (c55 : coeff (R 55) 2=12)
    (zero55 : exitCarry ((R 55).drop 3).reverse (tableFrame 55).highIn=0) :
    let D := fun t : Nat => coeff (R t) 3
    let F := fun t : Nat => coeff (R t) 4
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    let G := fun t : Nat =>
      exitCarry ((R t).drop 5).reverse (tableFrame t).highIn
    (K 57=0 ∧ F 53=9 ∧ G 53=1 ∧ D 54=0 ∧ K 54=0 ∧ D 55=6) ∨
    (K 57=1 ∧ F 53=10 ∧ G 53=1 ∧ D 54=2 ∧ K 54=0 ∧ D 55=8) ∨
    (K 57=1 ∧ F 53=11 ∧ G 53=0 ∧ D 54=3 ∧ K 54=0 ∧ D 55=9) ∨
    (K 57=1 ∧ F 53=15 ∧ G 53=0 ∧ D 54=11 ∧ K 54=1 ∧ D 55=8) ∨
    (K 57=1 ∧ F 53=15 ∧ G 53=1 ∧ D 54=12 ∧ K 54=1 ∧ D 55=9) := by
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let S := fun t : Nat => (R t).drop 3
  let T := fun t : Nat => (R t).drop 4
  let U := fun t : Nat => (R t).drop 5
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  let E := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  let G := fun t : Nat => exitCarry (U t).reverse (tableFrame t).highIn
  change E 53=1 at one53
  change K 55=0 at zero55
  change
    (K 57=0 ∧ F 53=9 ∧ G 53=1 ∧ D 54=0 ∧ K 54=0 ∧ D 55=6) ∨
    (K 57=1 ∧ F 53=10 ∧ G 53=1 ∧ D 54=2 ∧ K 54=0 ∧ D 55=8) ∨
    (K 57=1 ∧ F 53=11 ∧ G 53=0 ∧ D 54=3 ∧ K 54=0 ∧ D 55=9) ∨
    (K 57=1 ∧ F 53=15 ∧ G 53=0 ∧ D 54=11 ∧ K 54=1 ∧ D 55=8) ∨
    (K 57=1 ∧ F 53=15 ∧ G 53=1 ∧ D 54=12 ∧ K 54=1 ∧ D 55=9)
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤5) (hw5 p)
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤5) (hw5 p)
  have f53b : F 53≤18 := (five_bounds R h 53 (hw5 53)).2.2.2.2
  have k54b : K 54≤1 := actual_suffix_bound R h (54 : Fin 228) 3
  have k56b : K 56≤1 := actual_suffix_bound R h (56 : Fin 228) 3
  have e55b : E 55≤1 := actual_suffix_bound R h (55 : Fin 228) 4
  have e56b : E 56≤1 := actual_suffix_bound R h (56 : Fin 228) 4
  have g53b : G 53≤1 := actual_suffix_bound R h (53 : Fin 228) 5
  have e54b : E 54≤1 := actual_suffix_bound R h (54 : Fin 228) 4
  have e57b : E 57≤1 := actual_suffix_bound R h (57 : Fin 228) 4
  have k57b : K 57≤1 := actual_suffix_bound R h (57 : Fin 228) 3
  have rel54 : K 54=(D 54+E 54)/10 :=
    fourth_exit (R 54) (hw4 54) (tableFrame 54).highIn
  have rel55 : K 55=(D 55+E 55)/10 :=
    fourth_exit (R 55) (hw4 55) (tableFrame 55).highIn
  have rel56 : K 56=(D 56+E 56)/10 :=
    fourth_exit (R 56) (hw4 56) (tableFrame 56).highIn
  have rel57 : K 57=(D 57+E 57)/10 :=
    fourth_exit (R 57) (hw4 57) (tableFrame 57).highIn
  have target55 := padded_five_bound 4 (R 55) (hw5 55)
  have target56 := padded_five_bound 8 (R 56) (hw5 56)
  have target57 := padded_five_bound 16 (R 57) (hw5 57)
  obtain ⟨a55,b55⟩ := actual54_pair26_next_pair R h hw3 a54 b54

  have row54 := split_four (R 54) (hw4 54)
  rw [a54,b54,c54] at row54
  change R 54=2::6::6::D 54::T 54 at row54
  have edge54 := h 54 (by decide)
  change Accept (rightFrame (tableFrame 54) 0 2 4)
    ([2,2]++R 54) ([4,4]++R 55) at edge54
  rw [row54] at edge54
  have fourth55 := actual_high_value (tableFrame 54) [2,2,2,6] (T 54)
    ([4,4]++R 55) 6 (D 54) 0 2 4 5 rfl rfl
    (Nat.lt_trans (by decide : 5<6) target55) edge54
  change (D 54)%10+(6+(D 54+E 54)/10)%10=D 55 at fourth55
  rw [← rel54] at fourth55
  have mod54 : (6+K 54)%10=6+K 54 := Nat.mod_eq_of_lt (by omega)
  rw [mod54] at fourth55
  have fourth55linear : (D 54)%10+6+K 54=D 55 := by omega
  have d55lower : 6≤D 55 := by omega
  have carry55 : (D 55+E 55)/10=0 := rel55.symm.trans zero55

  have row55three := split_three (R 55) (hw3 55)
  rw [a55,b55,c55] at row55three
  change R 55=4::8::12::S 55 at row55three
  have edge55three := h 55 (by decide)
  change Accept (rightFrame (tableFrame 55) 0 4 8)
    ([4,4]++R 55) ([8,8]++R 56) at edge55three
  rw [row55three] at edge55three
  have out56 := low_three (tableFrame 55) 4 4 8 12 0 4 8
    (S 55) (R 56) rfl rfl (hw3 56) edge55three
  change lowJointValue 4 8 0 ((12+K 55)/10)=
      (coeff (R 56) 0,coeff (R 56) 1) ∧
    lowJointValue 8 12 0 (K 55)=(coeff (R 56) 1,coeff (R 56) 2) at out56
  rw [zero55] at out56
  change (8,17)=(coeff (R 56) 0,coeff (R 56) 1) ∧
    (17,4)=(coeff (R 56) 1,coeff (R 56) 2) at out56
  have a56 : coeff (R 56) 0=8 := (congrArg Prod.fst out56.1).symm
  have b56 : coeff (R 56) 1=17 := (congrArg Prod.snd out56.1).symm
  have c56 : coeff (R 56) 2=4 := (congrArg Prod.snd out56.2).symm
  clear edge55three out56 row55three

  have row56three := split_three (R 56) (hw3 56)
  rw [a56,b56,c56] at row56three
  change R 56=8::17::4::S 56 at row56three
  have edge56three := h 56 (by decide)
  change Accept (rightFrame (tableFrame 56) 0 8 16)
    ([8,8]++R 56) ([16,16]++R 57) at edge56three
  rw [row56three] at edge56three
  have out57 := high_three (tableFrame 56) 8 8 17 4 0 8 16
    (S 56) (R 57) rfl rfl (hw3 57) edge56three
  change highPairValue 8 8 0 ((17+(4+K 56)/10)/10)=coeff (R 57) 0 ∧
    highPairValue 8 17 0 ((4+K 56)/10)=coeff (R 57) 1 ∧
    highPairValue 17 4 0 (K 56)=coeff (R 57) 2 at out57
  have q56 : (4+K 56)/10=0 := by omega
  unfold highPairValue at out57
  rw [q56] at out57
  change 16=coeff (R 57) 0 ∧ 16=coeff (R 57) 1 ∧
    12=coeff (R 57) 2 at out57
  have a57 : coeff (R 57) 0=16 := out57.1.symm
  have b57 : coeff (R 57) 1=16 := out57.2.1.symm
  have c57 : coeff (R 57) 2=12 := out57.2.2.symm
  clear edge56three out57 row56three

  have row55four := split_four (R 55) (hw4 55)
  rw [a55,b55,c55] at row55four
  change R 55=4::8::12::D 55::T 55 at row55four
  have edge55four := h 55 (by decide)
  change Accept (rightFrame (tableFrame 55) 0 4 8)
    ([4,4]++R 55) ([8,8]++R 56) at edge55four
  rw [row55four] at edge55four
  have fourth56 := congrArg Prod.snd (actual_low_value (tableFrame 55)
    [4,4,4,8] (T 55) ([8,8]++R 56) 12 (D 55) 0 4 8 4 rfl rfl
    (Nat.lt_trans (by decide : 5<6) target56) edge55four)
  change (D 55+1)%10+(D 55+E 55)%10=D 56 at fourth56
  have row56four := split_four (R 56) (hw4 56)
  rw [a56,b56,c56] at row56four
  change R 56=8::17::4::D 56::T 56 at row56four
  have edge56four := h 56 (by decide)
  change Accept (rightFrame (tableFrame 56) 0 8 16)
    ([8,8]++R 56) ([16,16]++R 57) at edge56four
  rw [row56four] at edge56four
  have fourth57 := actual_high_value (tableFrame 56) [8,8,8,17] (T 56)
    ([16,16]++R 57) 4 (D 56) 0 8 16 5 rfl rfl
    (Nat.lt_trans (by decide : 5<6) target57) edge56four
  change (D 56)%10+(4+(D 56+E 56)/10)%10=D 57 at fourth57
  rw [← rel56] at fourth57
  have mod56 : (4+K 56)%10=4+K 56 := Nat.mod_eq_of_lt (by omega)
  rw [mod56] at fourth57
  have fourth57linear : (D 56)%10+4+K 56=D 57 := by omega
  have row53 := split_five (R 53) (hw5 53)
  rw [a53,b53,c53,d53] at row53
  change R 53=10::10::12::12::F 53::U 53 at row53
  have edge53 := h 53 (by decide)
  change Accept (rightFrame (tableFrame 53) 1 1 2)
    ([10,10]++R 53) ([2,2]++R 54) at edge53
  rw [row53] at edge53
  have target54 := padded_five_bound 2 (R 54) (hw5 54)
  have fourth54 := congrArg Prod.snd (actual_low_value (tableFrame 53)
    [10,10,10,10,12] (U 53) ([2,2]++R 54)
    12 (F 53) 1 1 2 4 rfl rfl
    (Nat.lt_trans (by decide : 5<6) target54) edge53)
  change (F 53+1)%10+(F 53+G 53)%10=D 54 at fourth54
  have rel53 : E 53=(F 53+G 53)/10 :=
    fifth_exit (R 53) (hw5 53) (tableFrame 53).highIn
  have carry53 : (F 53+G 53)/10=1 := rel53.symm.trans one53
  have late57 : K 57=0 ∨ D 57=12 ∨ D 57=13 ∨ D 57=17 ∨ D 57=18 := by
    by_cases hz : K 57=0
    · exact Or.inl hz
    · have ho : K 57=1 := by omega
      have late :=
        N76RightPhaseFiftySevenThirdTwelveFourthOptions.right228_phase57_prefix161612_one57_fourth_options
          R h hw3 a57 b57 c57 ho
      rcases late.1 with x | x | x | x
      · exact Or.inr (Or.inl x.1)
      · exact Or.inr (Or.inr (Or.inl x.1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl x.1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr x.1)))
  exact fifth_options_from_actual57 (F 53) (G 53)
    (D 54) (E 54) (K 54) (D 55) (E 55) (D 56) (E 56) (K 56)
    (D 57) (E 57) (K 57)
    f53b g53b e54b e55b e56b e57b k54b k56b k57b
    carry53 fourth54 rel54 fourth55linear carry55 fourth56 rel56
    fourth57linear rel57 late57

theorem right228_phase49_fourth53_twelve_one53_zero55_fifth_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) (d53 : coeff (R 53) 3=12)
    (e53one : exitCarry ((R 53).drop 4).reverse (tableFrame 53).highIn=1)
    (k55zero : exitCarry ((R 55).drop 3).reverse (tableFrame 55).highIn=0) :
    let D := fun t : Nat => coeff (R t) 3
    let F := fun t : Nat => coeff (R t) 4
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    let G := fun t : Nat =>
      exitCarry ((R t).drop 5).reverse (tableFrame t).highIn
    (K 57=0 ∧ F 53=9 ∧ G 53=1 ∧ D 54=0 ∧ K 54=0 ∧ D 55=6) ∨
    (K 57=1 ∧ F 53=10 ∧ G 53=1 ∧ D 54=2 ∧ K 54=0 ∧ D 55=8) ∨
    (K 57=1 ∧ F 53=11 ∧ G 53=0 ∧ D 54=3 ∧ K 54=0 ∧ D 55=9) ∨
    (K 57=1 ∧ F 53=15 ∧ G 53=0 ∧ D 54=11 ∧ K 54=1 ∧ D 55=8) ∨
    (K 57=1 ∧ F 53=15 ∧ G 53=1 ∧ D 54=12 ∧ K 54=1 ∧ D 55=9) := by
  have e53zeroInlet : exitCarry ((R 53).drop 4).reverse 0=1 := e53one
  have hw5 : ∀ p : Fin 228,5≤(R p).length :=
    zero_inlet_width_all R h 53 4 (by decide) e53zeroInlet
  rcases N76RightPhaseFortyNinePrefix8149One51One53.right228_phase49_prefix8149_actual_carry_strip
    R h hw a49 b49 c49 with
    ⟨_,_,_,_,⟨a53,b53,c53⟩,⟨a54,b54⟩,_,_⟩
  rcases N76RightPhaseFortyNinePrefix8149FourthOptions.right228_phase49_prefix8149_fourth_options
    R h hw a49 b49 c49 with ⟨_,_,_,_,_,_,⟨c54raw,c55raw⟩,_⟩
  change (coeff (R 53) 3+1)%10+
    (coeff (R 53) 3+
      exitCarry ((R 53).drop 4).reverse (tableFrame 53).highIn)%10=
    coeff (R 54) 2 at c54raw
  rw [d53,e53one] at c54raw
  have c54 : coeff (R 54) 2=6 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using c54raw.symm
  change (coeff (R 54) 2)%10+
    (6+(coeff (R 54) 2+
      exitCarry ((R 54).drop 3).reverse (tableFrame 54).highIn)/10)%10=
    coeff (R 55) 2 at c55raw
  rw [c54] at c55raw
  have q54 : (6+exitCarry ((R 54).drop 3).reverse (tableFrame 54).highIn)/10=0 := by
    have b : exitCarry ((R 54).drop 3).reverse (tableFrame 54).highIn≤1 :=
      actual_suffix_bound R h (54 : Fin 228) 3
    omega
  have c55 : coeff (R 55) 2=12 := by
    simpa only [q54,Nat.reduceAdd,Nat.reduceMod] using c55raw.symm
  exact actual_twelve_one_zero_fifth_options R h hw5 a53 b53 c53 d53 e53one
    a54 b54 c54 c55 k55zero


end N76RightPhaseFortyNineFourthTwelveOneZeroFifthOptions

#print axioms N76RightPhaseFortyNineFourthTwelveOneZeroFifthOptions.right228_phase49_fourth53_twelve_one53_zero55_fifth_options
